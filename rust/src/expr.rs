//! Dedicated parser, type checker, exact SMT-LIB v2 encoder, and evaluator
//! for Law v2 (`abi contract`) boolean/numeric/string predicates.

use std::collections::{BTreeMap, BTreeSet};

pub const MAX_EXPR_LEN: usize = 2048;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Num,
    Bool,
    Str,
}

impl Kind {
    pub fn smt_sort(self) -> &'static str {
        match self {
            Kind::Num => "Real",
            Kind::Bool => "Bool",
            Kind::Str => "String",
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Kind::Num => "number",
            Kind::Bool => "bool",
            Kind::Str => "string",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Scalar {
    Num(f64, String), // finite float + exact source decimal text for exact SMT rationals
    Bool(bool),
    Str(String),
}

impl Scalar {
    pub fn kind(&self) -> Kind {
        match self {
            Scalar::Num(_, _) => Kind::Num,
            Scalar::Bool(_) => Kind::Bool,
            Scalar::Str(_) => Kind::Str,
        }
    }

    pub fn to_smt(&self) -> Result<String, String> {
        match self {
            Scalar::Bool(b) => Ok(if *b { "true" } else { "false" }.into()),
            Scalar::Str(s) => Ok(format!("\"{}\"", s.replace('"', "\"\""))),
            Scalar::Num(_, raw) => decimal_to_smt_real(raw),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Lit(Scalar),
    Var(String), // e.g. "receipt.wood_uv_anisotropy_p95" or "count(renders)"
    Not(Box<Expr>),
    Neg(Box<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
    },
    BinArith(ArithOp, Box<Expr>, Box<Expr>),
    Cmp(CmpOp, Box<Expr>, Box<Expr>),
}

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Ident(String),
    Num(String),
    Str(String),
    Dot,
    Comma,
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
    Slash,
    EqEq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
    Eof,
}

fn tokenize(input: &str) -> Result<Vec<Tok>, String> {
    let b = input.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'.' => {
                out.push(Tok::Dot);
                i += 1;
            }
            b',' => {
                out.push(Tok::Comma);
                i += 1;
            }
            b'(' => {
                out.push(Tok::LParen);
                i += 1;
            }
            b')' => {
                out.push(Tok::RParen);
                i += 1;
            }
            b'+' => {
                out.push(Tok::Plus);
                i += 1;
            }
            b'-' => {
                out.push(Tok::Minus);
                i += 1;
            }
            b'*' => {
                out.push(Tok::Star);
                i += 1;
            }
            b'/' => {
                out.push(Tok::Slash);
                i += 1;
            }
            b'=' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(Tok::EqEq);
                i += 2;
            }
            b'!' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(Tok::NotEq);
                i += 2;
            }
            b'<' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(Tok::Le);
                i += 2;
            }
            b'<' => {
                out.push(Tok::Lt);
                i += 1;
            }
            b'>' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(Tok::Ge);
                i += 2;
            }
            b'>' => {
                out.push(Tok::Gt);
                i += 1;
            }
            b'"' => {
                i += 1;
                let mut s = String::new();
                let mut closed = false;
                while i < b.len() {
                    if b[i] == b'\\' && i + 1 < b.len() {
                        i += 1;
                        s.push(match b[i] {
                            b'n' => '\n',
                            b't' => '\t',
                            b'"' => '"',
                            b'\\' => '\\',
                            other => other as char,
                        });
                        i += 1;
                    } else if b[i] == b'"' {
                        i += 1;
                        closed = true;
                        break;
                    } else {
                        let rest = std::str::from_utf8(&b[i..]).map_err(|_| "invalid UTF-8")?;
                        let ch = rest.chars().next().unwrap();
                        s.push(ch);
                        i += ch.len_utf8();
                    }
                }
                if !closed {
                    return Err("unterminated string literal in expression".into());
                }
                out.push(Tok::Str(s));
            }
            b'0'..=b'9' => {
                let start = i;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                if i < b.len() && b[i] == b'.' && i + 1 < b.len() && b[i + 1].is_ascii_digit() {
                    i += 1;
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                }
                out.push(Tok::Num(input[start..i].to_string()));
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                out.push(Tok::Ident(input[start..i].to_string()));
            }
            other => {
                return Err(format!(
                    "unexpected character '{}' in expression",
                    other as char
                ))
            }
        }
    }
    out.push(Tok::Eof);
    Ok(out)
}

pub fn parse_scalar_literal(raw: &str) -> Result<Scalar, String> {
    let s = raw.trim();
    if s == "True" || s == "true" {
        return Ok(Scalar::Bool(true));
    }
    if s == "False" || s == "false" {
        return Ok(Scalar::Bool(false));
    }
    if s.starts_with('"') && s.ends_with('"') && s.len() >= 2 {
        let toks = tokenize(s)?;
        if toks.len() == 2 {
            if let Tok::Str(v) = &toks[0] {
                return Ok(Scalar::Str(v.clone()));
            }
        }
        return Err(format!("invalid string literal {raw}"));
    }
    let clean = s.strip_prefix('-').unwrap_or(s);
    if !clean.is_empty()
        && clean.bytes().all(|c| c.is_ascii_digit() || c == b'.')
        && clean.matches('.').count() <= 1
        && !clean.starts_with('.')
        && !clean.ends_with('.')
    {
        let n: f64 = s
            .parse()
            .map_err(|_| format!("invalid number literal {raw}"))?;
        if !n.is_finite() {
            return Err(format!("non-finite literal {raw}"));
        }
        return Ok(Scalar::Num(n, s.to_string()));
    }
    Err(format!("expected scalar literal, got {raw:?}"))
}

pub fn decimal_to_smt_real(raw: &str) -> Result<String, String> {
    let s = raw.trim();
    let (neg, body) = match s.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, s),
    };
    let (num, den): (i128, i128) = if let Some((int_p, frac_p)) = body.split_once('.') {
        let scale = 10i128
            .checked_pow(frac_p.len() as u32)
            .ok_or_else(|| format!("decimal precision too large: {raw}"))?;
        let combined = format!("{int_p}{frac_p}");
        let n: i128 = combined
            .parse()
            .map_err(|_| format!("invalid decimal {raw}"))?;
        (n, scale)
    } else {
        let n: i128 = body.parse().map_err(|_| format!("invalid integer {raw}"))?;
        (n, 1)
    };
    let g = gcd(num.abs(), den);
    let n = num / g;
    let d = den / g;
    if d == 1 {
        Ok(if neg && n != 0 {
            format!("(- {n}.0)")
        } else {
            format!("{n}.0")
        })
    } else if neg && n != 0 {
        Ok(format!("(/ (- {n}.0) {d}.0)"))
    } else {
        Ok(format!("(/ {n}.0 {d}.0)"))
    }
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

struct ExprParser {
    toks: Vec<Tok>,
    pos: usize,
    jsons: BTreeSet<String>,
    file_sets: BTreeSet<String>,
    images: BTreeSet<String>,
    universes: BTreeSet<String>,
}

impl ExprParser {
    fn peek(&self) -> &Tok {
        self.toks.get(self.pos).unwrap_or(&Tok::Eof)
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(self.peek(), Tok::Ident(s) if s == kw)
    }

    fn bump(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn parse_if(&mut self) -> Result<Expr, String> {
        let first = self.parse_or()?;
        if self.is_kw("if") {
            self.bump();
            let cond = self.parse_or()?;
            if !self.is_kw("else") {
                return Err("expected 'else' in conditional expression".into());
            }
            self.bump();
            let else_br = self.parse_if()?;
            Ok(Expr::If {
                cond: Box::new(cond),
                then_br: Box::new(first),
                else_br: Box::new(else_br),
            })
        } else {
            Ok(first)
        }
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut items = vec![self.parse_and()?];
        while self.is_kw("or") {
            self.bump();
            items.push(self.parse_and()?);
        }
        if items.len() == 1 {
            Ok(items.pop().unwrap())
        } else {
            Ok(Expr::Or(items))
        }
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut items = vec![self.parse_not()?];
        while self.is_kw("and") {
            self.bump();
            items.push(self.parse_not()?);
        }
        if items.len() == 1 {
            Ok(items.pop().unwrap())
        } else {
            Ok(Expr::And(items))
        }
    }

    fn parse_not(&mut self) -> Result<Expr, String> {
        if self.is_kw("not") {
            self.bump();
            Ok(Expr::Not(Box::new(self.parse_not()?)))
        } else {
            self.parse_cmp()
        }
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let left = self.parse_add()?;
        let op = match self.peek() {
            Tok::EqEq => Some(CmpOp::Eq),
            Tok::NotEq => Some(CmpOp::Ne),
            Tok::Lt => Some(CmpOp::Lt),
            Tok::Le => Some(CmpOp::Le),
            Tok::Gt => Some(CmpOp::Gt),
            Tok::Ge => Some(CmpOp::Ge),
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let right = self.parse_add()?;
            if matches!(
                self.peek(),
                Tok::EqEq | Tok::NotEq | Tok::Lt | Tok::Le | Tok::Gt | Tok::Ge
            ) {
                return Err("use single comparisons".into());
            }
            Ok(Expr::Cmp(op, Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Tok::Plus => ArithOp::Add,
                Tok::Minus => ArithOp::Sub,
                _ => break,
            };
            self.bump();
            let right = self.parse_mul()?;
            left = Expr::BinArith(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.peek() {
                Tok::Star => ArithOp::Mul,
                Tok::Slash => ArithOp::Div,
                _ => break,
            };
            self.bump();
            let right = self.parse_unary()?;
            left = Expr::BinArith(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        if matches!(self.peek(), Tok::Minus) {
            self.bump();
            let inner = self.parse_unary()?;
            if let Expr::Lit(Scalar::Num(v, raw)) = inner {
                let neg_raw = if let Some(r) = raw.strip_prefix('-') {
                    r.to_string()
                } else {
                    format!("-{raw}")
                };
                return Ok(Expr::Lit(Scalar::Num(-v, neg_raw)));
            }
            return Ok(Expr::Neg(Box::new(inner)));
        }
        self.parse_atom()
    }

    fn parse_atom(&mut self) -> Result<Expr, String> {
        match self.bump() {
            Tok::LParen => {
                let e = self.parse_if()?;
                if !matches!(self.bump(), Tok::RParen) {
                    return Err("missing closing ')'".into());
                }
                Ok(e)
            }
            Tok::Num(raw) => {
                let n: f64 = raw.parse().map_err(|_| format!("invalid number {raw}"))?;
                if !n.is_finite() {
                    return Err(format!("non-finite literal {raw}"));
                }
                Ok(Expr::Lit(Scalar::Num(n, raw)))
            }
            Tok::Str(s) => Ok(Expr::Lit(Scalar::Str(s))),
            Tok::Ident(name) => {
                if name == "True" || name == "true" {
                    return Ok(Expr::Lit(Scalar::Bool(true)));
                }
                if name == "False" || name == "false" {
                    return Ok(Expr::Lit(Scalar::Bool(false)));
                }
                if matches!(self.peek(), Tok::LParen) {
                    self.bump();
                    let first = match self.bump() {
                        Tok::Ident(t) => t,
                        _ => return Err(format!("{name}() expects an artifact name")),
                    };
                    match name.as_str() {
                        "count" => {
                            if !matches!(self.bump(), Tok::RParen) {
                                return Err("count() expects ')'".into());
                            }
                            if !self.file_sets.contains(&first) {
                                return Err(format!(
                                    "unknown file or source set {first:?} in count()"
                                ));
                            }
                            return Ok(Expr::Var(format!("count({first})")));
                        }
                        "width" | "height" | "mean_luma" | "min_luma" | "max_luma" => {
                            if !matches!(self.bump(), Tok::RParen) {
                                return Err(format!("{name}() expects ')'"));
                            }
                            if !self.images.contains(&first) {
                                return Err(format!(
                                    "unknown image artifact {first:?} in {name}()"
                                ));
                            }
                            return Ok(Expr::Var(format!("{name}({first})")));
                        }
                        "pixel_rmse" => {
                            if !matches!(self.bump(), Tok::Comma) {
                                return Err("pixel_rmse(a, b) expects two image names".into());
                            }
                            let second = match self.bump() {
                                Tok::Ident(t) => t,
                                _ => {
                                    return Err(
                                        "pixel_rmse(a, b) expects a second image name".into()
                                    )
                                }
                            };
                            if !matches!(self.bump(), Tok::RParen) {
                                return Err("pixel_rmse() expects ')'".into());
                            }
                            if !self.images.contains(&first) {
                                return Err(format!(
                                    "unknown image artifact {first:?} in pixel_rmse()"
                                ));
                            }
                            if !self.images.contains(&second) {
                                return Err(format!(
                                    "unknown image artifact {second:?} in pixel_rmse()"
                                ));
                            }
                            return Ok(Expr::Var(format!("pixel_rmse({first},{second})")));
                        }
                        "universe_size"
                        | "covered_count"
                        | "gap_count"
                        | "waived_count"
                        | "covered_ratio"
                        | "race_count"
                        | "unfenced_race_count"
                        | "min_fallback_ms"
                        | "bridge_pair_count"
                        | "unpaired_bridge_count" => {
                            if !matches!(self.bump(), Tok::RParen) {
                                return Err(format!("{name}() expects ')'"));
                            }
                            if !self.universes.contains(&first) {
                                return Err(format!("unknown universe {first:?} in {name}()"));
                            }
                            return Ok(Expr::Var(format!("{name}({first})")));
                        }
                        "tier_count" | "tier_ratio" => {
                            if !matches!(self.bump(), Tok::Comma) {
                                return Err(format!(
                                    "{name}(u, \"tier\") expects a tier name argument"
                                ));
                            }
                            let tier_str = match self.bump() {
                                Tok::Str(t) => t,
                                _ => {
                                    return Err(format!(
                                        "{name}(u, \"tier\") expects a quoted tier name"
                                    ))
                                }
                            };
                            if !matches!(self.bump(), Tok::RParen) {
                                return Err(format!("{name}() expects ')'"));
                            }
                            if !self.universes.contains(&first) {
                                return Err(format!("unknown universe {first:?} in {name}()"));
                            }
                            if crate::complete::Tier::parse_required(&tier_str).is_none() {
                                return Err(format!(
                                    "unknown tier {tier_str:?} in {name}() (expected empirical, spec_code_bound, inductive_proved, trace_refined, or machine_proved)"
                                ));
                            }
                            return Ok(Expr::Var(format!("{name}({first},\"{tier_str}\")")));
                        }
                        _ => return Err(format!("unsupported call {name}()")),
                    }
                }
                if !matches!(self.peek(), Tok::Dot) {
                    return Err(format!(
                        "bare identifier {name:?} is not allowed; use json.field or count(set)"
                    ));
                }
                if !self.jsons.contains(&name) {
                    return Err(format!("unknown json artifact {name:?}"));
                }
                let mut path = name;
                while matches!(self.peek(), Tok::Dot) {
                    self.bump();
                    match self.bump() {
                        Tok::Ident(seg) => {
                            path.push('.');
                            path.push_str(&seg);
                        }
                        _ => return Err("expected field name after '.'".into()),
                    }
                }
                Ok(Expr::Var(path))
            }
            other => Err(format!("unexpected token {other:?}")),
        }
    }
}

pub fn parse_and_typecheck(
    text: &str,
    jsons: &BTreeSet<String>,
    file_sets: &BTreeSet<String>,
    images: &BTreeSet<String>,
    universes: &BTreeSet<String>,
) -> Result<(Expr, BTreeMap<String, Kind>), String> {
    if text.len() > MAX_EXPR_LEN {
        return Err("oversize expression".into());
    }
    let toks = tokenize(text)?;
    let mut parser = ExprParser {
        toks,
        pos: 0,
        jsons: jsons.clone(),
        file_sets: file_sets.clone(),
        images: images.clone(),
        universes: universes.clone(),
    };
    let expr = parser.parse_if()?;
    if !matches!(parser.peek(), Tok::Eof) {
        return Err(format!("unexpected trailing token {:?}", parser.peek()));
    }
    let mut vars = BTreeMap::new();
    let root = infer(&expr, Some(Kind::Bool), &mut vars)?;
    if root != Some(Kind::Bool) {
        return Err("check expression must be boolean".into());
    }
    if vars.is_empty() {
        return Err("check must reference at least one observed artifact field or probe".into());
    }
    Ok((expr, vars))
}

fn is_numeric_probe(name: &str) -> bool {
    name.starts_with("count(")
        || name.starts_with("width(")
        || name.starts_with("height(")
        || name.starts_with("mean_luma(")
        || name.starts_with("min_luma(")
        || name.starts_with("max_luma(")
        || name.starts_with("pixel_rmse(")
        || name.starts_with("universe_size(")
        || name.starts_with("covered_count(")
        || name.starts_with("gap_count(")
        || name.starts_with("waived_count(")
        || name.starts_with("covered_ratio(")
        || name.starts_with("tier_count(")
        || name.starts_with("tier_ratio(")
        || name.starts_with("race_count(")
        || name.starts_with("unfenced_race_count(")
        || name.starts_with("min_fallback_ms(")
        || name.starts_with("bridge_pair_count(")
        || name.starts_with("unpaired_bridge_count(")
}

fn record_var(
    name: &str,
    expected: Option<Kind>,
    vars: &mut BTreeMap<String, Kind>,
) -> Result<Option<Kind>, String> {
    if is_numeric_probe(name) {
        if let Some(k) = expected {
            if k != Kind::Num {
                return Err(format!("{name} returns number, expected {}", k.name()));
            }
        }
        vars.insert(name.to_string(), Kind::Num);
        return Ok(Some(Kind::Num));
    }
    if let Some(&prev) = vars.get(name) {
        if let Some(exp) = expected {
            if prev != exp {
                return Err(format!(
                    "inconsistent type for {name}: {} vs {}",
                    prev.name(),
                    exp.name()
                ));
            }
        }
        return Ok(Some(prev));
    }
    if let Some(exp) = expected {
        vars.insert(name.to_string(), exp);
        return Ok(Some(exp));
    }
    Ok(None)
}

fn infer(
    expr: &Expr,
    expected: Option<Kind>,
    vars: &mut BTreeMap<String, Kind>,
) -> Result<Option<Kind>, String> {
    match expr {
        Expr::Lit(s) => {
            let k = s.kind();
            if let Some(exp) = expected {
                if exp != k {
                    return Err(format!("expected {}, got {}", exp.name(), k.name()));
                }
            }
            Ok(Some(k))
        }
        Expr::Var(name) => record_var(name, expected, vars),
        Expr::Not(inner) => {
            if let Some(exp) = expected {
                if exp != Kind::Bool {
                    return Err("not produces bool".into());
                }
            }
            infer(inner, Some(Kind::Bool), vars)?;
            Ok(Some(Kind::Bool))
        }
        Expr::Neg(inner) => {
            if let Some(exp) = expected {
                if exp != Kind::Num {
                    return Err("unary minus produces number".into());
                }
            }
            infer(inner, Some(Kind::Num), vars)?;
            Ok(Some(Kind::Num))
        }
        Expr::And(xs) | Expr::Or(xs) => {
            if let Some(exp) = expected {
                if exp != Kind::Bool {
                    return Err("boolean operator produces bool".into());
                }
            }
            for x in xs {
                infer(x, Some(Kind::Bool), vars)?;
            }
            Ok(Some(Kind::Bool))
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            infer(cond, Some(Kind::Bool), vars)?;
            let tb = infer(then_br, expected, vars)?;
            let te = infer(else_br, tb.or(expected), vars)?;
            let tb = if tb.is_none() && te.is_some() {
                infer(then_br, te, vars)?
            } else {
                tb
            };
            if tb.is_none() || tb != te {
                return Err("conditional branches must agree on type".into());
            }
            Ok(tb)
        }
        Expr::BinArith(op, l, r) => {
            if let Some(exp) = expected {
                if exp != Kind::Num {
                    return Err("arithmetic produces number".into());
                }
            }
            infer(l, Some(Kind::Num), vars)?;
            infer(r, Some(Kind::Num), vars)?;
            if *op == ArithOp::Div {
                match r.as_ref() {
                    Expr::Lit(Scalar::Num(v, _)) if *v > 0.0 => {}
                    _ => return Err("division requires a positive constant divisor".into()),
                }
            }
            Ok(Some(Kind::Num))
        }
        Expr::Cmp(op, l, r) => {
            if let Some(exp) = expected {
                if exp != Kind::Bool {
                    return Err("comparison produces bool".into());
                }
            }
            match op {
                CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {
                    infer(l, Some(Kind::Num), vars)?;
                    infer(r, Some(Kind::Num), vars)?;
                }
                CmpOp::Eq | CmpOp::Ne => {
                    let lt = infer(l, None, vars)?;
                    let rt = infer(r, lt, vars)?;
                    let lt = if lt.is_none() && rt.is_some() {
                        infer(l, rt, vars)?
                    } else {
                        lt
                    };
                    if lt.is_none() || lt != rt {
                        return Err("comparison operands must share a known type".into());
                    }
                }
            }
            Ok(Some(Kind::Bool))
        }
    }
}

pub fn to_smt(expr: &Expr, env: &BTreeMap<String, String>) -> Result<String, String> {
    match expr {
        Expr::Lit(s) => s.to_smt(),
        Expr::Var(name) => env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("missing SMT binding for {name}")),
        Expr::Not(e) => Ok(format!("(not {})", to_smt(e, env)?)),
        Expr::Neg(e) => Ok(format!("(- {})", to_smt(e, env)?)),
        Expr::And(xs) => {
            let parts: Result<Vec<_>, _> = xs.iter().map(|x| to_smt(x, env)).collect();
            Ok(format!("(and {})", parts?.join(" ")))
        }
        Expr::Or(xs) => {
            let parts: Result<Vec<_>, _> = xs.iter().map(|x| to_smt(x, env)).collect();
            Ok(format!("(or {})", parts?.join(" ")))
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => Ok(format!(
            "(ite {} {} {})",
            to_smt(cond, env)?,
            to_smt(then_br, env)?,
            to_smt(else_br, env)?
        )),
        Expr::BinArith(op, l, r) => {
            let sym = match op {
                ArithOp::Add => "+",
                ArithOp::Sub => "-",
                ArithOp::Mul => "*",
                ArithOp::Div => "/",
            };
            Ok(format!("({sym} {} {})", to_smt(l, env)?, to_smt(r, env)?))
        }
        Expr::Cmp(op, l, r) => {
            let sym = match op {
                CmpOp::Eq => "=",
                CmpOp::Ne => "distinct",
                CmpOp::Lt => "<",
                CmpOp::Le => "<=",
                CmpOp::Gt => ">",
                CmpOp::Ge => ">=",
            };
            Ok(format!("({sym} {} {})", to_smt(l, env)?, to_smt(r, env)?))
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Val {
    Num(f64),
    Bool(bool),
    Str(String),
}

pub fn eval(expr: &Expr, values: &BTreeMap<String, Val>) -> Result<Val, String> {
    match expr {
        Expr::Lit(Scalar::Num(n, _)) => Ok(Val::Num(*n)),
        Expr::Lit(Scalar::Bool(b)) => Ok(Val::Bool(*b)),
        Expr::Lit(Scalar::Str(s)) => Ok(Val::Str(s.clone())),
        Expr::Var(name) => values
            .get(name)
            .cloned()
            .ok_or_else(|| format!("missing runtime value for {name}")),
        Expr::Not(e) => match eval(e, values)? {
            Val::Bool(b) => Ok(Val::Bool(!b)),
            _ => Err("not expects bool".into()),
        },
        Expr::Neg(e) => match eval(e, values)? {
            Val::Num(n) => Ok(Val::Num(-n)),
            _ => Err("neg expects number".into()),
        },
        Expr::And(xs) => {
            for x in xs {
                match eval(x, values)? {
                    Val::Bool(false) => return Ok(Val::Bool(false)),
                    Val::Bool(true) => {}
                    _ => return Err("and expects bool".into()),
                }
            }
            Ok(Val::Bool(true))
        }
        Expr::Or(xs) => {
            for x in xs {
                match eval(x, values)? {
                    Val::Bool(true) => return Ok(Val::Bool(true)),
                    Val::Bool(false) => {}
                    _ => return Err("or expects bool".into()),
                }
            }
            Ok(Val::Bool(false))
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => match eval(cond, values)? {
            Val::Bool(true) => eval(then_br, values),
            Val::Bool(false) => eval(else_br, values),
            _ => Err("if condition expects bool".into()),
        },
        Expr::BinArith(op, l, r) => match (eval(l, values)?, eval(r, values)?) {
            (Val::Num(a), Val::Num(b)) => Ok(Val::Num(match op {
                ArithOp::Add => a + b,
                ArithOp::Sub => a - b,
                ArithOp::Mul => a * b,
                ArithOp::Div => a / b,
            })),
            _ => Err("arithmetic expects numbers".into()),
        },
        Expr::Cmp(op, l, r) => match (eval(l, values)?, eval(r, values)?) {
            (Val::Num(a), Val::Num(b)) => Ok(Val::Bool(match op {
                CmpOp::Eq => a == b,
                CmpOp::Ne => a != b,
                CmpOp::Lt => a < b,
                CmpOp::Le => a <= b,
                CmpOp::Gt => a > b,
                CmpOp::Ge => a >= b,
            })),
            (Val::Bool(a), Val::Bool(b)) => Ok(Val::Bool(match op {
                CmpOp::Eq => a == b,
                CmpOp::Ne => a != b,
                _ => return Err("ordered comparison on bool".into()),
            })),
            (Val::Str(a), Val::Str(b)) => Ok(Val::Bool(match op {
                CmpOp::Eq => a == b,
                CmpOp::Ne => a != b,
                _ => return Err("ordered comparison on string".into()),
            })),
            _ => Err("mismatched comparison types".into()),
        },
    }
}
