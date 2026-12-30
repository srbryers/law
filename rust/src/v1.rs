//! Native Rust implementation of Law v1 core:
//! Contracts over mathematical integers, booleans, synchronous state,
//! Z3 inductive proofs, mandatory `reject` controls, and concrete trace replay.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use crate::arm64;
use crate::contract::{parse_z3_info_version, run_z3};
use crate::json::{self, Json};
use crate::sha256::sha256_hex;

const MAX_LAW_BYTES: usize = 65_536;
const MAX_EXPR_LEN: usize = 2048;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(static type tag for Law v1 expressions)
pub enum V1Type {
    Int,
    Bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum V1Val {
    Int(i128),
    Bool(bool),
}

impl V1Val {
    fn to_smt(self) -> String {
        match self {
            V1Val::Bool(b) => if b { "true" } else { "false" }.into(),
            V1Val::Int(n) => {
                if n >= 0 {
                    format!("{n}")
                } else {
                    format!("(- {})", n.unsigned_abs())
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(static operator tag for Law v1 expressions)
pub(crate) enum BinOp {
    Add,
    Sub,
    Mul,
    FloorDiv,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone)]
pub(crate) enum V1Expr {
    Var(String),
    Int(i128),
    Bool(bool),
    Not(Box<V1Expr>),
    Neg(Box<V1Expr>),
    And(Vec<V1Expr>),
    Or(Vec<V1Expr>),
    If(Box<V1Expr>, Box<V1Expr>, Box<V1Expr>),
    Bin(BinOp, Box<V1Expr>, Box<V1Expr>),
}

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Ident(String),
    Int(i128),
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
    SlashSlash,
    Percent,
    EqEq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
    Eof,
}

fn is_valid_name(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !matches!(
            s,
            "and"
                | "or"
                | "not"
                | "if"
                | "else"
                | "True"
                | "False"
                | "None"
                | "in"
                | "is"
                | "def"
                | "class"
                | "return"
                | "import"
                | "from"
                | "for"
                | "while"
                | "pass"
                | "lambda"
        )
}

fn tokenize_v1(s: &str) -> Result<Vec<Tok>, String> {
    let b = s.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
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
            b'%' => {
                out.push(Tok::Percent);
                i += 1;
            }
            b'/' if i + 1 < b.len() && b[i + 1] == b'/' => {
                out.push(Tok::SlashSlash);
                i += 2;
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
            b'0'..=b'9' => {
                let start = i;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                if i < b.len() && b[i] == b'.' {
                    return Err("only int and bool literals".into());
                }
                let n: i128 = s[start..i]
                    .parse()
                    .map_err(|_| format!("integer overflow in literal {}", &s[start..i]))?;
                out.push(Tok::Int(n));
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                out.push(Tok::Ident(s[start..i].to_string()));
            }
            other => {
                return Err(format!(
                    "unsupported expression character '{}'",
                    other as char
                ))
            }
        }
    }
    out.push(Tok::Eof);
    Ok(out)
}

struct V1Parser {
    toks: Vec<Tok>,
    pos: usize,
}

impl V1Parser {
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

    fn parse_if(&mut self) -> Result<V1Expr, String> {
        let body = self.parse_or()?;
        if self.is_kw("if") {
            self.bump();
            let cond = self.parse_or()?;
            if !self.is_kw("else") {
                return Err("bad conditional".into());
            }
            self.bump();
            let orelse = self.parse_if()?;
            Ok(V1Expr::If(Box::new(cond), Box::new(body), Box::new(orelse)))
        } else {
            Ok(body)
        }
    }

    fn parse_or(&mut self) -> Result<V1Expr, String> {
        let mut xs = vec![self.parse_and()?];
        while self.is_kw("or") {
            self.bump();
            xs.push(self.parse_and()?);
        }
        if xs.len() == 1 {
            Ok(xs.pop().unwrap())
        } else {
            Ok(V1Expr::Or(xs))
        }
    }

    fn parse_and(&mut self) -> Result<V1Expr, String> {
        let mut xs = vec![self.parse_not()?];
        while self.is_kw("and") {
            self.bump();
            xs.push(self.parse_not()?);
        }
        if xs.len() == 1 {
            Ok(xs.pop().unwrap())
        } else {
            Ok(V1Expr::And(xs))
        }
    }

    fn parse_not(&mut self) -> Result<V1Expr, String> {
        if self.is_kw("not") {
            self.bump();
            Ok(V1Expr::Not(Box::new(self.parse_not()?)))
        } else {
            self.parse_cmp()
        }
    }

    fn parse_cmp(&mut self) -> Result<V1Expr, String> {
        let left = self.parse_add()?;
        let op = match self.peek() {
            Tok::EqEq => Some(BinOp::Eq),
            Tok::NotEq => Some(BinOp::Ne),
            Tok::Lt => Some(BinOp::Lt),
            Tok::Le => Some(BinOp::Le),
            Tok::Gt => Some(BinOp::Gt),
            Tok::Ge => Some(BinOp::Ge),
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
            Ok(V1Expr::Bin(op, Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn parse_add(&mut self) -> Result<V1Expr, String> {
        let mut left = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Tok::Plus => BinOp::Add,
                Tok::Minus => BinOp::Sub,
                _ => break,
            };
            self.bump();
            let right = self.parse_mul()?;
            left = V1Expr::Bin(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<V1Expr, String> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.peek() {
                Tok::Star => BinOp::Mul,
                Tok::SlashSlash => BinOp::FloorDiv,
                Tok::Percent => BinOp::Mod,
                _ => break,
            };
            self.bump();
            let right = self.parse_unary()?;
            left = V1Expr::Bin(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<V1Expr, String> {
        if matches!(self.peek(), Tok::Minus) {
            self.bump();
            let inner = self.parse_unary()?;
            if let V1Expr::Int(n) = inner {
                return Ok(V1Expr::Int(-n));
            }
            return Ok(V1Expr::Neg(Box::new(inner)));
        }
        self.parse_atom()
    }

    fn parse_atom(&mut self) -> Result<V1Expr, String> {
        match self.bump() {
            Tok::LParen => {
                let e = self.parse_if()?;
                if !matches!(self.bump(), Tok::RParen) {
                    return Err("missing ')'".into());
                }
                Ok(e)
            }
            Tok::Int(n) => Ok(V1Expr::Int(n)),
            Tok::Ident(name) => {
                if matches!(self.peek(), Tok::LParen) {
                    return Err("unsupported expression Call".into());
                }
                if name == "True" {
                    Ok(V1Expr::Bool(true))
                } else if name == "False" {
                    Ok(V1Expr::Bool(false))
                } else {
                    Ok(V1Expr::Var(name))
                }
            }
            other => Err(format!("unsupported expression {other:?}")),
        }
    }
}

fn parse_v1_expr(
    text: &str,
    scope: &crate::json::SmallMap<String, V1Type>,
    want: V1Type,
) -> Result<V1Expr, String> {
    if text.len() > MAX_EXPR_LEN {
        return Err("oversize expression".into());
    }
    let toks = tokenize_v1(text)?;
    let mut p = V1Parser { toks, pos: 0 };
    let e = p.parse_if()?;
    if !matches!(p.peek(), Tok::Eof) {
        return Err(format!("unsupported expression trailing {:?}", p.peek()));
    }
    let got = typecheck(&e, scope)?;
    if got != want {
        return Err("expression has wrong type".into());
    }
    Ok(e)
}

fn typecheck(e: &V1Expr, scope: &crate::json::SmallMap<String, V1Type>) -> Result<V1Type, String> {
    match e {
        V1Expr::Var(name) => scope
            .get(name)
            .copied()
            .ok_or_else(|| format!("unknown or forward reference {name}")),
        V1Expr::Int(_) => Ok(V1Type::Int),
        V1Expr::Bool(_) => Ok(V1Type::Bool),
        V1Expr::Not(x) => {
            if typecheck(x, scope)? != V1Type::Bool {
                return Err("bad unary operand".into());
            }
            Ok(V1Type::Bool)
        }
        V1Expr::Neg(x) => {
            if typecheck(x, scope)? != V1Type::Int {
                return Err("bad unary operand".into());
            }
            Ok(V1Type::Int)
        }
        V1Expr::And(xs) | V1Expr::Or(xs) => {
            for x in xs {
                if typecheck(x, scope)? != V1Type::Bool {
                    return Err("boolean operands required".into());
                }
            }
            Ok(V1Type::Bool)
        }
        V1Expr::If(c, t, f) => {
            if typecheck(c, scope)? != V1Type::Bool {
                return Err("bad conditional".into());
            }
            let tt = typecheck(t, scope)?;
            let ft = typecheck(f, scope)?;
            if tt != ft {
                return Err("bad conditional".into());
            }
            Ok(tt)
        }
        V1Expr::Bin(op, l, r) => {
            let lt = typecheck(l, scope)?;
            let rt = typecheck(r, scope)?;
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::FloorDiv | BinOp::Mod => {
                    if lt != V1Type::Int || rt != V1Type::Int {
                        return Err("bad arithmetic".into());
                    }
                    if matches!(op, BinOp::FloorDiv | BinOp::Mod) {
                        match r.as_ref() {
                            V1Expr::Int(d) if *d > 0 => {}
                            _ => return Err("positive literal divisor required".into()),
                        }
                    }
                    Ok(V1Type::Int)
                }
                BinOp::Eq | BinOp::Ne => {
                    if lt != rt {
                        return Err("bad comparison".into());
                    }
                    Ok(V1Type::Bool)
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    if lt != V1Type::Int || rt != V1Type::Int {
                        return Err("bad comparison".into());
                    }
                    Ok(V1Type::Bool)
                }
            }
        }
    }
}

fn to_smt(e: &V1Expr, env: &BTreeMap<String, String>) -> String {
    match e {
        V1Expr::Var(k) => env[k].clone(),
        V1Expr::Int(n) => V1Val::Int(*n).to_smt(),
        V1Expr::Bool(b) => V1Val::Bool(*b).to_smt(),
        V1Expr::Not(x) => format!("(not {})", to_smt(x, env)),
        V1Expr::Neg(x) => format!("(- {})", to_smt(x, env)),
        V1Expr::And(xs) => format!(
            "(and {})",
            xs.iter()
                .map(|x| to_smt(x, env))
                .collect::<Vec<_>>()
                .join(" ")
        ),
        V1Expr::Or(xs) => format!(
            "(or {})",
            xs.iter()
                .map(|x| to_smt(x, env))
                .collect::<Vec<_>>()
                .join(" ")
        ),
        V1Expr::If(c, t, f) => format!(
            "(ite {} {} {})",
            to_smt(c, env),
            to_smt(t, env),
            to_smt(f, env)
        ),
        V1Expr::Bin(op, l, r) => {
            let sym = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::FloorDiv => "div",
                BinOp::Mod => "mod",
                BinOp::Eq => "=",
                BinOp::Ne => "distinct",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
            };
            format!("({sym} {} {})", to_smt(l, env), to_smt(r, env))
        }
    }
}

fn floor_div_mod(a: i128, b: i128) -> (i128, i128) {
    // Python & SMT-LIB Euclidean/floor division for positive divisor b > 0
    let r = a.rem_euclid(b);
    let q = (a - r) / b;
    (q, r)
}

fn eval_v1(e: &V1Expr, vals: &crate::json::SmallMap<String, V1Val>) -> Result<V1Val, String> {
    match e {
        V1Expr::Var(k) => vals
            .get(k)
            .copied()
            .ok_or_else(|| format!("missing value {k}")),
        V1Expr::Int(n) => Ok(V1Val::Int(*n)),
        V1Expr::Bool(b) => Ok(V1Val::Bool(*b)),
        V1Expr::Not(x) => match eval_v1(x, vals)? {
            V1Val::Bool(b) => Ok(V1Val::Bool(!b)),
            _ => Err("bad unary operand".into()),
        },
        V1Expr::Neg(x) => match eval_v1(x, vals)? {
            V1Val::Int(n) => Ok(V1Val::Int(-n)),
            _ => Err("bad unary operand".into()),
        },
        V1Expr::And(xs) => {
            for x in xs {
                if eval_v1(x, vals)? == V1Val::Bool(false) {
                    return Ok(V1Val::Bool(false));
                }
            }
            Ok(V1Val::Bool(true))
        }
        V1Expr::Or(xs) => {
            for x in xs {
                if eval_v1(x, vals)? == V1Val::Bool(true) {
                    return Ok(V1Val::Bool(true));
                }
            }
            Ok(V1Val::Bool(false))
        }
        V1Expr::If(c, t, f) => {
            if eval_v1(c, vals)? == V1Val::Bool(true) {
                eval_v1(t, vals)
            } else {
                eval_v1(f, vals)
            }
        }
        V1Expr::Bin(op, l, r) => {
            let lv = eval_v1(l, vals)?;
            let rv = eval_v1(r, vals)?;
            match (op, lv, rv) {
                (BinOp::Add, V1Val::Int(a), V1Val::Int(b)) => Ok(V1Val::Int(a + b)),
                (BinOp::Sub, V1Val::Int(a), V1Val::Int(b)) => Ok(V1Val::Int(a - b)),
                (BinOp::Mul, V1Val::Int(a), V1Val::Int(b)) => Ok(V1Val::Int(a * b)),
                (BinOp::FloorDiv, V1Val::Int(a), V1Val::Int(b)) => {
                    Ok(V1Val::Int(floor_div_mod(a, b).0))
                }
                (BinOp::Mod, V1Val::Int(a), V1Val::Int(b)) => Ok(V1Val::Int(floor_div_mod(a, b).1)),
                (BinOp::Eq, a, b) => Ok(V1Val::Bool(a == b)),
                (BinOp::Ne, a, b) => Ok(V1Val::Bool(a != b)),
                (BinOp::Lt, V1Val::Int(a), V1Val::Int(b)) => Ok(V1Val::Bool(a < b)),
                (BinOp::Le, V1Val::Int(a), V1Val::Int(b)) => Ok(V1Val::Bool(a <= b)),
                (BinOp::Gt, V1Val::Int(a), V1Val::Int(b)) => Ok(V1Val::Bool(a > b)),
                (BinOp::Ge, V1Val::Int(a), V1Val::Int(b)) => Ok(V1Val::Bool(a >= b)),
                _ => Err("bad binary operand types".into()),
            }
        }
    }
}

pub struct LawV1 {
    pub name: String,
    pub(crate) machine: Option<String>,
    pub(crate) input_order: Vec<String>,
    inputs: crate::json::SmallMap<String, V1Type>,
    pub(crate) initial: crate::json::SmallMap<String, V1Val>,
    pub(crate) outputs: crate::json::SmallMap<String, V1Expr>,
    updates: crate::json::SmallMap<String, V1Expr>,
    pub(crate) assume: Vec<V1Expr>,
    invariants: crate::json::SmallMap<String, V1Expr>,
    checks: crate::json::SmallMap<String, V1Expr>,
    controls: crate::json::SmallMap<String, (String, V1Expr)>,
    covers: crate::json::SmallMap<String, V1Expr>,
    pub(crate) types: crate::json::SmallMap<String, V1Type>,
    exhaustive: bool,
}

impl LawV1 {
    pub fn parse(source: &str) -> Result<Self, String> {
        if source.len() > MAX_LAW_BYTES {
            return Err("law too large".into());
        }
        let mut name: Option<String> = None;
        let mut machine: Option<String> = None;
        let mut input_order: Vec<String> = Vec::new();
        let mut inputs = crate::json::SmallMap::new();
        let mut initial: crate::json::SmallMap<String, V1Val> = crate::json::SmallMap::new();
        let mut outputs = crate::json::SmallMap::new();
        let mut updates = crate::json::SmallMap::new();
        let mut assume = Vec::new();
        let mut invariants = crate::json::SmallMap::new();
        let mut checks = crate::json::SmallMap::new();
        let mut controls = crate::json::SmallMap::new();
        let mut covers = crate::json::SmallMap::new();
        let mut types = crate::json::SmallMap::new();
        let mut exhaustive = false;

        for (idx, raw) in source.lines().enumerate() {
            let lineno = idx + 1;
            let s = raw.split('#').next().unwrap_or("").trim();
            if s.is_empty() {
                continue;
            }
            let step = (|| -> Result<(), String> {
                if name.is_none() {
                    let rest = s
                        .strip_prefix("law ")
                        .map(str::trim)
                        .ok_or_else(|| "expected law name".to_string())?;
                    if !is_valid_name(rest) {
                        return Err("expected law name".into());
                    }
                    name = Some(rest.to_string());
                    return Ok(());
                }
                let mut base = inputs.clone();
                for (k, v) in &initial {
                    base.insert(
                        k.clone(),
                        match v {
                            V1Val::Int(_) => V1Type::Int,
                            V1Val::Bool(_) => V1Type::Bool,
                        },
                    );
                }
                if let Some(rest) = s.strip_prefix("machine arm64-macos ") {
                    let sym = rest.trim();
                    if machine.is_some() || !is_valid_name(sym) {
                        return Err("duplicate or invalid machine target".into());
                    }
                    machine = Some(sym.to_string());
                    return Ok(());
                }
                if s == "exhaustive" {
                    if exhaustive {
                        return Err("duplicate exhaustive".into());
                    }
                    exhaustive = true;
                    return Ok(());
                }
                if let Some(rest) = s.strip_prefix("assume ") {
                    assume.push(parse_v1_expr(rest.trim(), &inputs, V1Type::Bool)?);
                    return Ok(());
                }
                if let Some((decl, rest)) = s
                    .strip_prefix("input ")
                    .map(|r| ("input", r))
                    .or_else(|| s.strip_prefix("state ").map(|r| ("state", r)))
                    .or_else(|| s.strip_prefix("output ").map(|r| ("output", r)))
                {
                    let (lhs, rhs_opt) = match rest.split_once(" = ") {
                        Some((l, r)) => (l.trim(), Some(r.trim())),
                        None => (rest.trim(), None),
                    };
                    let (key_raw, ty_raw) = lhs
                        .split_once(':')
                        .ok_or_else(|| "invalid declaration".to_string())?;
                    let key = key_raw.trim();
                    let ty = match ty_raw.trim() {
                        "int" => V1Type::Int,
                        "bool" => V1Type::Bool,
                        _ => return Err("only int or bool types supported".into()),
                    };
                    if !is_valid_name(key) || types.contains_key(key) {
                        return Err(format!("duplicate or reserved name {key}"));
                    }
                    match decl {
                        "input" => {
                            if rhs_opt.is_some() {
                                return Err("input cannot have a default".into());
                            }
                            input_order.push(key.to_string());
                            inputs.insert(key.to_string(), ty);
                        }
                        "state" => {
                            let rhs = rhs_opt
                                .ok_or_else(|| "state needs an initial value".to_string())?;
                            let e = parse_v1_expr(rhs, &crate::json::SmallMap::new(), ty)?;
                            let v = eval_v1(&e, &crate::json::SmallMap::new())?;
                            initial.insert(key.to_string(), v);
                        }
                        "output" => {
                            let rhs =
                                rhs_opt.ok_or_else(|| "output needs a definition".to_string())?;
                            let e = parse_v1_expr(rhs, &base, ty)?;
                            outputs.insert(key.to_string(), e);
                        }
                        _ => unreachable!(),
                    }
                    types.insert(key.to_string(), ty);
                    return Ok(());
                }
                if let Some(rest) = s.strip_prefix("reject ") {
                    let (key_raw, rhs_raw) = rest
                        .split_once(':')
                        .ok_or_else(|| "invalid rejection control".to_string())?;
                    let key = key_raw.trim();
                    let (target_raw, expr_raw) = rhs_raw
                        .split_once(" = ")
                        .ok_or_else(|| "invalid rejection control".to_string())?;
                    let target = target_raw.trim();
                    if !outputs.contains_key(target)
                        || controls.contains_key(key)
                        || !is_valid_name(key)
                    {
                        return Err("invalid rejection control".into());
                    }
                    let e = parse_v1_expr(expr_raw.trim(), &base, types[target])?;
                    controls.insert(key.to_string(), (target.to_string(), e));
                    return Ok(());
                }
                let (decl, rest) = s
                    .strip_prefix("check ")
                    .map(|r| ("check", r))
                    .or_else(|| s.strip_prefix("invariant ").map(|r| ("invariant", r)))
                    .or_else(|| s.strip_prefix("update ").map(|r| ("update", r)))
                    .or_else(|| s.strip_prefix("cover ").map(|r| ("cover", r)))
                    .ok_or_else(|| "invalid statement".to_string())?;
                let (key_raw, rhs_raw) = rest
                    .split_once(" = ")
                    .ok_or_else(|| "invalid statement".to_string())?;
                let key = key_raw.trim();
                if !is_valid_name(key) {
                    return Err("invalid statement".into());
                }
                if decl == "update" {
                    if !initial.contains_key(key) || updates.contains_key(key) {
                        return Err("invalid update".into());
                    }
                    updates.insert(
                        key.to_string(),
                        parse_v1_expr(rhs_raw.trim(), &types, types[key])?,
                    );
                    return Ok(());
                }
                if checks.contains_key(key)
                    || invariants.contains_key(key)
                    || covers.contains_key(key)
                {
                    return Err("duplicate predicate".into());
                }
                match decl {
                    "invariant" => {
                        let mut st_scope: crate::json::SmallMap<String, V1Type> =
                            crate::json::SmallMap::new();
                        for (k, v) in &initial {
                            st_scope.insert(
                                k.clone(),
                                match v {
                                    V1Val::Int(_) => V1Type::Int,
                                    V1Val::Bool(_) => V1Type::Bool,
                                },
                            );
                        }
                        invariants.insert(
                            key.to_string(),
                            parse_v1_expr(rhs_raw.trim(), &st_scope, V1Type::Bool)?,
                        );
                    }
                    "cover" => {
                        covers.insert(
                            key.to_string(),
                            parse_v1_expr(rhs_raw.trim(), &base, V1Type::Bool)?,
                        );
                    }
                    "check" => {
                        checks.insert(
                            key.to_string(),
                            parse_v1_expr(rhs_raw.trim(), &types, V1Type::Bool)?,
                        );
                    }
                    _ => unreachable!(),
                }
                Ok(())
            })();
            if let Err(e) = step {
                return Err(format!("line {lineno}: {e}"));
            }
        }

        let name = name.ok_or_else(|| "missing declaration".to_string())?;
        if inputs.is_empty() || outputs.is_empty() || checks.is_empty() {
            return Err("missing declaration".into());
        }
        let init_keys = crate::json::bset(initial.keys());
        let upd_keys = crate::json::bset(updates.keys());
        if init_keys != upd_keys {
            return Err("every state needs one update".into());
        }
        if initial.is_empty() != invariants.is_empty() {
            return Err("state requires invariants".into());
        }
        let prop_keys = crate::json::bset(checks.keys().chain(invariants.keys()));
        let ctrl_keys = crate::json::bset(controls.keys());
        if ctrl_keys != prop_keys {
            return Err("one reject per check and invariant required".into());
        }
        if covers.is_empty() && !exhaustive {
            return Err("declare coverage".into());
        }
        if exhaustive
            && (!initial.is_empty()
                || inputs.len() > 12
                || inputs.values().any(|t| *t != V1Type::Bool))
        {
            return Err("exhaustive accepts up to 12 boolean inputs without state".into());
        }

        Ok(LawV1 {
            name,
            machine,
            input_order,
            inputs,
            initial,
            outputs,
            updates,
            assume,
            invariants,
            checks,
            controls,
            covers,
            types,
            exhaustive,
        })
    }

    pub fn prove(&self) -> Result<(Vec<String>, String), String> {
        let mut before: BTreeMap<String, String> = BTreeMap::new();
        for k in self.inputs.keys().chain(self.initial.keys()) {
            before.insert(k.clone(), format!("v_{k}"));
        }
        let mut decls = Vec::new();
        for (k, v) in &before {
            let sort = match self.types[k] {
                V1Type::Int => "Int",
                V1Type::Bool => "Bool",
            };
            decls.push(crate::json::s2("declare-const", v, sort));
        }
        let init: Vec<String> = self
            .initial
            .iter()
            .map(|(k, v)| format!("(= {} {})", before[k], v.to_smt()))
            .collect();
        let guards: Vec<String> = self.assume.iter().map(|a| to_smt(a, &before)).collect();
        let prior: Vec<String> = self
            .invariants
            .values()
            .map(|a| to_smt(a, &before))
            .collect();

        if self.exhaustive && !guards.is_empty() {
            return Err("exhaustive requires unrestricted inputs".into());
        }

        let mut jobs: Vec<(String, Vec<String>, &'static str)> = Vec::new();
        let mut adm = init.clone();
        adm.extend(guards.iter().cloned());
        jobs.push(("admissible initial input".into(), adm, "sat"));

        for (k, e) in &self.covers {
            let mut t = guards.clone();
            t.extend(prior.iter().cloned());
            t.push(to_smt(e, &before));
            jobs.push((format!("cover {k}"), t, "sat"));
        }

        let post = |key: &str, mutation: Option<(&str, &V1Expr)>| -> String {
            let mut out = crate::json::bmap(
                self.outputs
                    .iter()
                    .map(|(k, e)| (k.clone(), to_smt(e, &before))),
            );
            if let Some((target, e)) = mutation {
                out.insert(target.to_string(), to_smt(e, &before));
            }
            let mut step = before.clone();
            step.extend(out);
            if let Some(chk) = self.checks.get(key) {
                to_smt(chk, &step)
            } else {
                let after = crate::json::bmap(
                    self.updates
                        .iter()
                        .map(|(k, e)| (k.clone(), to_smt(e, &step))),
                );
                to_smt(&self.invariants[key], &after)
            }
        };

        for (k, e) in &self.invariants {
            let mut t = init.clone();
            t.push(format!("(not {})", to_smt(e, &before)));
            jobs.push((format!("initial {k}"), t, "unsat"));
        }
        for (k, (target, mut_e)) in &self.controls {
            let mut pt = prior.clone();
            pt.extend(guards.iter().cloned());
            pt.push(format!("(not {})", post(k, None)));
            jobs.push((format!("prove {k}"), pt, "unsat"));

            let mut rt = init.clone();
            rt.extend(guards.iter().cloned());
            rt.push(format!("(not {})", post(k, Some((target, mut_e)))));
            jobs.push((format!("reject {k}"), rt, "sat"));
        }

        let mut script = String::from("(set-option :timeout 3000)\n(get-info :version)\n");
        for d in &decls {
            script.push_str(d);
            script.push('\n');
        }
        for (_, terms, _) in &jobs {
            script.push_str("(push)\n");
            for t in terms {
                script.push_str(&format!("(assert {t})\n"));
            }
            script.push_str("(check-sat)\n(pop)\n");
        }

        let lines = run_z3(&script)?;
        let ver = parse_z3_info_version(
            lines
                .first()
                .ok_or_else(|| "missing z3 version line".to_string())?,
        );
        let answers = &lines[1..];
        if answers.len() != jobs.len() {
            return Err("incomplete solver response".into());
        }
        let mut obligations = Vec::with_capacity(jobs.len());
        for ((label, terms, expected), ans) in jobs.into_iter().zip(answers.iter()) {
            let st = ans.trim();
            if st != expected {
                let mut detail = st.to_string();
                if st == "sat" && !before.is_empty() {
                    let mut w = String::from("(set-option :timeout 3000)\n");
                    for d in &decls {
                        w.push_str(d);
                        w.push('\n');
                    }
                    for t in &terms {
                        w.push_str(&format!("(assert {t})\n"));
                    }
                    let vs: Vec<&str> = before.values().map(String::as_str).collect();
                    w.push_str(&format!("(check-sat)\n(get-value ({}))\n", vs.join(" ")));
                    if let Ok(out) = run_z3(&w) {
                        detail = out.join(" ");
                    }
                }
                return Err(format!("{label}: expected {expected}, got {detail}"));
            }
            obligations.push(label);
        }
        Ok((obligations, ver))
    }

    pub fn replay(&self, doc: &Json) -> Result<usize, String> {
        let rows = doc.as_arr().ok_or_else(|| "empty trace".to_string())?;
        if rows.is_empty() {
            return Err("empty trace".into());
        }
        let expected_keys = crate::json::bset(self.inputs.keys().chain(self.outputs.keys()));
        let mut state = self.initial.clone();
        let mut hits: BTreeSet<String> = BTreeSet::new();
        let mut seen_inputs: BTreeSet<Vec<V1Val>> = BTreeSet::new();

        for (idx, row_json) in rows.iter().enumerate() {
            let i = idx + 1;
            let obj = row_json
                .as_obj()
                .ok_or_else(|| format!("row {i}: wrong fields"))?;
            let actual_keys = crate::json::bset(obj.keys());
            if actual_keys != expected_keys {
                return Err(format!("row {i}: wrong fields"));
            }
            let mut row_vals: crate::json::SmallMap<String, V1Val> = crate::json::SmallMap::new();
            for (k, v) in obj {
                let typed = match (self.types[k], v) {
                    (V1Type::Bool, Json::Bool(b)) => V1Val::Bool(*b),
                    (V1Type::Int, Json::Int(iv)) => {
                        if self.machine.is_some() && !(*iv >= -(1i128 << 63) && *iv < (1i128 << 63))
                        {
                            return Err("outside i64".into());
                        }
                        V1Val::Int(*iv)
                    }
                    (V1Type::Int, Json::Num(n)) if n.is_finite() && n.fract() == 0.0 => {
                        let iv = *n as i128;
                        if self.machine.is_some() && !(-(1i128 << 63)..(1i128 << 63)).contains(&iv)
                        {
                            return Err("outside i64".into());
                        }
                        V1Val::Int(iv)
                    }
                    _ => return Err(format!("row {i}: wrong type")),
                };
                row_vals.insert(k.clone(), typed);
            }
            let mut values = state.clone();
            values.extend(row_vals.iter().map(|(k, v)| (k.clone(), *v)));

            for a in &self.assume {
                if eval_v1(a, &values)? != V1Val::Bool(true) {
                    return Err(format!("row {i}: assumption violated"));
                }
            }
            for (k, e) in &self.covers {
                if eval_v1(e, &values)? == V1Val::Bool(true) {
                    hits.insert(k.clone());
                }
            }
            let in_tuple: Vec<V1Val> = self.inputs.keys().map(|k| row_vals[k]).collect();
            seen_inputs.insert(in_tuple);

            for (k, e) in &self.checks {
                if eval_v1(e, &values)? != V1Val::Bool(true) {
                    return Err(format!("row {i}: {k} fails"));
                }
            }
            for (k, e) in &self.outputs {
                if row_vals[k] != eval_v1(e, &values)? {
                    return Err(format!("row {i}: wrong {k}"));
                }
            }
            let mut next_state = crate::json::SmallMap::new();
            for (k, e) in &self.updates {
                next_state.insert(k.clone(), eval_v1(e, &values)?);
            }
            state = next_state;
            for (k, e) in &self.invariants {
                if eval_v1(e, &state)? != V1Val::Bool(true) {
                    return Err(format!("row {i}: {k} fails after update"));
                }
            }
        }

        let all_covers = crate::json::bset(self.covers.keys().cloned());
        if hits != all_covers {
            let missing: Vec<String> = all_covers.difference(&hits).cloned().collect();
            return Err(format!("missing coverage {:?}", missing));
        }
        if self.exhaustive {
            let need_n = 1usize << self.inputs.len();
            if seen_inputs.len() != rows.len() || rows.len() != need_n {
                return Err("missing or repeated boolean case".into());
            }
        }
        Ok(rows.len())
    }
}

pub fn verify(path: &Path, trace: Option<&Path>, binary: Option<&Path>) -> Result<Json, String> {
    let raw = fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let source = std::str::from_utf8(&raw).map_err(|_| "invalid UTF-8 in law file".to_string())?;
    let spec = LawV1::parse(source)?;
    let (obligations, solver_ver) = spec.prove()?;
    let exe_bytes = std::env::current_exe()
        .and_then(fs::read)
        .unwrap_or_default();

    let mut out = BTreeMap::new();
    out.insert("checker".into(), Json::Str(sha256_hex(&exe_bytes)));
    out.insert("engine".into(), Json::Str("rust-native".into()));
    out.insert("law".into(), Json::Str(spec.name.clone()));
    out.insert(
        "obligations".into(),
        Json::Arr(obligations.into_iter().map(Json::Str).collect()),
    );
    out.insert("solver".into(), Json::Str(solver_ver));
    out.insert("source".into(), Json::Str(sha256_hex(&raw)));
    out.insert("version".into(), Json::Num(1.0));

    if let Some(tp) = trace {
        let tbytes =
            fs::read(tp).map_err(|e| format!("cannot read trace {}: {e}", tp.display()))?;
        let tstr =
            std::str::from_utf8(&tbytes).map_err(|_| "invalid UTF-8 in trace".to_string())?;
        let doc = json::parse_strict(tstr)?;
        let n = spec.replay(&doc)?;
        out.insert("implementation".into(), Json::Str("replayed".into()));
        out.insert("rows".into(), Json::Num(n as f64));
        out.insert("trace".into(), Json::Str(sha256_hex(&tbytes)));
    } else {
        out.insert("implementation".into(), Json::Str("unmeasured".into()));
    }

    if spec.machine.is_some() || binary.is_some() {
        let (Some(_), Some(_), Some(bp)) = (&spec.machine, trace, binary) else {
            return Err("machine requires target, --trace and --binary".into());
        };
        let img = fs::read(bp).map_err(|e| format!("cannot read binary {}: {e}", bp.display()))?;
        let m = arm64::verify_int_binary(&spec, &img)?;
        out.insert("machine".into(), m);
    }
    Ok(Json::Obj(out))
}
