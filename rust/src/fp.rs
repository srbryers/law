//! Native Rust binary64 contracts (`abi f64 registers|predicate|buffers`)
//! and Apple Silicon arm64 floating-point / bounded-buffer translation validation.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

use crate::arm64::{bv, choose, condition, extract_function, instructions, neg, ConstRange, RET};
use crate::contract::{parse_z3_info_version, run_z3};
use crate::json::{self, Json};
use crate::sha256::sha256_hex;

const ZERO: &str = "(_ +zero 11 53)";
const FP: &str = "(_ FloatingPoint 11 53)";
pub(crate) const SPECIAL: [u64; 8] = [
    0x0000_0000_0000_0000,
    0x0000_0000_0000_0001,
    0x8000_0000_0000_0000,
    0x7FEF_FFFF_FFFF_FFFF,
    0x7FF0_0000_0000_0000,
    0xFFF0_0000_0000_0000,
    0x7FF8_0000_0000_0000,
    0x7FF0_0000_0000_0001,
];

static DOUBLING_OK: OnceLock<Result<(), String>> = OnceLock::new();
static GREATER_OK: OnceLock<Result<(), String>> = OnceLock::new();

pub(crate) fn fp_literal(bits: u64) -> String {
    format!("((_ to_fp 11 53) #x{bits:016x})")
}

fn integral(x: f64, mode: &str) -> f64 {
    if !x.is_finite() || x.abs() >= (1u64 << 52) as f64 {
        return x;
    }
    match mode {
        "ceil" => x.ceil(),
        "floor" => x.floor(),
        _ => x.round(), // nearest ties away from zero in Rust f64::round()
    }
}

fn fp_divide(a: f64, b: f64) -> f64 {
    if b != 0.0 {
        a / b
    } else if a.is_nan() || a == 0.0 {
        f64::NAN
    } else {
        f64::INFINITY.copysign(1.0f64.copysign(a) * 1.0f64.copysign(b))
    }
}

fn check_doubling_lemma() -> Result<(), String> {
    DOUBLING_OK
        .get_or_init(|| {
            let q = format!(
                "(set-logic QF_FPBV)\n(declare-const a {FP})\n(assert (distinct (fp.add RNE a a) (fp.mul RNE a {})))\n(check-sat)\n",
                fp_literal(2.0f64.to_bits())
            );
            let lines = run_z3(&q)?;
            if lines.first().map(|s| s.trim()) == Some("unsat") {
                Ok(())
            } else {
                Err("unproved doubling identity".into())
            }
        })
        .clone()
}

fn compare_flags(a: &str, b: &str) -> (String, String, String, String) {
    let lt = crate::json::s2("fp.lt", &a, &b);
    (
        lt.clone(),
        crate::json::s2("fp.eq", &a, &b),
        neg(&lt),
        format!("(or (fp.isNaN {a}) (fp.isNaN {b}))"),
    )
}

fn check_greater_lemma() -> Result<(), String> {
    GREATER_OK
        .get_or_init(|| {
            let f = compare_flags("a", "b");
            let c12 = condition(12, Some(&f))?;
            let q = format!(
                "(set-logic QF_FPBV)\n(declare-const a {FP})\n(declare-const b {FP})\n(assert (distinct {c12} (fp.gt a b)))\n(check-sat)\n"
            );
            let lines = run_z3(&q)?;
            if lines.first().map(|s| s.trim()) == Some("unsat") {
                Ok(())
            } else {
                Err("unproved comparison identity".into())
            }
        })
        .clone()
}

fn fp_arith_smt(op: &str, mut a: String, mut b: String) -> Result<String, String> {
    let mut op = op;
    if op == "add" && a == b {
        check_doubling_lemma()?;
        op = "mul";
        b = fp_literal(2.0f64.to_bits());
    }
    if (op == "mul" || op == "add") && a > b {
        std::mem::swap(&mut a, &mut b);
    }
    if a.len() + b.len() >= 32768 {
        return Err("expression expansion limit".into());
    }
    Ok(format!("(fp.{op} RNE {a} {b})"))
}

// --- Binary64 expression parser ---

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub(crate) enum FpExpr {
    Var(String),
    Const(f64),
    Bin(char, Box<FpExpr>, Box<FpExpr>),
    Call(String, Vec<FpExpr>),
    Cmp(String, Box<FpExpr>, Box<FpExpr>),
    And(Vec<FpExpr>),
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq)]
enum FTok {
    Ident(String),
    Num(f64),
    LParen,
    RParen,
    Comma,
    Plus,
    Minus,
    Star,
    Slash,
    Lt,
    Le,
    Gt,
    Ge,
    Eof,
}

fn lex_fp(s: &str) -> Result<Vec<FTok>, String> {
    let b = s.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'(' => {
                out.push(FTok::LParen);
                i += 1;
            }
            b')' => {
                out.push(FTok::RParen);
                i += 1;
            }
            b',' => {
                out.push(FTok::Comma);
                i += 1;
            }
            b'+' => {
                out.push(FTok::Plus);
                i += 1;
            }
            b'-' => {
                out.push(FTok::Minus);
                i += 1;
            }
            b'*' if i + 1 < b.len() && b[i + 1] == b'*' => {
                return Err("unsupported binary64 expression".into());
            }
            b'*' => {
                out.push(FTok::Star);
                i += 1;
            }
            b'/' => {
                out.push(FTok::Slash);
                i += 1;
            }
            b'<' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(FTok::Le);
                i += 2;
            }
            b'<' => {
                out.push(FTok::Lt);
                i += 1;
            }
            b'>' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(FTok::Ge);
                i += 2;
            }
            b'>' => {
                out.push(FTok::Gt);
                i += 1;
            }
            b'0'..=b'9' => {
                let start = i;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                if i < b.len() && b[i] == b'.' {
                    i += 1;
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                }
                if i < b.len() && matches!(b[i], b'e' | b'E') {
                    i += 1;
                    if i < b.len() && matches!(b[i], b'+' | b'-') {
                        i += 1;
                    }
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                }
                let raw = &s[start..i];
                if !raw.contains('.') && !raw.contains('e') && !raw.contains('E') {
                    return Err("binary64 literals must be decimal floats".into());
                }
                let v: f64 = raw
                    .parse()
                    .map_err(|_| "invalid float literal".to_string())?;
                if !v.is_finite() {
                    return Err("nonfinite literal".into());
                }
                out.push(FTok::Num(v));
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                out.push(FTok::Ident(s[start..i].to_string()));
            }
            _ => return Err("unsupported binary64 expression".into()),
        }
    }
    out.push(FTok::Eof);
    Ok(out)
}

struct FpParser {
    toks: Vec<FTok>,
    pos: usize,
}

impl FpParser {
    fn peek(&self) -> &FTok {
        self.toks.get(self.pos).unwrap_or(&FTok::Eof)
    }

    fn bump(&mut self) -> FTok {
        let t = self.peek().clone();
        if self.pos < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn parse_and(&mut self) -> Result<FpExpr, String> {
        let mut xs = vec![self.parse_cmp()?];
        while matches!(self.peek(), FTok::Ident(s) if s == "and") {
            self.bump();
            xs.push(self.parse_cmp()?);
        }
        if xs.len() == 1 {
            Ok(xs.pop().unwrap())
        } else {
            Ok(FpExpr::And(xs))
        }
    }

    fn parse_cmp(&mut self) -> Result<FpExpr, String> {
        let left = self.parse_add()?;
        let op = match self.peek() {
            FTok::Lt => Some("lt"),
            FTok::Le => Some("leq"),
            FTok::Gt => Some("gt"),
            FTok::Ge => Some("geq"),
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let right = self.parse_add()?;
            if matches!(self.peek(), FTok::Lt | FTok::Le | FTok::Gt | FTok::Ge) {
                return Err("unsupported comparison".into());
            }
            Ok(FpExpr::Cmp(op.into(), Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn parse_add(&mut self) -> Result<FpExpr, String> {
        let mut left = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                FTok::Plus => '+',
                FTok::Minus => '-',
                _ => break,
            };
            self.bump();
            let right = self.parse_mul()?;
            left = FpExpr::Bin(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<FpExpr, String> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.peek() {
                FTok::Star => '*',
                FTok::Slash => '/',
                _ => break,
            };
            self.bump();
            let right = self.parse_unary()?;
            left = FpExpr::Bin(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<FpExpr, String> {
        if matches!(self.peek(), FTok::Minus) {
            self.bump();
            match self.bump() {
                FTok::Num(v) => return Ok(FpExpr::Const(-v)),
                _ => return Err("unsupported binary64 expression".into()),
            }
        }
        self.parse_atom()
    }

    fn parse_atom(&mut self) -> Result<FpExpr, String> {
        match self.bump() {
            FTok::LParen => {
                let e = self.parse_and()?;
                if !matches!(self.bump(), FTok::RParen) {
                    return Err("missing ')'".into());
                }
                Ok(e)
            }
            FTok::Num(v) => Ok(FpExpr::Const(v)),
            FTok::Ident(name) => {
                if matches!(self.peek(), FTok::LParen) {
                    self.bump();
                    let mut args = Vec::new();
                    if !matches!(self.peek(), FTok::RParen) {
                        loop {
                            args.push(self.parse_and()?);
                            match self.peek() {
                                FTok::Comma => {
                                    self.bump();
                                }
                                FTok::RParen => break,
                                _ => return Err("unsupported binary64 expression".into()),
                            }
                        }
                    }
                    self.bump(); // ')'
                    Ok(FpExpr::Call(name, args))
                } else {
                    Ok(FpExpr::Var(name))
                }
            }
            _ => Err("unsupported binary64 expression".into()),
        }
    }
}

fn parse_fp_expr(raw: &str) -> Result<FpExpr, String> {
    let toks = lex_fp(raw)?;
    let mut p = FpParser { toks, pos: 0 };
    let e = p.parse_and()?;
    if !matches!(p.peek(), FTok::Eof) {
        return Err("unsupported binary64 expression".into());
    }
    Ok(e)
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub(crate) enum FpEval {
    F64(f64),
    Bool(bool),
}

fn eval_fp_concrete(e: &FpExpr, env: &BTreeMap<String, f64>) -> Result<FpEval, String> {
    let child_f64 = |c: &FpExpr| -> Result<f64, String> {
        match eval_fp_concrete(c, env)? {
            FpEval::F64(v) => Ok(v),
            FpEval::Bool(_) => Err("expected floating operand".into()),
        }
    };
    match e {
        FpExpr::Var(k) => env
            .get(k)
            .copied()
            .map(FpEval::F64)
            .ok_or_else(|| format!("unknown input {k}")),
        FpExpr::Const(v) => Ok(FpEval::F64(*v)),
        FpExpr::Bin(op, l, r) => {
            let a = child_f64(l)?;
            let b = child_f64(r)?;
            Ok(FpEval::F64(match op {
                '+' => a + b,
                '-' => a - b,
                '*' => a * b,
                '/' => fp_divide(a, b),
                _ => return Err("unsupported floating operation".into()),
            }))
        }
        FpExpr::Call(name, args) => match (name.as_str(), args.len()) {
            ("ceil" | "floor" | "nearest_away", 1) => {
                Ok(FpEval::F64(integral(child_f64(&args[0])?, name)))
            }
            ("minnum" | "maxnum", 2) => {
                let a = child_f64(&args[0])?;
                let b = match &args[1] {
                    FpExpr::Const(v) if *v != 0.0 => *v,
                    _ => return Err("need nonzero clamp constant".into()),
                };
                let res = if a.is_nan() {
                    b
                } else if name == "minnum" {
                    a.min(b)
                } else {
                    a.max(b)
                };
                Ok(FpEval::F64(res))
            }
            _ => Err("unsupported binary64 expression".into()),
        },
        FpExpr::Cmp(op, l, r) => {
            let a = child_f64(l)?;
            let b = child_f64(r)?;
            Ok(FpEval::Bool(match op.as_str() {
                "lt" => a < b,
                "gt" => a > b,
                "leq" => a <= b,
                "geq" => a >= b,
                _ => return Err("unsupported comparison".into()),
            }))
        }
        FpExpr::And(xs) => {
            for x in xs {
                match eval_fp_concrete(x, env)? {
                    FpEval::Bool(false) => return Ok(FpEval::Bool(false)),
                    FpEval::Bool(true) => {}
                    FpEval::F64(_) => return Err("expected predicates".into()),
                }
            }
            Ok(FpEval::Bool(true))
        }
    }
}

fn eval_fp_smt(
    e: &FpExpr,
    env: &BTreeMap<String, String>,
) -> Result<(&'static str, String), String> {
    let child_f64 = |c: &FpExpr| -> Result<String, String> {
        let (t, s) = eval_fp_smt(c, env)?;
        if t != "f64" {
            return Err("expected floating operand".into());
        }
        Ok(s)
    };
    match e {
        FpExpr::Var(k) => env
            .get(k)
            .cloned()
            .map(|s| ("f64", s))
            .ok_or_else(|| format!("unknown input {k}")),
        FpExpr::Const(v) => Ok(("f64", fp_literal(v.to_bits()))),
        FpExpr::Bin(op, l, r) => {
            let a = child_f64(l)?;
            if *op == '-' {
                if let FpExpr::Const(v) = r.as_ref() {
                    return Ok(("f64", fp_arith_smt("add", a, fp_literal((-v).to_bits()))?));
                }
            }
            let b = child_f64(r)?;
            let sym = match op {
                '+' => "add",
                '-' => "sub",
                '*' => "mul",
                '/' => "div",
                _ => return Err("unsupported floating operation".into()),
            };
            Ok(("f64", fp_arith_smt(sym, a, b)?))
        }
        FpExpr::Call(name, args) => match (name.as_str(), args.len()) {
            ("ceil" | "floor" | "nearest_away", 1) => {
                let a = child_f64(&args[0])?;
                let mode = match name.as_str() {
                    "ceil" => "RTP",
                    "floor" => "RTN",
                    _ => "RNA",
                };
                Ok(("f64", crate::json::s2("fp.roundToIntegral", &mode, &a)))
            }
            ("minnum" | "maxnum", 2) => {
                let a = child_f64(&args[0])?;
                let b = match &args[1] {
                    FpExpr::Const(v) if *v != 0.0 => fp_literal(v.to_bits()),
                    _ => return Err("need nonzero clamp constant".into()),
                };
                let short = &name[..3];
                Ok(("f64", format!("(fp.{short} {a} {b})")))
            }
            _ => Err("unsupported binary64 expression".into()),
        },
        FpExpr::Cmp(op, l, r) => {
            let a = child_f64(l)?;
            let b = child_f64(r)?;
            Ok(("bool", format!("(fp.{op} {a} {b})")))
        }
        FpExpr::And(xs) => {
            let mut terms = Vec::with_capacity(xs.len());
            for x in xs {
                let (t, s) = eval_fp_smt(x, env)?;
                if t != "bool" {
                    return Err("expected predicates".into());
                }
                terms.push(s);
            }
            Ok(("bool", format!("(and {})", terms.join(" "))))
        }
    }
}

pub struct FpContract {
    pub name: String,
    pub machine: String,
    pub abi: String, // registers | predicate | buffers
    pub inputs: Vec<String>,
    pub outputs: Vec<(String, FpExpr)>,
    pub check: String,
    pub expected: Vec<String>,
    pub cases: Vec<Vec<u64>>,
}

fn is_ident(s: &str) -> bool {
    let mut cs = s.chars();
    matches!(cs.next(), Some(c) if c.is_ascii_alphabetic())
        && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

impl FpContract {
    pub fn parse(source: &str) -> Result<Self, String> {
        if source.len() > 16384 {
            return Err("oversize binary64 contract".into());
        }
        let mut lines: Vec<String> = source
            .lines()
            .map(|l| l.split('#').next().unwrap_or("").trim().to_string())
            .filter(|l| !l.is_empty())
            .collect();
        let mut idx = 0usize;
        let next_line = |idx: &mut usize| -> Result<&str, String> {
            let s = lines
                .get(*idx)
                .map(String::as_str)
                .ok_or_else(|| "unexpected end of binary64 contract".to_string())?;
            *idx += 1;
            Ok(s)
        };

        let name = next_line(&mut idx)?
            .strip_prefix("law ")
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected law <Name>".to_string())?
            .to_string();
        let machine = next_line(&mut idx)?
            .strip_prefix("machine arm64-macos ")
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected machine arm64-macos <sym>".to_string())?
            .to_string();
        let abi = next_line(&mut idx)?
            .strip_prefix("abi f64 ")
            .map(str::trim)
            .filter(|s| matches!(*s, "registers" | "predicate" | "buffers"))
            .ok_or_else(|| "expected abi f64 (registers|predicate|buffers)".to_string())?
            .to_string();

        let mut inputs = Vec::new();
        while idx < lines.len() && lines[idx].starts_with("input ") {
            let l = lines[idx].clone();
            idx += 1;
            let k = l
                .strip_prefix("input ")
                .and_then(|r| r.strip_suffix(": f64"))
                .map(str::trim)
                .filter(|s| is_ident(s))
                .ok_or_else(|| "invalid f64 input".to_string())?
                .to_string();
            if inputs.contains(&k) {
                return Err("duplicate input".into());
            }
            inputs.push(k);
        }

        let mut outputs: Vec<(String, FpExpr)> = Vec::new();
        let mut out_names = BTreeSet::new();
        while idx < lines.len() && lines[idx].starts_with("output ") {
            let l = lines[idx].clone();
            idx += 1;
            let rest = l.strip_prefix("output ").unwrap();
            let (lhs, rhs) = rest
                .split_once(" = ")
                .ok_or_else(|| "bad output".to_string())?;
            let (k_raw, ty_raw) = lhs
                .split_once(':')
                .ok_or_else(|| "bad output".to_string())?;
            let k = k_raw.trim().to_string();
            let ty = ty_raw.trim();
            if !is_ident(&k) || inputs.contains(&k) || out_names.contains(&k) || rhs.len() >= 1024 {
                return Err("bad output".into());
            }
            let want_ty = if abi == "predicate" { "bool" } else { "f64" };
            if ty != want_ty {
                return Err("wrong result type".into());
            }
            out_names.insert(k.clone());
            outputs.push((k, parse_fp_expr(rhs.trim())?));
        }

        if inputs.is_empty()
            || inputs.len() > 8
            || outputs.is_empty()
            || outputs.len() > 8
            || (abi != "buffers" && outputs.len() != 1)
        {
            return Err("wrong ABI arity".into());
        }

        let check = next_line(&mut idx)?
            .strip_prefix("check ")
            .and_then(|r| r.strip_suffix(" = machine_matches_outputs"))
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected check <name> = machine_matches_outputs".to_string())?
            .to_string();
        let rej_line = next_line(&mut idx)?;
        if rej_line != format!("reject {check}: instruction") {
            return Err(format!("expected reject {check}: instruction"));
        }
        if next_line(&mut idx)? != "cover ieee" {
            return Err("expected cover ieee".into());
        }
        if idx != lines.len() {
            return Err("unexpected binary64 statement".into());
        }

        let mut env = BTreeMap::new();
        for (i, k) in inputs.iter().enumerate() {
            env.insert(k.clone(), format!("a{i}"));
        }
        let mut expected = Vec::with_capacity(outputs.len());
        for (k, node) in &outputs {
            let (ty, v) = eval_fp_smt(node, &env)?;
            let want = if abi == "predicate" { "bool" } else { "f64" };
            if ty != want {
                return Err("wrong output expression".into());
            }
            if v.len() >= 32768 {
                return Err("formula too large".into());
            }
            if ty == "f64" {
                env.insert(k.clone(), v.clone());
            }
            expected.push(v);
        }

        // Clear unused warning on `lines`
        lines.clear();

        Ok(FpContract {
            name,
            machine,
            abi,
            inputs,
            outputs,
            check,
            expected,
            cases: Vec::new(),
        })
    }

    pub(crate) fn eval_concrete_first(&self, values: &[f64]) -> Result<FpEval, String> {
        if values.len() != self.inputs.len() {
            return Err("call signature".into());
        }
        let mut env = BTreeMap::new();
        for (k, &v) in self.inputs.iter().zip(values.iter()) {
            env.insert(k.clone(), v);
        }
        let (_, node) = self
            .outputs
            .first()
            .ok_or_else(|| "missing output".to_string())?;
        eval_fp_concrete(node, &env)
    }

    pub fn replay(&mut self, doc: &Json) -> Result<usize, String> {
        let rows = doc
            .as_arr()
            .ok_or_else(|| "invalid floating replay".to_string())?;
        if rows.is_empty() || rows.len() > 10_000 {
            return Err("invalid floating replay".into());
        }

        let decode_hex = |arr: &Json, n: usize| -> Result<Vec<u64>, String> {
            let items = arr
                .as_arr()
                .ok_or_else(|| "expected binary64 hex words".to_string())?;
            if items.len() != n {
                return Err("expected binary64 hex words".into());
            }
            let mut out = Vec::with_capacity(n);
            for x in items {
                let s = x
                    .as_str()
                    .ok_or_else(|| "expected binary64 hex words".to_string())?;
                if s.len() != 16 || !s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
                    return Err("expected binary64 hex words".into());
                }
                out.push(
                    u64::from_str_radix(s, 16)
                        .map_err(|_| "expected binary64 hex words".to_string())?,
                );
            }
            Ok(out)
        };

        let mut cases = Vec::with_capacity(rows.len());
        let mut unique_cases = BTreeSet::new();
        let mut col_sets: Vec<BTreeSet<u64>> = vec![BTreeSet::new(); self.inputs.len()];

        for (i, row) in rows.iter().enumerate() {
            let obj = row
                .as_obj()
                .ok_or_else(|| "invalid floating row".to_string())?;
            if obj.len() != 2 || !obj.contains_key("inputs") || !obj.contains_key("outputs") {
                return Err("invalid floating row".into());
            }
            let args = decode_hex(&obj["inputs"], self.inputs.len())?;
            let got = decode_hex(&obj["outputs"], self.outputs.len())?;
            let mut env = BTreeMap::new();
            for (c, (k, &bits)) in self.inputs.iter().zip(args.iter()).enumerate() {
                env.insert(k.clone(), f64::from_bits(bits));
                col_sets[c].insert(bits);
            }
            for ((k, node), &b) in self.outputs.iter().zip(got.iter()) {
                let valid = match eval_fp_concrete(node, &env)? {
                    FpEval::Bool(bv_val) => (bv_val as u64) == b,
                    FpEval::F64(fv) => {
                        env.insert(k.clone(), fv);
                        fv.to_bits() == b || (fv.is_nan() && f64::from_bits(b).is_nan())
                    }
                };
                if !valid {
                    return Err(format!("wrong floating result at row {}", i + 1));
                }
            }
            unique_cases.insert(args.clone());
            cases.push(args);
        }

        if unique_cases.len() < SPECIAL.len()
            || col_sets
                .iter()
                .any(|col| SPECIAL.iter().any(|s| !col.contains(s)))
        {
            return Err("missing IEEE cases".into());
        }
        self.cases = cases;
        Ok(rows.len())
    }
}

pub(crate) fn logical_constant(w: u32) -> Result<u64, String> {
    let s = (w >> 10) & 63;
    let size = ((w >> 22) & 1) * 64 + (s ^ 63);
    if size == 0 {
        return Err("reserved bitmask".into());
    }
    let n = (32 - size.leading_zeros()) - 1;
    if n < 1 {
        return Err("reserved bitmask".into());
    }
    let width = 1u32 << n;
    let count = (s & (width - 1)) + 1;
    if count >= width {
        return Err("reserved all-ones bitmask".into());
    }
    let r = (w >> 16) & (width - 1);
    let mask = if width == 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    };
    let base = (1u64 << count) - 1;
    let rot = if r == 0 {
        base
    } else {
        ((base >> r) | (base << (width - r))) & mask
    };
    let mut out = 0u64;
    let mut shift = 0u32;
    while shift < 64 {
        out |= rot << shift;
        shift += width;
    }
    Ok(out)
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
enum IntSlot {
    Const(u64),
    Page(i64),
    Pred(String),
}

pub(crate) struct FpTranslation {
    pub defs: Vec<String>,
    pub actual: Vec<String>,
    pub flips: Vec<(usize, u32)>,
    pub read_bytes: usize,
    pub write_bytes: usize,
    pub constants: Vec<(usize, usize)>,
}

pub(crate) fn translate_fp(
    words: &[u32],
    law: &FpContract,
    image: &[u8],
    offset: usize,
    constants: &[ConstRange],
) -> Result<FpTranslation, String> {
    let buf = law.abi == "buffers";
    let args: Vec<String> = (0..law.inputs.len()).map(|i| format!("a{i}")).collect();
    let mut regs: crate::json::Regs<Vec<String>> = crate::json::Regs::new();
    if !buf {
        for (i, a) in args.iter().enumerate() {
            regs.insert(i as u32, vec![a.clone()]);
        }
    }
    let mut out_slots: BTreeMap<usize, String> = BTreeMap::new();
    let mut integers: crate::json::Regs<IntSlot> = crate::json::Regs::new();
    let mut flags: Option<(String, String, String, String)> = None;
    let mut compared: Option<(String, String)> = None;
    let mut reads: BTreeSet<usize> = BTreeSet::new();
    let mut const_reads: Vec<(usize, usize)> = Vec::new();
    let mut flips: Vec<(usize, u32)> = Vec::new();
    let mut defs: Vec<String> = Vec::new();

    if words.last() != Some(&RET) {
        return Err("missing final return".into());
    }

    let get_fp =
        |regs: &crate::json::Regs<Vec<String>>, r: u32, lane: usize| -> Result<String, String> {
            regs.get(&r)
                .and_then(|v| v.get(lane))
                .cloned()
                .ok_or_else(|| "undefined floating register or lane".to_string())
        };
    let put_fp = |regs: &mut crate::json::Regs<Vec<String>>,
                  r: u32,
                  vals: Vec<String>|
     -> Result<(), String> {
        if r >= 8 && r < 16 {
            return Err("clobbering preserved register".into());
        }
        regs.insert(r, vals);
        Ok(())
    };
    let scratch =
        |ints: &mut crate::json::Regs<IntSlot>, r: u32, v: IntSlot| -> Result<(), String> {
            let min_r = if buf { 2 } else { 0 };
            if r < min_r || r > 17 {
                return Err("reserved register or pointer overwrite".into());
            }
            ints.insert(r, v);
            Ok(())
        };
    let read_x = |ints: &crate::json::Regs<IntSlot>, r: u32| -> Result<u64, String> {
        if r == 31 {
            return Ok(0);
        }
        match ints.get(&r) {
            Some(IntSlot::Const(v)) => Ok(*v),
            _ => Err("undefined integer constant".into()),
        }
    };
    let read_w = |ints: &crate::json::Regs<IntSlot>, r: u32| -> Result<String, String> {
        if r == 31 {
            return Ok(bv(0, 32));
        }
        match ints.get(&r) {
            Some(IntSlot::Pred(s)) => Ok(s.clone()),
            _ => Err("undefined predicate register".into()),
        }
    };

    for (i, &w) in words[..words.len() - 1].iter().enumerate() {
        let rd = w & 31;
        let rn = (w >> 5) & 31;
        let rm = (w >> 16) & 31;
        let op = w & 0xFFE0_FC00;
        let single = w & 0xFFFF_FC00;

        let fp_op = match op {
            0x1E60_0800 => Some("mul"),
            0x1E60_1800 => Some("div"),
            0x1E60_2800 => Some("add"),
            0x1E60_3800 => Some("sub"),
            0x1E60_6800 => Some("max"),
            0x1E60_7800 => Some("min"),
            _ => None,
        };
        let round_op = match single {
            0x1E64_C000 => Some("RTP"),
            0x1E65_4000 => Some("RTN"),
            0x1E66_4000 => Some("RNA"),
            0x1E64_4000 => Some("RNE"),
            _ => None,
        };

        let mut do_load = |base: u32, slot: isize, n: usize| -> Result<Vec<String>, String> {
            if base == 0 && buf {
                if slot < 0 || (slot as usize) + n > args.len() {
                    return Err("input read outside bounds".into());
                }
                let s = slot as usize;
                for k in s..s + n {
                    reads.insert(k);
                }
                return Ok(args[s..s + n].to_vec());
            }
            let page = match integers.get(&base) {
                Some(IntSlot::Page(p)) => *p,
                _ => return Err("read outside input or constant region".into()),
            };
            let addr = page + (slot as i64) * 8;
            if addr < 0 {
                return Err("outside read-only constants".into());
            }
            let a = addr as usize;
            if !constants.iter().any(|c| c.lo <= a && a + n * 8 <= c.hi) {
                return Err("outside read-only constants".into());
            }
            const_reads.push((a, 8 * n));
            let mut vals = Vec::with_capacity(n);
            for k in 0..n {
                let off = a + k * 8;
                let bytes = image
                    .get(off..off + 8)
                    .ok_or_else(|| "outside read-only constants".to_string())?;
                let v = u64::from_le_bytes([
                    bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
                ]);
                vals.push(fp_literal(v));
            }
            Ok(vals)
        };

        let mut do_store = |base: u32, slot: isize, vals: Vec<String>| -> Result<(), String> {
            if !buf || base != 1 || slot < 0 || (slot as usize) + vals.len() > law.outputs.len() {
                return Err("store outside output bounds".into());
            }
            for (k, v) in vals.into_iter().enumerate() {
                let idx = (slot as usize) + k;
                if out_slots.contains_key(&idx) {
                    return Err("overlapping output stores".into());
                }
                out_slots.insert(idx, v);
            }
            Ok(())
        };

        if let Some(kind) = fp_op {
            let a = get_fp(&regs, rn, 0)?;
            let b = get_fp(&regs, rm, 0)?;
            let term = if kind == "min" || kind == "max" {
                if !a.starts_with("(fp.") || !b.starts_with("((_ to_fp") {
                    return Err("unsupported numeric clamp".into());
                }
                let hex = b
                    .split("#x")
                    .nth(1)
                    .and_then(|s| s.strip_suffix(')'))
                    .ok_or_else(|| "unsupported numeric clamp".to_string())?;
                let v = f64::from_bits(
                    u64::from_str_radix(hex, 16)
                        .map_err(|_| "unsupported numeric clamp".to_string())?,
                );
                if !v.is_finite() || v == 0.0 {
                    return Err("ambiguous clamp".into());
                }
                format!("(fp.{kind} {a} {b})")
            } else {
                fp_arith_smt(kind, a, b)?
            };
            if term.len() >= 32768 {
                return Err("oversize term".into());
            }
            put_fp(&mut regs, rd, vec![term])?;
            flips.push((i, 1 << 12));
        } else if let Some(mode) = round_op {
            let term = format!("(fp.roundToIntegral {mode} {})", get_fp(&regs, rn, 0)?);
            if term.len() >= 32768 {
                return Err("oversize term".into());
            }
            put_fp(&mut regs, rd, vec![term])?;
        } else if (w & 0xFFE0_1FE0) == 0x1E60_1000 {
            // FMOV Dd, #imm
            let imm = ((w >> 13) & 255) as u64;
            let exponent = (if (imm & 64) != 0 { 0x3FC } else { 0x400 }) + ((imm >> 4) & 3);
            let bits = ((imm >> 7) << 63) | (exponent << 52) | ((imm & 15) << 48);
            put_fp(&mut regs, rd, vec![fp_literal(bits)])?;
        } else if single == 0x9E67_0000 {
            put_fp(&mut regs, rd, vec![fp_literal(read_x(&integers, rn)?)])?;
        } else if matches!(w & 0xFF80_0000, 0xD280_0000 | 0xF280_0000 | 0x9280_0000) {
            let shift = (((w >> 21) & 3) * 16) as u32;
            let mut v = (((w >> 5) & 65535) as u64) << shift;
            if (w >> 29) == 7 {
                v |= read_x(&integers, rd)? & !(65535u64 << shift);
            }
            if (w >> 29) == 4 {
                v ^= u64::MAX;
            }
            scratch(&mut integers, rd, IntSlot::Const(v))?;
        } else if (w & 0xFF80_03E0) == 0xB200_03E0 {
            scratch(&mut integers, rd, IntSlot::Const(logical_constant(w)?))?;
        } else if (w & 0x9F00_0000) == 0x9000_0000 {
            // ADRP
            let mut pages = ((((w >> 5) & 0x7FFFF) << 2) | ((w >> 29) & 3)) as i64;
            if pages >= (1 << 20) {
                pages -= 1 << 21;
            }
            let base_page = (((offset + i * 4) as i64) & !4095) + pages * 4096;
            scratch(&mut integers, rd, IntSlot::Page(base_page))?;
        } else if matches!(w & 0xFFC0_0000, 0x6D40_0000 | 0x6D00_0000) {
            // LDP / STP non-writeback pair
            let mut slot = ((w >> 15) & 127) as isize;
            if slot >= 64 {
                slot -= 128;
            }
            let other = (w >> 10) & 31;
            if (w & (1 << 22)) != 0 {
                if rd == other {
                    return Err("overlapping pair registers".into());
                }
                let pair = do_load(rn, slot, 2)?;
                put_fp(&mut regs, rd, vec![pair[0].clone()])?;
                put_fp(&mut regs, other, vec![pair[1].clone()])?;
            } else {
                let a = get_fp(&regs, rd, 0)?;
                let b = get_fp(&regs, other, 0)?;
                do_store(rn, slot, vec![a, b])?;
            }
        } else if matches!(
            w & 0xFFC0_0000,
            0xFD40_0000 | 0xFD00_0000 | 0x3DC0_0000 | 0x3D80_0000
        ) {
            let lanes = if (w >> 30) == 0 { 2usize } else { 1usize };
            let slot = (((w >> 10) & 4095) as usize * lanes) as isize;
            if (w & (1 << 22)) != 0 {
                let vals = do_load(rn, slot, lanes)?;
                put_fp(&mut regs, rd, vals)?;
            } else {
                let mut vals = Vec::with_capacity(lanes);
                for k in 0..lanes {
                    vals.push(get_fp(&regs, rd, k)?);
                }
                do_store(rn, slot, vals)?;
            }
        } else if (w & 0xFFE0_0C00) == 0x3C80_0000 {
            // STUR Q
            let mut disp = ((w >> 12) & 511) as isize;
            if disp >= 256 {
                disp -= 512;
            }
            if disp % 8 != 0 {
                return Err("unaligned output".into());
            }
            let a = get_fp(&regs, rd, 0)?;
            let b = get_fp(&regs, rd, 1)?;
            do_store(rn, disp / 8, vec![a, b])?;
        } else if op == 0x4FC0_9000 {
            // FMUL Vd.2D, Vn.2D, Vm.D[0]
            let v0 = fp_arith_smt("mul", get_fp(&regs, rn, 0)?, get_fp(&regs, rm, 0)?)?;
            let v1 = fp_arith_smt("mul", get_fp(&regs, rn, 1)?, get_fp(&regs, rm, 0)?)?;
            put_fp(&mut regs, rd, vec![v0, v1])?;
        } else if (w & 0xFFE0_FC1F) == 0x1E60_2000 || (w & 0xFFFF_FC1F) == 0x1E60_2008 {
            let a = get_fp(&regs, rn, 0)?;
            let b = if rd == 8 {
                ZERO.to_string()
            } else {
                get_fp(&regs, rm, 0)?
            };
            flags = Some(compare_flags(&a, &b));
            compared = Some((a, b));
        } else if (w & 0x7FE0_0800) == 0x1A80_0000 && (w >> 31) == 0 {
            let cc = (w >> 12) & 15;
            let mut test = condition(cc, flags.as_ref())?;
            if cc == 12 || cc == 13 {
                check_greater_lemma()?;
                let (ca, cb) = compared
                    .as_ref()
                    .ok_or_else(|| "missing comparison".to_string())?;
                let gt = crate::json::s2("fp.gt", &ca, &cb);
                test = if cc == 12 { gt } else { neg(&gt) };
            }
            let mut alt = read_w(&integers, rm)?;
            if (w & 1024) != 0 {
                alt = format!("(bvadd {alt} {})", bv(1, 32));
            }
            let chosen = choose(&test, &read_w(&integers, rn)?, &alt);
            if chosen.len() >= 32768 {
                return Err("oversize term".into());
            }
            let dname = format!("t{}", defs.len());
            defs.push(format!("(define-fun {dname} () (_ BitVec 32) {chosen})"));
            scratch(&mut integers, rd, IntSlot::Pred(dname))?;
            flips.push((i, 1 << 12));
        } else {
            return Err(format!(
                "unsupported floating instruction {w:08x} at +{}",
                4 * i
            ));
        }
    }

    let actual = if buf {
        if reads.len() != args.len() || out_slots.len() != law.outputs.len() {
            return Err("incomplete buffer footprint".into());
        }
        (0..law.outputs.len())
            .map(|i| out_slots[&i].clone())
            .collect()
    } else if law.abi == "predicate" {
        vec![read_w(&integers, 0)?]
    } else {
        vec![get_fp(&regs, 0, 0)?]
    };

    Ok(FpTranslation {
        defs,
        actual,
        flips,
        read_bytes: 8 * reads.len(),
        write_bytes: 8 * out_slots.len(),
        constants: const_reads,
    })
}

pub(crate) fn query_fp(
    law: &FpContract,
    tr: &FpTranslation,
    cases: Option<&[Vec<u64>]>,
) -> Result<(Vec<String>, String), String> {
    let expected: Vec<String> = if law.abi == "predicate" {
        vec![choose(&law.expected[0], &bv(1, 32), &bv(0, 32))]
    } else {
        law.expected.clone()
    };
    let terms: Vec<String> = tr
        .actual
        .iter()
        .zip(expected.iter())
        .map(|(a, e)| crate::json::s2("distinct", &a, &e))
        .collect();
    let inputs: Vec<String> = (0..law.inputs.len()).map(|i| format!("a{i}")).collect();
    let body = format!("(or {})", terms.join(" "));

    let mut q =
        String::from("(set-logic QF_FPBV)\n(set-option :timeout 12000)\n(get-info :version)\n");
    let want_count = match cases {
        None => {
            for x in &inputs {
                q.push_str(&format!("(declare-const {x} {FP})\n"));
            }
            for d in &tr.defs {
                q.push_str(d);
                q.push('\n');
            }
            q.push_str(&format!("(assert {body})\n(check-sat)\n"));
            1usize
        }
        Some(rows) => {
            for row in rows {
                q.push_str("(push)\n");
                for (x, &v) in inputs.iter().zip(row.iter()) {
                    q.push_str(&format!("(define-fun {x} () {FP} {})\n", fp_literal(v)));
                }
                for d in &tr.defs {
                    q.push_str(d);
                    q.push('\n');
                }
                q.push_str(&format!("(assert {body})\n(check-sat)\n(pop)\n"));
            }
            rows.len()
        }
    };
    if q.len() >= 2_000_000 {
        return Err("query too large".into());
    }
    let lines = run_z3(&q)?;
    let ver = parse_z3_info_version(
        lines
            .first()
            .ok_or_else(|| "inconclusive binary64 proof".to_string())?,
    );
    let results: Vec<String> = lines[1..].iter().map(|s| s.trim().to_string()).collect();
    if results.len() != want_count || results.iter().any(|r| r != "sat" && r != "unsat") {
        return Err(format!("inconclusive binary64 proof {:?}", results));
    }
    Ok((results, ver))
}

pub fn verify(spec_path: &Path, trace_path: &Path, binary_path: &Path) -> Result<Json, String> {
    let raw_spec =
        fs::read(spec_path).map_err(|e| format!("cannot read {}: {e}", spec_path.display()))?;
    let source =
        std::str::from_utf8(&raw_spec).map_err(|_| "invalid UTF-8 in law file".to_string())?;
    let mut law = FpContract::parse(source)?;

    let raw_trace = fs::read(trace_path)
        .map_err(|e| format!("cannot read trace {}: {e}", trace_path.display()))?;
    let trace_str =
        std::str::from_utf8(&raw_trace).map_err(|_| "invalid UTF-8 in trace".to_string())?;
    let trace_doc = json::parse_strict(trace_str)?;
    let rows = law.replay(&trace_doc)?;

    let image = fs::read(binary_path)
        .map_err(|e| format!("cannot read binary {}: {e}", binary_path.display()))?;
    let (offset, body, constants) = extract_function(&image, &law.machine, true, 256)?;
    let words = instructions(&body)?;
    let original = translate_fp(&words, &law, &image, offset, &constants)?;
    let (verdicts, solver_ver) = query_fp(&law, &original, None)?;
    if verdicts != vec!["unsat"] {
        return Err(format!("{} differs from binary64 contract", law.machine));
    }

    let mut memory_control: Json = Json::Null;
    if law.abi == "buffers" {
        let mut found_ctrl = None;
        for (i, &w) in words.iter().enumerate() {
            if matches!(w & 0xFFC0_0000, 0x6D00_0000 | 0xFD00_0000 | 0x3D80_0000)
                || (w & 0xFFE0_0C00) == 0x3C80_0000
            {
                let mut bad = words.clone();
                bad[i] ^= 32;
                match translate_fp(&bad, &law, &image, offset, &constants) {
                    Err(err) if err == "store outside output bounds" => {
                        let mut m = BTreeMap::new();
                        m.insert("after".into(), Json::Str(format!("{:08x}", bad[i])));
                        m.insert("before".into(), Json::Str(format!("{w:08x}")));
                        m.insert("offset".into(), Json::Num((4 * i) as f64));
                        m.insert("reason".into(), Json::Str(err));
                        found_ctrl = Some(Json::Obj(m));
                    }
                    Err(err) => return Err(format!("unexpected store failure: {err}")),
                    Ok(_) => {}
                }
                break;
            }
        }
        memory_control = found_ctrl.ok_or_else(|| "unchecked buffer permissions".to_string())?;
    }

    let exe_bytes = std::env::current_exe()
        .and_then(fs::read)
        .unwrap_or_default();
    let exe_hash = sha256_hex(&exe_bytes);

    let mut machine_obj = None;
    let sample_limit = law.cases.len().min(32);
    for &(index, flip) in original.flips.iter().rev() {
        let mut bad = words.clone();
        bad[index] ^= flip;
        let altered = translate_fp(&bad, &law, &image, offset, &constants)?;
        let (vs, _) = query_fp(&law, &altered, Some(&law.cases[..sample_limit]))?;
        if let Some(pos) = vs.iter().position(|v| v == "sat") {
            let ex = &law.cases[pos];
            let mut ex_map = BTreeMap::new();
            for (k, &v) in law.inputs.iter().zip(ex.iter()) {
                ex_map.insert(k.clone(), Json::Str(format!("{v:016x}")));
            }
            let mut mut_map = BTreeMap::new();
            mut_map.insert("after".into(), Json::Str(format!("{:08x}", bad[index])));
            mut_map.insert("before".into(), Json::Str(format!("{:08x}", words[index])));
            mut_map.insert("counterexample".into(), Json::Obj(ex_map));
            mut_map.insert("offset".into(), Json::Num((index * 4) as f64));

            let consts_json: Vec<Json> = original
                .constants
                .iter()
                .map(|(a, sz)| Json::Arr(vec![Json::Num(*a as f64), Json::Num(*sz as f64)]))
                .collect();

            let mut m = BTreeMap::new();
            m.insert("abi".into(), Json::Str(law.abi.clone()));
            m.insert("checker".into(), Json::Str(exe_hash.clone()));
            m.insert("code".into(), Json::Str(sha256_hex(&body)));
            m.insert("constants".into(), Json::Arr(consts_json));
            m.insert("floating".into(), Json::Str(exe_hash.clone()));
            m.insert(
                "fp_mode".into(),
                Json::Str(
                    "binary64, nearest-even, gradual underflow, no traps, NaN payloads ignored"
                        .into(),
                ),
            );
            m.insert("image".into(), Json::Str(sha256_hex(&image)));
            m.insert("instructions".into(), Json::Num(words.len() as f64));
            m.insert("memory_control".into(), memory_control.clone());
            m.insert("mutation".into(), Json::Obj(mut_map));
            m.insert("offset".into(), Json::Num(offset as f64));
            m.insert(
                "padding".into(),
                Json::Num((body.len() - 4 * words.len()) as f64),
            );
            m.insert("paths".into(), Json::Num(1.0));
            m.insert("read_bytes".into(), Json::Num(original.read_bytes as f64));
            m.insert("symbol".into(), Json::Str(law.machine.clone()));
            m.insert("target".into(), Json::Str("arm64-macos".into()));
            m.insert("write_bytes".into(), Json::Num(original.write_bytes as f64));
            machine_obj = Some(Json::Obj(m));
            break;
        }
    }
    let machine =
        machine_obj.ok_or_else(|| "no broken floating instruction demonstrated".to_string())?;

    let obligations = vec![
        Json::Str(format!("prove {}", law.check)),
        Json::Str(format!("reject {}", law.check)),
        Json::Str("cover ieee".into()),
    ];
    let mut out = BTreeMap::new();
    out.insert("checker".into(), Json::Str(exe_hash));
    out.insert("engine".into(), Json::Str("rust-native".into()));
    out.insert("implementation".into(), Json::Str("replayed".into()));
    out.insert("law".into(), Json::Str(law.name));
    out.insert("machine".into(), machine);
    out.insert("obligations".into(), Json::Arr(obligations));
    out.insert("rows".into(), Json::Num(rows as f64));
    out.insert("solver".into(), Json::Str(solver_ver));
    out.insert("source".into(), Json::Str(sha256_hex(&raw_spec)));
    out.insert("trace".into(), Json::Str(sha256_hex(&raw_trace)));
    out.insert("version".into(), Json::Num(1.0));
    Ok(Json::Obj(out))
}
