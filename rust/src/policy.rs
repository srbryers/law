//! Native Rust symbolic verification of mixed integer/binary64 decisions
//! (`abi decision i64|f64`) from linked Apple Silicon arm64 executables.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use crate::arm64::{
    bv, choose, condition, extend, extract, extract_function, instructions, neg, RET,
};
use crate::contract::{parse_z3_info_version, run_z3};
use crate::fp::logical_constant;
use crate::json::{self, Json};
use crate::sha256::sha256_hex;

const FP: &str = "(_ FloatingPoint 11 53)";
const SPECIAL_I64: [u64; 5] = [0, 1, 1u64 << 63, (1u64 << 63) - 1, u64::MAX];
const SPECIAL_F64: [u64; 8] = [
    0x0000_0000_0000_0000,
    0x0000_0000_0000_0001,
    0x8000_0000_0000_0000,
    0x7FEF_FFFF_FFFF_FFFF,
    0x7FF0_0000_0000_0000,
    0xFFF0_0000_0000_0000,
    0x7FF8_0000_0000_0000,
    0x7FF0_0000_0000_0001,
];

fn fp_lit(bits: u64) -> String {
    format!("((_ to_fp 11 53) #x{bits:016x})")
}

fn sign_ext_bits(v: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((v as i64) << shift) >> shift
}

fn bv_flags(a: &str, b: &str, width: usize, sub: bool) -> (String, String, String, String) {
    let op = if sub { "bvsub" } else { "bvadd" };
    let v = format!("({op} {a} {b})");
    let n = format!("(bvslt {v} {})", bv(0, width));
    let z = format!("(= {v} {})", bv(0, width));
    let c = if sub {
        crate::json::s2("bvuge", a, b)
    } else {
        crate::json::s2("bvult", &v, a)
    };
    let wide = format!("({op} {} {})", extend(a, 1, true), extend(b, 1, true));
    let ov = format!("(distinct {wide} {})", extend(&v, 1, true));
    (n, z, c, ov)
}

fn fp_compare_flags(a: &str, b: &str) -> (String, String, String, String) {
    let lt = crate::json::s2("fp.lt", a, b);
    (
        lt.clone(),
        crate::json::s2("fp.eq", a, b),
        neg(&lt),
        format!("(or (fp.isNaN {a}) (fp.isNaN {b}))"),
    )
}

fn fp_numeric_smt(op: &str, mut a: String, mut b: String) -> String {
    if (op == "add" || op == "mul") && a > b {
        std::mem::swap(&mut a, &mut b);
    }
    format!("(fp.{op} RNE {a} {b})")
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(static sort tag for decision expressions)
enum DSort {
    I64,
    F64,
    Bool,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
enum DExpr {
    Var(String),
    Int(u64),
    Float(f64),
    Neg(Box<DExpr>),
    If(Box<DExpr>, Box<DExpr>, Box<DExpr>),
    And(Vec<DExpr>),
    Or(Vec<DExpr>),
    Abs(Box<DExpr>),
    Rem(Box<DExpr>, Box<DExpr>),
    Bin(char, Box<DExpr>, Box<DExpr>),
    Cmp(&'static str, Box<DExpr>, Box<DExpr>),
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq)]
enum DTok {
    Ident(String),
    Int(u64),
    Float(f64),
    LParen,
    RParen,
    Comma,
    Plus,
    Minus,
    Star,
    Slash,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Eof,
}

fn lex_dec(s: &str) -> Result<Vec<DTok>, String> {
    let b = s.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'(' => {
                out.push(DTok::LParen);
                i += 1;
            }
            b')' => {
                out.push(DTok::RParen);
                i += 1;
            }
            b',' => {
                out.push(DTok::Comma);
                i += 1;
            }
            b'+' => {
                out.push(DTok::Plus);
                i += 1;
            }
            b'-' => {
                out.push(DTok::Minus);
                i += 1;
            }
            b'*' => {
                out.push(DTok::Star);
                i += 1;
            }
            b'/' => {
                out.push(DTok::Slash);
                i += 1;
            }
            b'=' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(DTok::Eq);
                i += 2;
            }
            b'!' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(DTok::Ne);
                i += 2;
            }
            b'<' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(DTok::Le);
                i += 2;
            }
            b'<' => {
                out.push(DTok::Lt);
                i += 1;
            }
            b'>' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(DTok::Ge);
                i += 2;
            }
            b'>' => {
                out.push(DTok::Gt);
                i += 1;
            }
            b'0'..=b'9' => {
                let start = i;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                let mut is_float = false;
                if i < b.len() && b[i] == b'.' {
                    is_float = true;
                    i += 1;
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                }
                if i < b.len() && matches!(b[i], b'e' | b'E') {
                    is_float = true;
                    i += 1;
                    if i < b.len() && matches!(b[i], b'+' | b'-') {
                        i += 1;
                    }
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                }
                let raw = &s[start..i];
                if is_float {
                    let v: f64 = raw
                        .parse()
                        .map_err(|_| "unsupported decision expression".to_string())?;
                    if !v.is_finite() {
                        return Err("unsupported decision expression".into());
                    }
                    out.push(DTok::Float(v));
                } else {
                    let v: u64 = raw
                        .parse()
                        .map_err(|_| "unsupported decision expression".to_string())?;
                    if v >= (1u64 << 63) {
                        return Err("unsupported decision expression".into());
                    }
                    out.push(DTok::Int(v));
                }
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                out.push(DTok::Ident(s[start..i].to_string()));
            }
            _ => return Err("unsupported decision expression".into()),
        }
    }
    out.push(DTok::Eof);
    Ok(out)
}

struct DParser {
    toks: Vec<DTok>,
    pos: usize,
}

impl DParser {
    fn peek(&self) -> &DTok {
        self.toks.get(self.pos).unwrap_or(&DTok::Eof)
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(self.peek(), DTok::Ident(s) if s == kw)
    }

    fn bump(&mut self) -> DTok {
        let t = self.peek().clone();
        if self.pos < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn parse_if(&mut self) -> Result<DExpr, String> {
        let body = self.parse_or()?;
        if self.is_kw("if") {
            self.bump();
            let cond = self.parse_or()?;
            if !self.is_kw("else") {
                return Err("unsupported decision expression".into());
            }
            self.bump();
            let orelse = self.parse_if()?;
            Ok(DExpr::If(Box::new(cond), Box::new(body), Box::new(orelse)))
        } else {
            Ok(body)
        }
    }

    fn parse_or(&mut self) -> Result<DExpr, String> {
        let mut xs = vec![self.parse_and()?];
        while self.is_kw("or") {
            self.bump();
            xs.push(self.parse_and()?);
        }
        if xs.len() == 1 {
            Ok(xs.pop().unwrap())
        } else {
            Ok(DExpr::Or(xs))
        }
    }

    fn parse_and(&mut self) -> Result<DExpr, String> {
        let mut xs = vec![self.parse_cmp()?];
        while self.is_kw("and") {
            self.bump();
            xs.push(self.parse_cmp()?);
        }
        if xs.len() == 1 {
            Ok(xs.pop().unwrap())
        } else {
            Ok(DExpr::And(xs))
        }
    }

    fn parse_cmp(&mut self) -> Result<DExpr, String> {
        let left = self.parse_add()?;
        let op = match self.peek() {
            DTok::Eq => Some("=="),
            DTok::Ne => Some("!="),
            DTok::Lt => Some("<"),
            DTok::Le => Some("<="),
            DTok::Gt => Some(">"),
            DTok::Ge => Some(">="),
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let right = self.parse_add()?;
            if matches!(
                self.peek(),
                DTok::Eq | DTok::Ne | DTok::Lt | DTok::Le | DTok::Gt | DTok::Ge
            ) {
                return Err("unsupported decision expression".into());
            }
            Ok(DExpr::Cmp(op, Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn parse_add(&mut self) -> Result<DExpr, String> {
        let mut left = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                DTok::Plus => '+',
                DTok::Minus => '-',
                _ => break,
            };
            self.bump();
            let right = self.parse_mul()?;
            left = DExpr::Bin(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<DExpr, String> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.peek() {
                DTok::Star => '*',
                DTok::Slash => '/',
                _ => break,
            };
            self.bump();
            let right = self.parse_unary()?;
            left = DExpr::Bin(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<DExpr, String> {
        if matches!(self.peek(), DTok::Minus) {
            self.bump();
            return Ok(DExpr::Neg(Box::new(self.parse_unary()?)));
        }
        self.parse_atom()
    }

    fn parse_atom(&mut self) -> Result<DExpr, String> {
        match self.bump() {
            DTok::LParen => {
                let e = self.parse_if()?;
                if !matches!(self.bump(), DTok::RParen) {
                    return Err("unsupported decision expression".into());
                }
                Ok(e)
            }
            DTok::Int(v) => Ok(DExpr::Int(v)),
            DTok::Float(v) => Ok(DExpr::Float(v)),
            DTok::Ident(name) => {
                if matches!(self.peek(), DTok::LParen) {
                    self.bump();
                    let mut args = Vec::new();
                    if !matches!(self.peek(), DTok::RParen) {
                        loop {
                            args.push(self.parse_if()?);
                            match self.peek() {
                                DTok::Comma => {
                                    self.bump();
                                }
                                DTok::RParen => break,
                                _ => return Err("unsupported decision expression".into()),
                            }
                        }
                    }
                    self.bump();
                    match (name.as_str(), args.len()) {
                        ("abs", 1) => Ok(DExpr::Abs(Box::new(args.pop().unwrap()))),
                        ("rem", 2) => {
                            let b = args.pop().unwrap();
                            let a = args.pop().unwrap();
                            Ok(DExpr::Rem(Box::new(a), Box::new(b)))
                        }
                        _ => Err("unsupported decision expression".into()),
                    }
                } else {
                    Ok(DExpr::Var(name))
                }
            }
            _ => Err("unsupported decision expression".into()),
        }
    }
}

fn parse_dec_expr(raw: &str) -> Result<DExpr, String> {
    let toks = lex_dec(raw)?;
    let mut p = DParser { toks, pos: 0 };
    let e = p.parse_if()?;
    if !matches!(p.peek(), DTok::Eof) {
        return Err("unsupported decision expression".into());
    }
    Ok(e)
}

fn dexpr_to_smt(
    e: &DExpr,
    sorts: &crate::json::SmallMap<String, DSort>,
    env: &crate::json::SmallMap<String, String>,
) -> Result<(DSort, String), String> {
    match e {
        DExpr::Var(k) => {
            let s = *sorts.get(k).ok_or_else(|| format!("unknown var {k}"))?;
            Ok((s, env[k].clone()))
        }
        DExpr::Int(v) => Ok((DSort::I64, bv(*v, 64))),
        DExpr::Float(v) => Ok((DSort::F64, fp_lit(v.to_bits()))),
        DExpr::Neg(x) => {
            let (s, v) = dexpr_to_smt(x, sorts, env)?;
            match s {
                DSort::I64 => Ok((DSort::I64, crate::json::s1("bvneg", &v))),
                DSort::F64 => Ok((DSort::F64, crate::json::s1("fp.neg", &v))),
                DSort::Bool => Err("unsupported decision expression".into()),
            }
        }
        DExpr::If(c, t, f) => {
            let (cs, cv) = dexpr_to_smt(c, sorts, env)?;
            let (ts, tv) = dexpr_to_smt(t, sorts, env)?;
            let (fs, fv) = dexpr_to_smt(f, sorts, env)?;
            if cs != DSort::Bool || ts != fs {
                return Err("conditional type mismatch".into());
            }
            Ok((ts, choose(&cv, &tv, &fv)))
        }
        DExpr::And(xs) | DExpr::Or(xs) => {
            let op = if matches!(e, DExpr::And(_)) {
                "and"
            } else {
                "or"
            };
            let mut vs = Vec::with_capacity(xs.len());
            for x in xs {
                let (s, v) = dexpr_to_smt(x, sorts, env)?;
                if s != DSort::Bool {
                    return Err("expected conditions".into());
                }
                vs.push(v);
            }
            Ok((DSort::Bool, format!("({op} {})", vs.join(" "))))
        }
        DExpr::Abs(x) => {
            let (s, v) = dexpr_to_smt(x, sorts, env)?;
            if s != DSort::F64 {
                return Err("unsupported decision expression".into());
            }
            Ok((DSort::F64, crate::json::s1("fp.abs", &v)))
        }
        DExpr::Rem(a, b) => {
            let (sa, va) = dexpr_to_smt(a, sorts, env)?;
            let (sb, vb) = dexpr_to_smt(b, sorts, env)?;
            if sa != DSort::I64 || sb != DSort::I64 {
                return Err("unsupported decision expression".into());
            }
            let q = choose(
                &format!("(= {vb} {})", bv(0, 64)),
                &bv(0, 64),
                &crate::json::s2("bvudiv", &va, &vb),
            );
            Ok((DSort::I64, format!("(bvsub {va} (bvmul {q} {vb}))")))
        }
        DExpr::Bin(op, l, r) => {
            let (ls, lv) = dexpr_to_smt(l, sorts, env)?;
            let (rs, rv) = dexpr_to_smt(r, sorts, env)?;
            if ls != rs || ls == DSort::Bool {
                return Err("arithmetic type".into());
            }
            if ls == DSort::I64 {
                match op {
                    '+' => Ok((DSort::I64, crate::json::s2("bvadd", &lv, &rv))),
                    '-' => Ok((DSort::I64, crate::json::s2("bvsub", &lv, &rv))),
                    _ => Err("unsupported decision expression".into()),
                }
            } else {
                if *op == '-' {
                    if let DExpr::Float(c) = r.as_ref() {
                        return Ok((
                            DSort::F64,
                            fp_numeric_smt("add", lv, fp_lit((-c).to_bits())),
                        ));
                    }
                }
                let sym = match op {
                    '+' => "add",
                    '-' => "sub",
                    '*' => "mul",
                    '/' => "div",
                    _ => return Err("unsupported decision expression".into()),
                };
                Ok((DSort::F64, fp_numeric_smt(sym, lv, rv)))
            }
        }
        DExpr::Cmp(op, l, r) => {
            let (ls, lv) = dexpr_to_smt(l, sorts, env)?;
            let (rs, rv) = dexpr_to_smt(r, sorts, env)?;
            if ls != rs || ls == DSort::Bool {
                return Err("comparison type".into());
            }
            let term = if ls == DSort::I64 {
                let sym = match *op {
                    "==" => "=",
                    "!=" => "distinct",
                    "<" => "bvslt",
                    ">" => "bvsgt",
                    "<=" => "bvsle",
                    ">=" => "bvsge",
                    _ => unreachable!(),
                };
                format!("({sym} {lv} {rv})")
            } else {
                match *op {
                    "==" => crate::json::s2("fp.eq", &lv, &rv),
                    "!=" => format!("(not (fp.eq {lv} {rv}))"),
                    "<" => crate::json::s2("fp.lt", &lv, &rv),
                    ">" => crate::json::s2("fp.gt", &lv, &rv),
                    "<=" => crate::json::s2("fp.leq", &lv, &rv),
                    ">=" => crate::json::s2("fp.geq", &lv, &rv),
                    _ => unreachable!(),
                }
            };
            Ok((DSort::Bool, term))
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy)]
enum DVal {
    I64(u64),
    F64(f64),
    Bool(bool),
}

fn eval_dec_concrete(e: &DExpr, env: &crate::json::SmallMap<String, DVal>) -> Result<DVal, String> {
    match e {
        DExpr::Var(k) => env
            .get(k)
            .copied()
            .ok_or_else(|| format!("missing var {k}")),
        DExpr::Int(v) => Ok(DVal::I64(*v)),
        DExpr::Float(v) => Ok(DVal::F64(*v)),
        DExpr::Neg(x) => match eval_dec_concrete(x, env)? {
            DVal::I64(v) => Ok(DVal::I64(v.wrapping_neg())),
            DVal::F64(v) => Ok(DVal::F64(-v)),
            DVal::Bool(_) => Err("neg bool".into()),
        },
        DExpr::If(c, t, f) => match eval_dec_concrete(c, env)? {
            DVal::Bool(true) => eval_dec_concrete(t, env),
            DVal::Bool(false) => eval_dec_concrete(f, env),
            _ => Err("if cond".into()),
        },
        DExpr::And(xs) => {
            for x in xs {
                match eval_dec_concrete(x, env)? {
                    DVal::Bool(false) => return Ok(DVal::Bool(false)),
                    DVal::Bool(true) => {}
                    _ => return Err("and".into()),
                }
            }
            Ok(DVal::Bool(true))
        }
        DExpr::Or(xs) => {
            for x in xs {
                match eval_dec_concrete(x, env)? {
                    DVal::Bool(true) => return Ok(DVal::Bool(true)),
                    DVal::Bool(false) => {}
                    _ => return Err("or".into()),
                }
            }
            Ok(DVal::Bool(false))
        }
        DExpr::Abs(x) => match eval_dec_concrete(x, env)? {
            DVal::F64(v) => Ok(DVal::F64(v.abs())),
            _ => Err("abs".into()),
        },
        DExpr::Rem(a, b) => match (eval_dec_concrete(a, env)?, eval_dec_concrete(b, env)?) {
            (DVal::I64(x), DVal::I64(y)) => {
                let q = x.checked_div(y).unwrap_or(0);
                Ok(DVal::I64(x.wrapping_sub(q.wrapping_mul(y))))
            }
            _ => Err("rem".into()),
        },
        DExpr::Bin(op, l, r) => match (eval_dec_concrete(l, env)?, eval_dec_concrete(r, env)?) {
            (DVal::I64(a), DVal::I64(b)) => Ok(DVal::I64(match op {
                '+' => a.wrapping_add(b),
                '-' => a.wrapping_sub(b),
                _ => return Err("int op".into()),
            })),
            (DVal::F64(a), DVal::F64(b)) => Ok(DVal::F64(match op {
                '+' => a + b,
                '-' => a - b,
                '*' => a * b,
                '/' => {
                    if b != 0.0 {
                        a / b
                    } else if a.is_nan() || a == 0.0 {
                        f64::NAN
                    } else {
                        f64::INFINITY.copysign(1.0f64.copysign(a) * 1.0f64.copysign(b))
                    }
                }
                _ => return Err("fp op".into()),
            })),
            _ => Err("bin type".into()),
        },
        DExpr::Cmp(op, l, r) => match (eval_dec_concrete(l, env)?, eval_dec_concrete(r, env)?) {
            (DVal::I64(a), DVal::I64(b)) => {
                let (sa, sb) = (a as i64, b as i64);
                Ok(DVal::Bool(match *op {
                    "==" => a == b,
                    "!=" => a != b,
                    "<" => sa < sb,
                    ">" => sa > sb,
                    "<=" => sa <= sb,
                    ">=" => sa >= sb,
                    _ => unreachable!(),
                }))
            }
            (DVal::F64(a), DVal::F64(b)) => Ok(DVal::Bool(match *op {
                "==" => a == b,
                "!=" => a != b,
                "<" => a < b,
                ">" => a > b,
                "<=" => a <= b,
                ">=" => a >= b,
                _ => unreachable!(),
            })),
            _ => Err("cmp type".into()),
        },
    }
}

pub struct PolicyContract {
    pub name: String,
    pub machine: String,
    pub result_kind: String, // "i64" | "f64"
    inputs: Vec<(String, DSort)>,
    x_regs: crate::json::Regs<String>,
    d_regs: crate::json::Regs<String>,
    expected_expr: DExpr,
    expected_smt: String,
    invariants: Vec<(String, DExpr, String)>,
    pub check: String,
    pub outcomes: Vec<u64>,
    cases: Vec<(Vec<String>, Vec<u64>)>,
}

fn is_ident(s: &str) -> bool {
    let mut cs = s.chars();
    matches!(cs.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
        && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

impl PolicyContract {
    pub fn parse(source: &str) -> Result<Self, String> {
        let lines: Vec<String> = source
            .lines()
            .map(|l| l.split('#').next().unwrap_or("").trim().to_string())
            .filter(|l| !l.is_empty())
            .collect();
        let mut idx = 0usize;
        let take = |idx: &mut usize| -> Result<&str, String> {
            let s = lines
                .get(*idx)
                .map(String::as_str)
                .ok_or_else(|| "unexpected end of decision contract".to_string())?;
            *idx += 1;
            Ok(s)
        };

        let name = take(&mut idx)?
            .strip_prefix("law ")
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected law <Name>".to_string())?
            .to_string();
        let machine = take(&mut idx)?
            .strip_prefix("machine arm64-macos ")
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected machine arm64-macos <sym>".to_string())?
            .to_string();
        let result_kind = take(&mut idx)?
            .strip_prefix("abi decision ")
            .map(str::trim)
            .filter(|s| *s == "i64" || *s == "f64")
            .ok_or_else(|| "expected abi decision (i64|f64)".to_string())?
            .to_string();

        let mut inputs = Vec::new();
        let mut x_regs = crate::json::Regs::new();
        let mut d_regs = crate::json::Regs::new();
        let mut sorts = crate::json::SmallMap::new();
        let mut env = crate::json::SmallMap::new();

        while idx < lines.len() && lines[idx].starts_with("input ") {
            let l = lines[idx].clone();
            idx += 1;
            let rest = l.strip_prefix("input ").unwrap();
            let (k_raw, t_raw) = rest
                .split_once(':')
                .ok_or_else(|| "bad input".to_string())?;
            let k = k_raw.trim().to_string();
            let s = match t_raw.trim() {
                "i64" => DSort::I64,
                "f64" => DSort::F64,
                _ => return Err("bad input type".into()),
            };
            if !is_ident(&k) || k == "result" || sorts.contains_key(&k) {
                return Err("duplicate or stacked argument".into());
            }
            let sym = format!("in_{k}");
            if s == DSort::I64 {
                if x_regs.len() >= 8 {
                    return Err("duplicate or stacked argument".into());
                }
                x_regs.insert(x_regs.len() as u32, sym.clone());
            } else {
                if d_regs.len() >= 8 {
                    return Err("duplicate or stacked argument".into());
                }
                d_regs.insert(d_regs.len() as u32, sym.clone());
            }
            sorts.insert(k.clone(), s);
            env.insert(k.clone(), sym);
            inputs.push((k, s));
        }

        let out_prefix = format!("output result: {result_kind} = ");
        let expr_raw = take(&mut idx)?
            .strip_prefix(&out_prefix)
            .ok_or_else(|| format!("expected {out_prefix}<expr>"))?;
        if inputs.is_empty() || inputs.len() > 12 || expr_raw.len() > 2048 {
            return Err("decision size".into());
        }
        let expected_expr = parse_dec_expr(expr_raw.trim())?;
        let (exp_sort, expected_smt) = dexpr_to_smt(&expected_expr, &sorts, &env)?;
        let want_sort = if result_kind == "i64" {
            DSort::I64
        } else {
            DSort::F64
        };
        if exp_sort != want_sort {
            return Err("decision result type".into());
        }

        let mut inv_sorts = sorts.clone();
        inv_sorts.insert("result".into(), want_sort);
        let mut inv_env = env.clone();
        inv_env.insert("result".into(), "out_result".into());

        let mut invariants = Vec::new();
        let mut inv_names = BTreeSet::new();
        while idx < lines.len() && lines[idx].starts_with("invariant ") {
            let l = lines[idx].clone();
            idx += 1;
            let rest = l.strip_prefix("invariant ").unwrap();
            let (k_raw, claim_raw) = rest
                .split_once(" = ")
                .ok_or_else(|| "bad invariant".to_string())?;
            let k = k_raw.trim().to_string();
            if !is_ident(&k) || inv_names.contains(&k) || claim_raw.len() > 2048 {
                return Err("duplicate or large invariant".into());
            }
            let ie = parse_dec_expr(claim_raw.trim())?;
            let (is, ismt) = dexpr_to_smt(&ie, &inv_sorts, &inv_env)?;
            if is != DSort::Bool {
                return Err("invariant type".into());
            }
            inv_names.insert(k.clone());
            invariants.push((k, ie, ismt));
        }

        let check = take(&mut idx)?
            .strip_prefix("check ")
            .and_then(|r| r.strip_suffix(" = machine_matches_outputs"))
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected check <name> = machine_matches_outputs".to_string())?
            .to_string();
        if take(&mut idx)? != format!("reject {check}: instruction") {
            return Err(format!("expected reject {check}: instruction"));
        }
        let outcomes_raw = take(&mut idx)?
            .strip_prefix("cover outcomes ")
            .ok_or_else(|| "expected cover outcomes ...".to_string())?;
        if idx != lines.len() {
            return Err("decision outcomes".into());
        }
        let outcomes = if result_kind == "f64" {
            if outcomes_raw.trim() != "f64" {
                return Err("decision outcomes".into());
            }
            Vec::new()
        } else {
            let mut vals = Vec::new();
            for tok in outcomes_raw.split_whitespace() {
                let n: u64 = tok.parse().map_err(|_| "decision outcomes".to_string())?;
                if n >= (1u64 << 63) {
                    return Err("decision outcomes".into());
                }
                vals.push(n);
            }
            let uniq = crate::json::bset(vals.iter().copied());
            if uniq.len() < 2 {
                return Err("decision outcomes".into());
            }
            vals
        };

        Ok(Self {
            name,
            machine,
            result_kind,
            inputs,
            x_regs,
            d_regs,
            expected_expr,
            expected_smt,
            invariants,
            check,
            outcomes,
            cases: Vec::new(),
        })
    }

    pub fn replay(&mut self, doc: &Json) -> Result<usize, String> {
        let rows = doc.as_arr().ok_or_else(|| "decision rows".to_string())?;
        if rows.len() < 2 || rows.len() > 512 {
            return Err("decision rows".into());
        }
        let mut cases = Vec::with_capacity(rows.len());
        let mut seen_res = BTreeSet::new();
        let mut col_sets: Vec<BTreeSet<u64>> = vec![BTreeSet::new(); self.inputs.len()];

        for row in rows {
            let obj = row.as_obj().ok_or_else(|| "decision trace".to_string())?;
            if obj.len() != 2 || !obj.contains_key("inputs") || !obj.contains_key("result") {
                return Err("decision trace".into());
            }
            let in_arr = obj["inputs"]
                .as_arr()
                .ok_or_else(|| "decision trace".to_string())?;
            let res_hex = obj["result"]
                .as_str()
                .ok_or_else(|| "decision trace".to_string())?;
            if in_arr.len() != self.inputs.len()
                || res_hex.len() != 16
                || !res_hex
                    .bytes()
                    .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            {
                return Err("decision trace".into());
            }
            let mut hexes = Vec::with_capacity(self.inputs.len());
            let mut raw_in = Vec::with_capacity(self.inputs.len());
            let mut env = crate::json::SmallMap::new();
            for (c, ((k, s), item)) in self.inputs.iter().zip(in_arr.iter()).enumerate() {
                let h = item.as_str().ok_or_else(|| "decision trace".to_string())?;
                if h.len() != 16 || !h.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
                    return Err("decision trace".into());
                }
                let v = u64::from_str_radix(h, 16).map_err(|_| "decision trace".to_string())?;
                hexes.push(h.to_string());
                raw_in.push(v);
                col_sets[c].insert(v);
                env.insert(
                    k.clone(),
                    if *s == DSort::I64 {
                        DVal::I64(v)
                    } else {
                        DVal::F64(f64::from_bits(v))
                    },
                );
            }
            let res_raw =
                u64::from_str_radix(res_hex, 16).map_err(|_| "decision trace".to_string())?;
            let matches = match eval_dec_concrete(&self.expected_expr, &env)? {
                DVal::I64(v) => v == res_raw,
                DVal::F64(v) => {
                    v.to_bits() == res_raw || (v.is_nan() && f64::from_bits(res_raw).is_nan())
                }
                DVal::Bool(_) => false,
            };
            if !matches {
                return Err("decision replay differs".into());
            }
            seen_res.insert(res_raw);
            cases.push((hexes, raw_in));
        }

        if seen_res.len() <= 1
            || (!self.outcomes.is_empty() && seen_res != self.outcomes.iter().copied().collect())
        {
            return Err("unobserved decision outcome".into());
        }
        for (c, (_, s)) in self.inputs.iter().enumerate() {
            let needed: &[u64] = if *s == DSort::I64 {
                &SPECIAL_I64
            } else {
                &SPECIAL_F64
            };
            if needed.iter().any(|x| !col_sets[c].contains(x)) {
                return Err("missing extremes".into());
            }
        }
        self.cases = cases;
        Ok(rows.len())
    }
}

type Flags = (String, String, String, String);
type PolicyTranslation = (Vec<String>, Vec<(String, String)>, BTreeSet<(usize, u32)>);
type PolicyTodoEntry = (
    usize,
    crate::json::Regs<String>,
    crate::json::Regs<String>,
    Option<Flags>,
    String,
);

fn translate_policy(law: &PolicyContract, words: &[u32]) -> Result<PolicyTranslation, String> {
    let mut todo: Vec<PolicyTodoEntry> = vec![(
        0,
        law.x_regs.clone(),
        law.d_regs.clone(),
        None,
        "true".into(),
    )];
    let mut visited = BTreeSet::new();
    let mut exits = Vec::new();
    let mut flips = BTreeSet::new();
    let mut defs = Vec::new();

    let mut bind = |val: String, ty: &str| -> String {
        let k = format!("t{}", defs.len());
        defs.push(format!("(define-fun {k} () {ty} {val})"));
        k
    };

    while let Some((pc, mut x, mut d, mut f, mut g)) = todo.pop() {
        if exits.len() + todo.len() >= 128 || pc >= words.len() {
            return Err("decision path bound or fallthrough".into());
        }
        visited.insert(pc);
        let w = words[pc];
        let rd = w & 31;
        let rn = (w >> 5) & 31;
        let rm = (w >> 16) & 31;
        let op = w & 0xFFE0_FC00;
        let op_fffc = w & 0xFFFF_FC00;

        let read_x = |r: u32, x: &crate::json::Regs<String>| -> Result<String, String> {
            if r == 31 {
                Ok(bv(0, 64))
            } else {
                x.get(&r).cloned().ok_or_else(|| format!("undefined x{r}"))
            }
        };
        let read_d = |r: u32, d: &crate::json::Regs<String>| -> Result<String, String> {
            d.get(&r).cloned().ok_or_else(|| format!("undefined d{r}"))
        };

        if w == RET {
            let ret = if law.result_kind == "i64" {
                read_x(0, &x)?
            } else {
                read_d(0, &d)?
            };
            exits.push((g, ret));
            continue;
        }

        if (w & 0xFF00_0010) == 0x5400_0000 {
            let delta = sign_ext_bits((w >> 5) & 524287, 19);
            if delta <= 0 {
                return Err("unproved loop".into());
            }
            let test = condition(rd & 15, f.as_ref())?;
            let taken = bind(crate::json::s2("and", &g, &test), "Bool");
            todo.push((
                (pc as i64 + delta) as usize,
                x.clone(),
                d.clone(),
                f.clone(),
                taken,
            ));
            g = bind(format!("(and {g} {})", neg(&test)), "Bool");
            flips.insert((pc, 1));
        } else if (w & 0xFE00_0000) == 0xB400_0000 {
            let delta = sign_ext_bits((w >> 5) & 524287, 19);
            if delta <= 0 {
                return Err("unproved loop".into());
            }
            let rv = read_x(rd, &x)?;
            let test = if (w & 0x100_0000) != 0 {
                format!("(distinct {rv} {})", bv(0, 64))
            } else {
                format!("(= {rv} {})", bv(0, 64))
            };
            let taken = bind(crate::json::s2("and", &g, &test), "Bool");
            todo.push((
                (pc as i64 + delta) as usize,
                x.clone(),
                d.clone(),
                f.clone(),
                taken,
            ));
            g = bind(format!("(and {g} {})", neg(&test)), "Bool");
            flips.insert((pc, 1 << 24));
        } else if (w & 0x7FE0_0800) == 0x1A80_0000 {
            let test = condition((w >> 12) & 15, f.as_ref())?;
            let mut alt = read_x(rm, &x)?;
            if (w & 1024) != 0 {
                alt = format!("(bvadd {alt} {})", bv(1, 64));
            }
            let mut val = choose(&test, &read_x(rn, &x)?, &alt);
            if (w >> 31) == 0 {
                val = extend(&extract(&val, 31, 0), 32, false);
            }
            if rd > 17 {
                return Err("reserved integer register".into());
            }
            x.insert(rd, bind(val, "(_ BitVec 64)"));
            flips.insert((pc, 4096));
        } else if (w & 0xFFE0_0410) == 0xFA40_0000 {
            let test = condition((w >> 12) & 15, f.as_ref())?;
            let rhs = if (w & 2048) != 0 {
                bv(rm as u64, 64)
            } else {
                read_x(rm, &x)?
            };
            let nf = bv_flags(&read_x(rn, &x)?, &rhs, 64, true);
            f = Some((
                bind(
                    choose(&test, &nf.0, if (rd & 8) != 0 { "true" } else { "false" }),
                    "Bool",
                ),
                bind(
                    choose(&test, &nf.1, if (rd & 4) != 0 { "true" } else { "false" }),
                    "Bool",
                ),
                bind(
                    choose(&test, &nf.2, if (rd & 2) != 0 { "true" } else { "false" }),
                    "Bool",
                ),
                bind(
                    choose(&test, &nf.3, if (rd & 1) != 0 { "true" } else { "false" }),
                    "Bool",
                ),
            ));
        } else if matches!(op, 0xEB00_0000 | 0xAB00_0000 | 0xCB00_0000 | 0x8B00_0000)
            || matches!(
                w & 0xFFC0_0000,
                0xF100_0000 | 0xB100_0000 | 0x9100_0000 | 0xD100_0000
            )
        {
            let imm = (w & 0x1F00_0000) == 0x1100_0000;
            if imm && (rn == 31 || (rd == 31 && (w & 0x2000_0000) == 0)) {
                return Err("stack pointer".into());
            }
            let a = read_x(rn, &x)?;
            let b = if imm {
                bv(((w >> 10) & 4095) as u64, 64)
            } else {
                read_x(rm, &x)?
            };
            let sub = (w & 0x4000_0000) != 0;
            if (w & 0x2000_0000) != 0 {
                let nf = bv_flags(&a, &b, 64, sub);
                f = Some((
                    bind(nf.0, "Bool"),
                    bind(nf.1, "Bool"),
                    bind(nf.2, "Bool"),
                    bind(nf.3, "Bool"),
                ));
            }
            if rd != 31 {
                if rd > 17 {
                    return Err("reserved integer register".into());
                }
                let val = if sub {
                    crate::json::s2("bvsub", &a, &b)
                } else {
                    crate::json::s2("bvadd", &a, &b)
                };
                x.insert(rd, bind(val, "(_ BitVec 64)"));
            }
            flips.insert((pc, 1 << 30));
        } else if (w & 0xFFC0_001F) == 0x7100_001F {
            if rn == 31 {
                return Err("stack compare".into());
            }
            let nf = bv_flags(
                &extract(&read_x(rn, &x)?, 31, 0),
                &bv(((w >> 10) & 4095) as u64, 32),
                32,
                true,
            );
            f = Some((
                bind(nf.0, "Bool"),
                bind(nf.1, "Bool"),
                bind(nf.2, "Bool"),
                bind(nf.3, "Bool"),
            ));
        } else if op == 0xAA00_0000 {
            if rd > 17 {
                return Err("reserved integer register".into());
            }
            let v = format!("(bvor {} {})", read_x(rn, &x)?, read_x(rm, &x)?);
            x.insert(rd, bind(v, "(_ BitVec 64)"));
        } else if matches!(w & 0x7F80_0000, 0x5280_0000 | 0x7280_0000 | 0x1280_0000) {
            let shift = ((w >> 21) & 3) * 16;
            let width = if (w >> 31) != 0 { 64 } else { 32 };
            if shift >= width {
                return Err("move shift".into());
            }
            let imm = (((w >> 5) & 65535) as u64) << shift;
            let kind = (w >> 29) & 3;
            let mut val = bv(if kind == 0 { !imm } else { imm }, 64);
            if kind == 3 {
                val = format!(
                    "(bvor {val} (bvand {} {}))",
                    read_x(rd, &x)?,
                    bv(!(65535u64 << shift), 64)
                );
            }
            if width == 32 {
                val = extend(&extract(&val, 31, 0), 32, false);
            }
            if rd > 17 {
                return Err("reserved integer register".into());
            }
            x.insert(rd, bind(val, "(_ BitVec 64)"));
            flips.insert((pc, 32));
        } else if (w & 0xFF80_03E0) == 0xB200_03E0 {
            if rd > 17 {
                return Err("reserved integer register".into());
            }
            x.insert(rd, bv(logical_constant(w)?, 64));
        } else if op == 0x9AC0_0800 {
            if rd > 17 {
                return Err("reserved integer register".into());
            }
            let a = read_x(rn, &x)?;
            let b = read_x(rm, &x)?;
            let v = choose(
                &format!("(= {b} {})", bv(0, 64)),
                &bv(0, 64),
                &crate::json::s2("bvudiv", &a, &b),
            );
            x.insert(rd, bind(v, "(_ BitVec 64)"));
        } else if (w & 0xFFE0_8000) == 0x9B00_8000 {
            if rd > 17 {
                return Err("reserved integer register".into());
            }
            let ra = (w >> 10) & 31;
            let v = format!(
                "(bvsub {} (bvmul {} {}))",
                read_x(ra, &x)?,
                read_x(rn, &x)?,
                read_x(rm, &x)?
            );
            x.insert(rd, bind(v, "(_ BitVec 64)"));
        } else if (w & 0xFFFF_FFE0) == 0x6F00_E400 {
            if (8..16).contains(&rd) {
                return Err("saved FP register".into());
            }
            d.insert(rd, fp_lit(0));
        } else if op_fffc == 0x9E67_0000 {
            if (8..16).contains(&rd) {
                return Err("saved FP register".into());
            }
            let v = format!("((_ to_fp 11 53) {})", read_x(rn, &x)?);
            d.insert(rd, bind(v, FP));
        } else if (w & 0xFFE0_1FE0) == 0x1E60_1000 {
            if (8..16).contains(&rd) {
                return Err("saved FP register".into());
            }
            let m = ((w >> 13) & 255) as u64;
            let expo = (if (m & 64) != 0 { 1020 } else { 1024 }) + ((m >> 4) & 3);
            let bits = ((m >> 7) << 63) | (expo << 52) | ((m & 15) << 48);
            d.insert(rd, fp_lit(bits));
            flips.insert((pc, 8192));
        } else if (w & 0xFFE0_FC1F) == 0x1E60_2000 || (w & 0xFFFF_FC1F) == 0x1E60_2008 {
            let a = read_d(rn, &d)?;
            let b = if rd == 8 { fp_lit(0) } else { read_d(rm, &d)? };
            let nf = fp_compare_flags(&a, &b);
            f = Some((
                bind(nf.0, "Bool"),
                bind(nf.1, "Bool"),
                bind(nf.2, "Bool"),
                bind(nf.3, "Bool"),
            ));
        } else if (w & 0xFFE0_0C10) == 0x1E60_0400 {
            let test = condition((w >> 12) & 15, f.as_ref())?;
            let nf = fp_compare_flags(&read_d(rn, &d)?, &read_d(rm, &d)?);
            f = Some((
                bind(
                    choose(&test, &nf.0, if (rd & 8) != 0 { "true" } else { "false" }),
                    "Bool",
                ),
                bind(
                    choose(&test, &nf.1, if (rd & 4) != 0 { "true" } else { "false" }),
                    "Bool",
                ),
                bind(
                    choose(&test, &nf.2, if (rd & 2) != 0 { "true" } else { "false" }),
                    "Bool",
                ),
                bind(
                    choose(&test, &nf.3, if (rd & 1) != 0 { "true" } else { "false" }),
                    "Bool",
                ),
            ));
        } else if (w & 0xFFE0_0C00) == 0x1E60_0C00 {
            if (8..16).contains(&rd) {
                return Err("saved FP register".into());
            }
            let test = condition((w >> 12) & 15, f.as_ref())?;
            let v = choose(&test, &read_d(rn, &d)?, &read_d(rm, &d)?);
            d.insert(rd, bind(v, FP));
            flips.insert((pc, 4096));
        } else if matches!(op, 0x1E60_0800 | 0x1E60_1800 | 0x1E60_2800 | 0x1E60_3800) {
            if (8..16).contains(&rd) {
                return Err("saved FP register".into());
            }
            let sym = match (w >> 12) & 3 {
                0 => "mul",
                1 => "div",
                2 => "add",
                _ => "sub",
            };
            let v = fp_numeric_smt(sym, read_d(rn, &d)?, read_d(rm, &d)?);
            d.insert(rd, bind(v, FP));
            flips.insert((pc, 4096));
        } else if op_fffc == 0x1E60_C000 {
            if (8..16).contains(&rd) {
                return Err("saved FP register".into());
            }
            let v = format!("(fp.abs {})", read_d(rn, &d)?);
            d.insert(rd, bind(v, FP));
        } else if op == 0x7EE0_D400 {
            if (8..16).contains(&rd) {
                return Err("saved FP register".into());
            }
            let v = format!(
                "(fp.abs (fp.sub RNE {} {}))",
                read_d(rn, &d)?,
                read_d(rm, &d)?
            );
            d.insert(rd, bind(v, FP));
            flips.insert((pc, 1 << 16));
        } else {
            return Err(format!("unsupported decision word {w:08x} at {pc}"));
        }
        todo.push((pc + 1, x, d, f, g));
    }

    if visited.len() != words.len() || exits.is_empty() {
        return Err("unaccounted decision instructions".into());
    }
    Ok((defs, exits, flips))
}

fn input_decls(law: &PolicyContract) -> String {
    let mut s = String::new();
    for (k, sort) in &law.inputs {
        let ty = if *sort == DSort::I64 {
            "(_ BitVec 64)"
        } else {
            FP
        };
        s.push_str(&format!("(declare-const in_{k} {ty})\n"));
    }
    s
}

fn prove_policy(
    law: &PolicyContract,
    words: &[u32],
) -> Result<(usize, BTreeMap<String, Json>, Json, String), String> {
    let (defs, exits, flips) = translate_policy(law, words)?;
    let decls = input_decls(law);

    let mut goals: Vec<(String, String)> = Vec::new();
    let all_g = format!(
        "(or {})",
        exits
            .iter()
            .map(|(g, _)| g.as_str())
            .collect::<Vec<_>>()
            .join(" ")
    );
    goals.push(("total".into(), crate::json::s1("not", &all_g)));
    if !law.outcomes.is_empty() {
        let in_range = format!(
            "(or {})",
            law.outcomes
                .iter()
                .map(|&y| format!("(= {} {})", law.expected_smt, bv(y, 64)))
                .collect::<Vec<_>>()
                .join(" ")
        );
        goals.push(("range".into(), crate::json::s1("not", &in_range)));
    }
    for (g, v) in &exits {
        goals.push((
            "return".into(),
            format!("(and {g} (distinct {v} {}))", law.expected_smt),
        ));
    }
    let out_sort = if law.result_kind == "i64" {
        "(_ BitVec 64)"
    } else {
        FP
    };
    for (key, _, ismt) in &law.invariants {
        for (g, v) in &exits {
            goals.push((
                key.clone(),
                format!("(let ((out_result {v})) (and {g} (not {ismt})))"),
            ));
        }
    }
    let _ = out_sort;

    let mut q =
        String::from("(set-logic QF_FPBV)\n(set-option :timeout 10000)\n(get-info :version)\n");
    q.push_str(&decls);
    for d in &defs {
        q.push_str(d);
        q.push('\n');
    }
    for (_, bad_term) in &goals {
        q.push_str(&format!(
            "(push)\n(assert {bad_term})\n(check-sat)\n(pop)\n"
        ));
    }
    let lines = run_z3(&q)?;
    let solver_ver = parse_z3_info_version(
        lines
            .first()
            .ok_or_else(|| "inconclusive decision".to_string())?,
    );
    let answers = &lines[1..];
    if answers.len() != goals.len() {
        return Err("inconclusive decision".into());
    }
    for ((label, _), ans) in goals.iter().zip(answers.iter()) {
        match ans.trim() {
            "unsat" => {}
            "sat" => return Err(format!("wrong decision {label}")),
            _ => return Err(format!("inconclusive decision {label}")),
        }
    }

    // Check invariant falsifying controls concretely on observed replay cases
    let mut inv_controls: BTreeMap<String, Json> = BTreeMap::new();
    for (key, ie, _) in &law.invariants {
        let mut found = None;
        for (row_i, (_, raw_in)) in law.cases.iter().enumerate() {
            let mut env = crate::json::SmallMap::new();
            for ((k, s), &v) in law.inputs.iter().zip(raw_in.iter()) {
                env.insert(
                    k.clone(),
                    if *s == DSort::I64 {
                        DVal::I64(v)
                    } else {
                        DVal::F64(f64::from_bits(v))
                    },
                );
            }
            for &alt in &law.outcomes {
                env.insert("result".into(), DVal::I64(alt));
                if matches!(eval_dec_concrete(ie, &env)?, DVal::Bool(false)) {
                    let mut m = BTreeMap::new();
                    m.insert("row".into(), Json::Int(row_i as i128));
                    m.insert("wrong_result".into(), Json::Int(alt as i128));
                    found = Some(Json::Obj(m));
                    break;
                }
            }
            if found.is_some() {
                break;
            }
        }
        let ctrl = found.ok_or_else(|| format!("missing invariant counterexample {key}"))?;
        inv_controls.insert(key.clone(), ctrl);
    }

    // Grounded instruction mutation check across replay cases
    let sample_limit = law.cases.len().min(64);
    for &(idx, mask) in flips.iter().rev() {
        let mut mutated = words.to_vec();
        mutated[idx] ^= mask;
        let Ok((m_defs, m_exits, _)) = translate_policy(law, &mutated) else {
            continue;
        };
        let mismatch = format!(
            "(or {})",
            m_exits
                .iter()
                .map(|(g, v)| format!("(and {g} (distinct {v} {}))", law.expected_smt))
                .collect::<Vec<_>>()
                .join(" ")
        );
        let mut mq = String::from("(set-logic QF_FPBV)\n(set-option :timeout 10000)\n");
        for (_, raw_in) in &law.cases[..sample_limit] {
            mq.push_str("(push)\n");
            for ((k, s), &v) in law.inputs.iter().zip(raw_in.iter()) {
                if *s == DSort::I64 {
                    mq.push_str(&format!(
                        "(define-fun in_{k} () (_ BitVec 64) {})\n",
                        bv(v, 64)
                    ));
                } else {
                    mq.push_str(&format!("(define-fun in_{k} () {FP} {})\n", fp_lit(v)));
                }
            }
            for d in &m_defs {
                mq.push_str(d);
                mq.push('\n');
            }
            mq.push_str(&format!("(assert {mismatch})\n(check-sat)\n(pop)\n"));
        }
        if let Ok(m_ans) = run_z3(&mq) {
            if let Some(pos) = m_ans.iter().position(|a| a.trim() == "sat") {
                let (hexes, _) = &law.cases[pos];
                let mut ex_map = BTreeMap::new();
                for ((k, _), h) in law.inputs.iter().zip(hexes.iter()) {
                    ex_map.insert(k.clone(), Json::Str(h.clone()));
                }
                let mut mut_obj = BTreeMap::new();
                mut_obj.insert("after".into(), Json::Str(format!("{:08x}", mutated[idx])));
                mut_obj.insert("before".into(), Json::Str(format!("{:08x}", words[idx])));
                mut_obj.insert("counterexample".into(), Json::Obj(ex_map));
                mut_obj.insert("offset".into(), Json::Num((idx * 4) as f64));
                return Ok((exits.len(), inv_controls, Json::Obj(mut_obj), solver_ver));
            }
        }
    }

    Err("missing altered instruction discrepancy".into())
}

pub fn verify(spec_path: &Path, trace_path: &Path, binary_path: &Path) -> Result<Json, String> {
    let raw_spec =
        fs::read(spec_path).map_err(|e| format!("cannot read {}: {e}", spec_path.display()))?;
    let source =
        std::str::from_utf8(&raw_spec).map_err(|_| "invalid UTF-8 in law file".to_string())?;
    let mut law = PolicyContract::parse(source)?;

    let raw_trace = fs::read(trace_path)
        .map_err(|e| format!("cannot read trace {}: {e}", trace_path.display()))?;
    let trace_str =
        std::str::from_utf8(&raw_trace).map_err(|_| "invalid UTF-8 in trace".to_string())?;
    let trace_doc = json::parse_strict(trace_str)?;
    let rows = law.replay(&trace_doc)?;

    let image = fs::read(binary_path)
        .map_err(|e| format!("cannot read binary {}: {e}", binary_path.display()))?;
    let (offset, body, _) = extract_function(&image, &law.machine, false, 256)?;
    let words = instructions(&body)?;
    let (count, inv_controls, mutation, solver_ver) = prove_policy(&law, &words)?;

    let exe_bytes = std::env::current_exe()
        .and_then(fs::read)
        .unwrap_or_default();
    let exe_hash = sha256_hex(&exe_bytes);

    let mut m = BTreeMap::new();
    m.insert("abi".into(), Json::Str("decision".into()));
    m.insert("checker".into(), Json::Str(exe_hash.clone()));
    m.insert("code".into(), Json::Str(sha256_hex(&body)));
    m.insert("constants_checker".into(), Json::Str(exe_hash.clone()));
    m.insert("image".into(), Json::Str(sha256_hex(&image)));
    m.insert("instructions".into(), Json::Num(words.len() as f64));
    m.insert("invariants".into(), Json::Obj(inv_controls));
    m.insert("mutation".into(), mutation);
    m.insert("offset".into(), Json::Num(offset as f64));
    m.insert(
        "outcomes".into(),
        Json::Arr(law.outcomes.iter().map(|&v| Json::Int(v as i128)).collect()),
    );
    m.insert(
        "padding".into(),
        Json::Num((body.len() - 4 * words.len()) as f64),
    );
    m.insert("paths".into(), Json::Num(count as f64));
    m.insert("paths_checker".into(), Json::Str(exe_hash.clone()));
    m.insert("policy_checker".into(), Json::Str(exe_hash.clone()));
    m.insert("result".into(), Json::Str(law.result_kind));
    m.insert("symbol".into(), Json::Str(law.machine));
    m.insert("target".into(), Json::Str("arm64-macos".into()));

    let mut obligations: Vec<Json> = law
        .invariants
        .iter()
        .map(|(k, _, _)| Json::Str(format!("invariant {k}")))
        .collect();
    obligations.push(Json::Str(format!("prove {}", law.check)));
    obligations.push(Json::Str(format!("reject {}", law.check)));
    obligations.push(Json::Str("cover outcomes".into()));

    let mut out = BTreeMap::new();
    out.insert("checker".into(), Json::Str(exe_hash));
    out.insert("engine".into(), Json::Str("rust-native".into()));
    out.insert("implementation".into(), Json::Str("replayed".into()));
    out.insert("law".into(), Json::Str(law.name));
    out.insert("machine".into(), Json::Obj(m));
    out.insert("obligations".into(), Json::Arr(obligations));
    out.insert("rows".into(), Json::Num(rows as f64));
    out.insert("solver".into(), Json::Str(solver_ver));
    out.insert("source".into(), Json::Str(sha256_hex(&raw_spec)));
    out.insert("trace".into(), Json::Str(sha256_hex(&raw_trace)));
    out.insert("version".into(), Json::Num(1.0));
    Ok(Json::Obj(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_mixed_i64_f64_admission_decision_and_invariant() {
        let spec = r#"law Admission
machine arm64-macos admission
abi decision i64
input same: i64
input end: i64
input decision: i64
input ask: f64
input bid: f64
output result: i64 = 1 if decision < end and bid < ask and same != 0 else 0
invariant expiry = decision < end or result == 0
check gate = machine_matches_outputs
reject gate: instruction
cover outcomes 0 1"#;
        let words = [
            0xF100001Fu32,
            0xFA421024,
            0x1A9FD7E8,
            0x1E612000,
            0x1A88D3E0,
            0xD65F03C0,
        ];
        let mut c = PolicyContract::parse(spec).unwrap();
        let seed: [u64; 5] = [1, 12, 11, 60.0f64.to_bits(), 59.0f64.to_bits()];
        let specials = [
            0u64,
            1,
            (1u64 << 63) - 1,
            1u64 << 63,
            u64::MAX,
            0x7FEFFFFFFFFFFFFF,
            0x7FF0000000000000,
            0xFFF0000000000000,
            0x7FF8000000000000,
            0x7FF0000000000001,
        ];
        let mut rows = Vec::new();
        for k in 0..5 {
            for &raw in &specials {
                let mut v = seed;
                v[k] = raw;
                let yes = v[0] != 0
                    && (v[1] as i64) > (v[2] as i64)
                    && f64::from_bits(v[3]) > f64::from_bits(v[4]);
                let mut row = BTreeMap::new();
                row.insert(
                    "inputs".into(),
                    Json::Arr(v.iter().map(|x| Json::Str(format!("{x:016x}"))).collect()),
                );
                row.insert("result".into(), Json::Str(format!("{:016x}", yes as u64)));
                rows.push(Json::Obj(row));
            }
        }
        c.replay(&Json::Arr(rows)).unwrap();
        let (paths, invs, _, _) = prove_policy(&c, &words).unwrap();
        assert_eq!(paths, 1);
        assert!(invs.contains_key("expiry"));
        // Corrupting CSEL condition must fail
        let mut bad = words;
        bad[2] ^= 4096;
        assert!(prove_policy(&c, &bad).is_err());
    }
}
