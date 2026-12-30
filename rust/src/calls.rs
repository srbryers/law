//! Native Rust compositional validation of direct Apple Silicon arm64 calls
//! (`abi calls registers|predicate`) with a bounded stack frame.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use crate::arm64::{extract_function, instructions, RET};
use crate::contract::{parse_z3_info_version, run_z3};
use crate::fp::{fp_literal, query_fp, translate_fp, FpContract, FpEval, SPECIAL};
use crate::json::{self, Json};
use crate::paths::signed;
use crate::sha256::sha256_hex;

const FP: &str = "(_ FloatingPoint 11 53)";
const ZERO: &str = "(_ +zero 11 53)";
const NAN_FP: &str = "(_ NaN 11 53)";

fn is_ident(s: &str) -> bool {
    let mut cs = s.chars();
    matches!(cs.next(), Some(c) if c.is_ascii_alphabetic())
        && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

// --- Calls expression parser (supports if-else, invalid(), positive(), leaf calls, +, -, <, and) ---

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
enum CallsExpr {
    Var(String),
    Float(f64),
    Call(String, Vec<CallsExpr>),
    Add(Box<CallsExpr>, Box<CallsExpr>),
    Sub(Box<CallsExpr>, Box<CallsExpr>),
    Lt(Box<CallsExpr>, Box<CallsExpr>),
    And(Vec<CallsExpr>),
    If(Box<CallsExpr>, Box<CallsExpr>, Box<CallsExpr>),
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq)]
enum CTok {
    Ident(String),
    Float(f64),
    LParen,
    RParen,
    Comma,
    Plus,
    Minus,
    Lt,
    Eof,
}

fn lex_calls(s: &str) -> Result<Vec<CTok>, String> {
    let b = s.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'(' => {
                out.push(CTok::LParen);
                i += 1;
            }
            b')' => {
                out.push(CTok::RParen);
                i += 1;
            }
            b',' => {
                out.push(CTok::Comma);
                i += 1;
            }
            b'+' => {
                out.push(CTok::Plus);
                i += 1;
            }
            b'-' => {
                out.push(CTok::Minus);
                i += 1;
            }
            b'<' if i + 1 < b.len() && b[i + 1] == b'=' => {
                return Err("unsupported composition".into());
            }
            b'<' => {
                out.push(CTok::Lt);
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
                    return Err("unsupported composition".into());
                }
                let v: f64 = raw
                    .parse()
                    .map_err(|_| "unsupported composition".to_string())?;
                if !v.is_finite() {
                    return Err("nonfinite literal".into());
                }
                out.push(CTok::Float(v));
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                out.push(CTok::Ident(s[start..i].to_string()));
            }
            _ => return Err("unsupported composition".into()),
        }
    }
    out.push(CTok::Eof);
    Ok(out)
}

struct CParser {
    toks: Vec<CTok>,
    pos: usize,
}

impl CParser {
    fn peek(&self) -> &CTok {
        self.toks.get(self.pos).unwrap_or(&CTok::Eof)
    }

    fn bump(&mut self) -> CTok {
        let t = self.peek().clone();
        if self.pos < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn parse_if(&mut self) -> Result<CallsExpr, String> {
        let body = self.parse_and()?;
        if matches!(self.peek(), CTok::Ident(s) if s == "if") {
            self.bump();
            let test = self.parse_and()?;
            match self.bump() {
                CTok::Ident(s) if s == "else" => {}
                _ => return Err("unsupported composition".into()),
            }
            let orelse = self.parse_if()?;
            Ok(CallsExpr::If(
                Box::new(test),
                Box::new(body),
                Box::new(orelse),
            ))
        } else {
            Ok(body)
        }
    }

    fn parse_and(&mut self) -> Result<CallsExpr, String> {
        let mut xs = vec![self.parse_cmp()?];
        while matches!(self.peek(), CTok::Ident(s) if s == "and") {
            self.bump();
            xs.push(self.parse_cmp()?);
        }
        if xs.len() == 1 {
            Ok(xs.pop().unwrap())
        } else {
            Ok(CallsExpr::And(xs))
        }
    }

    fn parse_cmp(&mut self) -> Result<CallsExpr, String> {
        let left = self.parse_add()?;
        if matches!(self.peek(), CTok::Lt) {
            self.bump();
            let right = self.parse_add()?;
            if matches!(self.peek(), CTok::Lt) {
                return Err("unsupported composition".into());
            }
            Ok(CallsExpr::Lt(Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn parse_add(&mut self) -> Result<CallsExpr, String> {
        let mut left = self.parse_atom()?;
        loop {
            match self.peek() {
                CTok::Plus => {
                    self.bump();
                    let right = self.parse_atom()?;
                    left = CallsExpr::Add(Box::new(left), Box::new(right));
                }
                CTok::Minus => {
                    self.bump();
                    let right = self.parse_atom()?;
                    left = CallsExpr::Sub(Box::new(left), Box::new(right));
                }
                _ => break,
            }
        }
        Ok(left)
    }

    fn parse_atom(&mut self) -> Result<CallsExpr, String> {
        match self.bump() {
            CTok::LParen => {
                let e = self.parse_if()?;
                if !matches!(self.bump(), CTok::RParen) {
                    return Err("unsupported composition".into());
                }
                Ok(e)
            }
            CTok::Float(v) => Ok(CallsExpr::Float(v)),
            CTok::Ident(name) => {
                if matches!(name.as_str(), "if" | "else" | "and") {
                    return Err("unsupported composition".into());
                }
                if matches!(self.peek(), CTok::LParen) {
                    self.bump();
                    let mut args = Vec::new();
                    if !matches!(self.peek(), CTok::RParen) {
                        loop {
                            args.push(self.parse_if()?);
                            match self.peek() {
                                CTok::Comma => {
                                    self.bump();
                                }
                                CTok::RParen => break,
                                _ => return Err("unsupported composition".into()),
                            }
                        }
                    }
                    self.bump();
                    Ok(CallsExpr::Call(name, args))
                } else {
                    Ok(CallsExpr::Var(name))
                }
            }
            _ => Err("unsupported composition".into()),
        }
    }
}

fn parse_calls_expr(raw: &str) -> Result<CallsExpr, String> {
    let toks = lex_calls(raw)?;
    let mut p = CParser { toks, pos: 0 };
    let e = p.parse_if()?;
    if !matches!(p.peek(), CTok::Eof) {
        return Err("unsupported composition".into());
    }
    Ok(e)
}

fn collect_called_links(e: &CallsExpr, out: &mut BTreeSet<String>) {
    match e {
        CallsExpr::Var(_) | CallsExpr::Float(_) => {}
        CallsExpr::Call(name, args) => {
            if name != "positive" && name != "invalid" {
                out.insert(name.clone());
            }
            for a in args {
                collect_called_links(a, out);
            }
        }
        CallsExpr::Add(a, b) | CallsExpr::Sub(a, b) | CallsExpr::Lt(a, b) => {
            collect_called_links(a, out);
            collect_called_links(b, out);
        }
        CallsExpr::And(xs) => {
            for x in xs {
                collect_called_links(x, out);
            }
        }
        CallsExpr::If(c, t, f) => {
            collect_called_links(c, out);
            collect_called_links(t, out);
            collect_called_links(f, out);
        }
    }
}

enum LeafSpec {
    Fp(FpContract),
    Calls(Box<CallsContract>),
}

impl LeafSpec {
    fn abi(&self) -> &str {
        match self {
            LeafSpec::Fp(c) => &c.abi,
            LeafSpec::Calls(c) => &c.abi,
        }
    }

    fn machine(&self) -> &str {
        match self {
            LeafSpec::Fp(c) => &c.machine,
            LeafSpec::Calls(c) => &c.machine,
        }
    }

    fn inputs_len(&self) -> usize {
        match self {
            LeafSpec::Fp(c) => c.inputs.len(),
            LeafSpec::Calls(c) => c.inputs.len(),
        }
    }

    fn eval_concrete(&self, args: &[f64]) -> Result<FpEval, String> {
        match self {
            LeafSpec::Fp(c) => c.eval_concrete_first(args),
            LeafSpec::Calls(c) => c.eval_concrete(args),
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
enum SymVal {
    F64(String),
    Bool(String),
}

impl SymVal {
    fn as_f64(&self) -> Option<&str> {
        match self {
            SymVal::F64(s) => Some(s),
            SymVal::Bool(_) => None,
        }
    }

    fn as_bool(&self) -> Option<&str> {
        match self {
            SymVal::Bool(s) => Some(s),
            SymVal::F64(_) => None,
        }
    }

    fn smt(&self) -> &str {
        match self {
            SymVal::F64(s) | SymVal::Bool(s) => s,
        }
    }
}

pub struct CallsContract {
    pub name: String,
    pub machine: String,
    pub abi: String, // registers | predicate
    pub inputs: Vec<String>,
    output: CallsExpr,
    pub check: String,
    leaves: crate::json::SmallMap<String, LeafSpec>,
    hashes: BTreeMap<String, String>,
    expected: String,
    cases: Vec<Vec<u64>>,
}

impl CallsContract {
    pub fn parse(source: &str, folder: &Path) -> Result<Self, String> {
        let mut budget = 48i32;
        Self::parse_inner(source, folder, &[], &mut budget)
    }

    fn parse_inner(
        source: &str,
        folder: &Path,
        parents: &[String],
        budget: &mut i32,
    ) -> Result<Self, String> {
        let digest = sha256_hex(source.as_bytes());
        if parents.len() >= 4 || parents.contains(&digest) {
            return Err("cyclic or deep composition".into());
        }

        let mut links: Vec<String> = Vec::new();
        let mut clean_lines: Vec<String> = Vec::new();
        for raw_line in source.lines() {
            let trimmed_r = raw_line.trim_end_matches('\r');
            if let Some(rest) = trimmed_r.strip_prefix("link ") {
                if is_ident(rest) {
                    links.push(rest.to_string());
                    continue;
                }
            }
            clean_lines.push(trimmed_r.to_string());
        }

        let link_set = crate::json::bset(links.iter().cloned());
        if links.is_empty() || links.len() > 12 || link_set.len() != links.len() {
            return Err("invalid sibling contracts".into());
        }
        *budget -= links.len() as i32;
        if *budget < 0 || link_set.contains("positive") || link_set.contains("invalid") {
            return Err("link budget or reserved name".into());
        }

        let mut next_parents = parents.to_vec();
        next_parents.push(digest);

        let mut leaves: crate::json::SmallMap<String, LeafSpec> = crate::json::SmallMap::new();
        let mut hashes: BTreeMap<String, String> = BTreeMap::new();
        for name in &links {
            let path = folder.join(format!("{name}.law"));
            let meta = fs::symlink_metadata(&path).map_err(|_| "invalid leaf file".to_string())?;
            if meta.file_type().is_symlink() || !meta.is_file() || meta.len() > 16384 {
                return Err("invalid leaf file".into());
            }
            let raw = fs::read(&path).map_err(|_| "invalid leaf file".to_string())?;
            let child_src =
                std::str::from_utf8(&raw).map_err(|_| "invalid leaf file".to_string())?;
            let is_nested_calls = child_src
                .lines()
                .any(|l| l.trim_end_matches('\r').starts_with("abi calls "));
            let spec = if is_nested_calls {
                LeafSpec::Calls(Box::new(Self::parse_inner(
                    child_src,
                    folder,
                    &next_parents,
                    budget,
                )?))
            } else {
                LeafSpec::Fp(FpContract::parse(child_src)?)
            };
            if spec.abi() != "registers" && spec.abi() != "predicate" {
                return Err("unsupported leaf".into());
            }
            hashes.insert(name.clone(), sha256_hex(&raw));
            leaves.insert(name.clone(), spec);
        }

        let clean = clean_lines.join("\n");
        let has_valid_abi = clean.lines().any(|l| {
            let t = l.trim_end_matches('\r');
            t == "abi calls registers" || t == "abi calls predicate"
        });
        if !has_valid_abi {
            return Err("invalid call ABI".into());
        }
        if clean.len() > 16384 {
            return Err("oversize binary64 contract".into());
        }

        let lines: Vec<String> = clean
            .lines()
            .map(|l| l.split('#').next().unwrap_or("").trim().to_string())
            .filter(|l| !l.is_empty())
            .collect();
        let mut idx = 0usize;
        let next_line = |idx: &mut usize| -> Result<&str, String> {
            let s = lines
                .get(*idx)
                .map(String::as_str)
                .ok_or_else(|| "unexpected end of call contract".to_string())?;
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
            .strip_prefix("abi calls ")
            .map(str::trim)
            .filter(|s| matches!(*s, "registers" | "predicate"))
            .ok_or_else(|| "invalid call ABI".to_string())?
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

        let mut outputs: Vec<(String, CallsExpr)> = Vec::new();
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
            outputs.push((k, parse_calls_expr(rhs.trim())?));
        }

        if inputs.is_empty() || inputs.len() > 8 || outputs.len() != 1 {
            return Err("wrong ABI arity".into());
        }

        let check = next_line(&mut idx)?
            .strip_prefix("check ")
            .and_then(|r| r.strip_suffix(" = machine_matches_outputs"))
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected check <name> = machine_matches_outputs".to_string())?
            .to_string();
        if next_line(&mut idx)? != format!("reject {check}: instruction") {
            return Err(format!("expected reject {check}: instruction"));
        }
        if next_line(&mut idx)? != "cover ieee" {
            return Err("expected cover ieee".into());
        }
        if idx != lines.len() {
            return Err("unexpected binary64 statement".into());
        }

        let output = outputs.pop().unwrap().1;
        let mut called = BTreeSet::new();
        collect_called_links(&output, &mut called);
        if called != link_set {
            return Err("unused link".into());
        }

        let mut contract = Self {
            name,
            machine,
            abi,
            inputs,
            output,
            check,
            leaves,
            hashes,
            expected: String::new(),
            cases: Vec::new(),
        };
        let sym_args: Vec<String> = (0..contract.inputs.len())
            .map(|i| format!("a{i}"))
            .collect();
        let expected_val = contract.eval_symbolic(&sym_args)?;
        contract.expected = expected_val.smt().to_string();
        Ok(contract)
    }

    fn invoke_sym(&self, name: &str, args: &[SymVal]) -> Result<SymVal, String> {
        let leaf = self
            .leaves
            .get(name)
            .ok_or_else(|| "unsupported composition".to_string())?;
        if args.len() != leaf.inputs_len() || args.iter().any(|a| a.as_f64().is_none()) {
            return Err("call signature".into());
        }
        let arg_str: Vec<&str> = args.iter().map(SymVal::smt).collect();
        let call = format!("(call_{name} {})", arg_str.join(" "));
        if leaf.abi() == "registers" {
            Ok(SymVal::F64(call))
        } else {
            Ok(SymVal::Bool(call))
        }
    }

    fn invoke_concrete(&self, name: &str, args: &[FpEval]) -> Result<FpEval, String> {
        let leaf = self
            .leaves
            .get(name)
            .ok_or_else(|| "unsupported composition".to_string())?;
        if args.len() != leaf.inputs_len() {
            return Err("call signature".into());
        }
        let mut fargs = Vec::with_capacity(args.len());
        for a in args {
            match a {
                FpEval::F64(v) => fargs.push(*v),
                FpEval::Bool(_) => return Err("call signature".into()),
            }
        }
        leaf.eval_concrete(&fargs)
    }

    fn eval_symbolic(&self, values: &[String]) -> Result<SymVal, String> {
        let mut env: crate::json::SmallMap<&str, &str> = crate::json::SmallMap::new();
        for (k, v) in self.inputs.iter().zip(values.iter()) {
            env.insert(k.as_str(), v.as_str());
        }
        let v = self.visit_sym(&self.output, &env)?;
        let want_f64 = self.abi == "registers";
        if v.as_f64().is_some() != want_f64 {
            return Err("wrong composed result".into());
        }
        Ok(v)
    }

    fn visit_sym(
        &self,
        e: &CallsExpr,
        env: &crate::json::SmallMap<&str, &str>,
    ) -> Result<SymVal, String> {
        match e {
            CallsExpr::If(test, yes, no) => {
                let g = self.visit_sym(test, env)?;
                let y = self.visit_sym(yes, env)?;
                let n = self.visit_sym(no, env)?;
                let (Some(gb), Some(yf), Some(nf)) = (g.as_bool(), y.as_f64(), n.as_f64()) else {
                    return Err("conditional call types".into());
                };
                Ok(SymVal::F64(crate::json::s3("ite", gb, yf, nf)))
            }
            CallsExpr::Call(name, args) if name == "invalid" && args.is_empty() => {
                Ok(SymVal::F64(NAN_FP.into()))
            }
            CallsExpr::Var(k) => env
                .get(k.as_str())
                .map(|s| SymVal::F64((*s).to_string()))
                .ok_or_else(|| "unsupported composition".to_string()),
            CallsExpr::Float(v) => {
                if !v.is_finite() {
                    return Err("nonfinite literal".into());
                }
                Ok(SymVal::F64(fp_literal(v.to_bits())))
            }
            CallsExpr::Call(name, args) if self.leaves.contains_key(name) => {
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    evaluated.push(self.visit_sym(a, env)?);
                }
                self.invoke_sym(name, &evaluated)
            }
            CallsExpr::Call(name, args) if name == "positive" && args.len() == 1 => {
                let a = self.visit_sym(&args[0], env)?;
                let af = a.as_f64().ok_or_else(|| "bad clamp".to_string())?;
                Ok(SymVal::F64(format!(
                    "(ite (fp.gt {af} {ZERO}) {af} {ZERO})"
                )))
            }
            CallsExpr::Add(l, r) | CallsExpr::Sub(l, r) => {
                let a = self.visit_sym(l, env)?;
                let b = self.visit_sym(r, env)?;
                let (Some(af), Some(bf)) = (a.as_f64(), b.as_f64()) else {
                    return Err("bad addition".into());
                };
                let op = if matches!(e, CallsExpr::Sub(_, _)) {
                    "sub"
                } else {
                    "add"
                };
                Ok(SymVal::F64(format!("(fp.{op} RNE {af} {bf})")))
            }
            CallsExpr::Lt(l, r) => {
                let a = self.visit_sym(l, env)?;
                let b = self.visit_sym(r, env)?;
                let (Some(af), Some(bf)) = (a.as_f64(), b.as_f64()) else {
                    return Err("bad comparison".into());
                };
                Ok(SymVal::Bool(crate::json::s2("fp.lt", af, bf)))
            }
            CallsExpr::And(xs) => {
                let mut terms = Vec::with_capacity(xs.len());
                for x in xs {
                    let v = self.visit_sym(x, env)?;
                    let vb = v.as_bool().ok_or_else(|| "bad conjunction".to_string())?;
                    terms.push(vb.to_string());
                }
                Ok(SymVal::Bool(format!("(and {})", terms.join(" "))))
            }
            _ => Err("unsupported composition".into()),
        }
    }

    pub(crate) fn eval_concrete(&self, values: &[f64]) -> Result<FpEval, String> {
        if values.len() != self.inputs.len() {
            return Err("call signature".into());
        }
        let mut env: crate::json::SmallMap<&str, f64> = crate::json::SmallMap::new();
        for (k, &v) in self.inputs.iter().zip(values.iter()) {
            env.insert(k.as_str(), v);
        }
        let v = self.visit_concrete(&self.output, &env)?;
        let want_f64 = self.abi == "registers";
        if matches!(v, FpEval::F64(_)) != want_f64 {
            return Err("wrong composed result".into());
        }
        Ok(v)
    }

    fn visit_concrete(
        &self,
        e: &CallsExpr,
        env: &crate::json::SmallMap<&str, f64>,
    ) -> Result<FpEval, String> {
        match e {
            CallsExpr::If(test, yes, no) => {
                let g = self.visit_concrete(test, env)?;
                let y = self.visit_concrete(yes, env)?;
                let n = self.visit_concrete(no, env)?;
                match (g, y, n) {
                    (FpEval::Bool(b), FpEval::F64(yv), FpEval::F64(nv)) => {
                        Ok(FpEval::F64(if b { yv } else { nv }))
                    }
                    _ => Err("conditional call types".into()),
                }
            }
            CallsExpr::Call(name, args) if name == "invalid" && args.is_empty() => {
                Ok(FpEval::F64(f64::NAN))
            }
            CallsExpr::Var(k) => env
                .get(k.as_str())
                .copied()
                .map(FpEval::F64)
                .ok_or_else(|| "unsupported composition".to_string()),
            CallsExpr::Float(v) => {
                if !v.is_finite() {
                    return Err("nonfinite literal".into());
                }
                Ok(FpEval::F64(*v))
            }
            CallsExpr::Call(name, args) if self.leaves.contains_key(name) => {
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    evaluated.push(self.visit_concrete(a, env)?);
                }
                self.invoke_concrete(name, &evaluated)
            }
            CallsExpr::Call(name, args) if name == "positive" && args.len() == 1 => {
                match self.visit_concrete(&args[0], env)? {
                    FpEval::F64(a) => Ok(FpEval::F64(if a > 0.0 { a } else { 0.0 })),
                    FpEval::Bool(_) => Err("bad clamp".into()),
                }
            }
            CallsExpr::Add(l, r) | CallsExpr::Sub(l, r) => {
                match (self.visit_concrete(l, env)?, self.visit_concrete(r, env)?) {
                    (FpEval::F64(a), FpEval::F64(b)) => {
                        Ok(FpEval::F64(if matches!(e, CallsExpr::Sub(_, _)) {
                            a - b
                        } else {
                            a + b
                        }))
                    }
                    _ => Err("bad addition".into()),
                }
            }
            CallsExpr::Lt(l, r) => {
                match (self.visit_concrete(l, env)?, self.visit_concrete(r, env)?) {
                    (FpEval::F64(a), FpEval::F64(b)) => Ok(FpEval::Bool(a < b)),
                    _ => Err("bad comparison".into()),
                }
            }
            CallsExpr::And(xs) => {
                let mut all_true = true;
                for x in xs {
                    match self.visit_concrete(x, env)? {
                        FpEval::Bool(b) => all_true &= b,
                        FpEval::F64(_) => return Err("bad conjunction".into()),
                    }
                }
                Ok(FpEval::Bool(all_true))
            }
            _ => Err("unsupported composition".into()),
        }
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
            let got = decode_hex(&obj["outputs"], 1)?;
            let fargs: Vec<f64> = args.iter().map(|&b| f64::from_bits(b)).collect();
            for (c, &bits) in args.iter().enumerate() {
                col_sets[c].insert(bits);
            }
            let valid = match self.eval_concrete(&fargs)? {
                FpEval::Bool(bv_val) => (bv_val as u64) == got[0],
                FpEval::F64(fv) => {
                    fv.to_bits() == got[0] || (fv.is_nan() && f64::from_bits(got[0]).is_nan())
                }
            };
            if !valid {
                return Err(format!("wrong floating result at row {}", i + 1));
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

type FrameLayout = (usize, std::ops::Range<u32>, &'static [u32], usize);

fn layout(words: &[u32]) -> Result<FrameLayout, String> {
    if words.starts_with(&[0x6DBD_2BEB, 0x6D01_23E9, 0xA902_7BFD, 0x9100_83FD]) {
        return Ok((4, 8..12, &[0xA942_7BFD, 0x6D41_23E9, 0x6CC3_2BEB], 48));
    }
    if words.starts_with(&[0x6DBE_23E9, 0xA901_7BFD, 0x9100_43FD]) {
        return Ok((3, 8..10, &[0xA941_7BFD, 0x6CC2_23E9], 32));
    }
    Err("invalid stack frame".into())
}

#[cfg_attr(test, derive(Debug))]
enum WalkErr {
    MissingReg,
    Invalid(String),
}

impl From<String> for WalkErr {
    fn from(s: String) -> Self {
        WalkErr::Invalid(s)
    }
}

#[derive(Clone)]
enum SymX {
    Int(u64),
    Bool(String),
}

#[derive(Clone)]
enum ConcX {
    Int(u64),
    Bool(bool),
}

fn bind_call_def(defs: &mut Vec<String>, val: String, ty: &str) -> String {
    let k = format!("t{}", defs.len());
    defs.push(format!("(define-fun {k} () {ty} {val})"));
    k
}

type SymbolicWalkOut = (Vec<String>, Vec<(String, SymVal, Vec<String>)>);
type SymbolicStackEntry = (
    usize,
    crate::json::Regs<String>,
    crate::json::Regs<SymX>,
    bool,
    Vec<String>,
    String,
);

fn walk_symbolic(
    law: &CallsContract,
    words: &[u32],
    offset: usize,
    targets: &crate::json::SmallMap<usize, String>,
) -> Result<SymbolicWalkOut, WalkErr> {
    let (start, saved, restore, _) = layout(words)?;
    let mut init_d: crate::json::Regs<String> = crate::json::Regs::new();
    for i in 0..law.inputs.len() {
        init_d.insert(i as u32, format!("a{i}"));
    }
    let mut defs: Vec<String> = Vec::new();
    let mut stack: Vec<SymbolicStackEntry> = vec![(
        start,
        init_d,
        crate::json::Regs::new(),
        true,
        Vec::new(),
        "true".into(),
    )];
    let mut visited = crate::json::bset(0..start);
    let mut results: Vec<(String, SymVal, Vec<String>)> = Vec::new();

    while let Some((mut pc, mut d, mut x, mut frame, mut calls, mut guard)) = stack.pop() {
        let mut less: Option<String> = None;
        loop {
            if stack.len() + results.len() >= 32 || pc >= words.len() {
                return Err(WalkErr::Invalid("missing return or excessive paths".into()));
            }
            visited.insert(pc);
            let w = words[pc];
            let rd = w & 31;
            let rn = (w >> 5) & 31;
            let rm = (w >> 16) & 31;
            let op_fc00 = w & 0xFFFF_FC00;
            let op_ffe0 = w & 0xFFFF_FFE0;
            let op_e0fc = w & 0xFFE0_FC00;
            let op_e0fc1f = w & 0xFFE0_FC1F;

            let put = |d: &mut crate::json::Regs<String>, val: String| -> Result<(), WalkErr> {
                if rd >= 8 && !(frame && saved.contains(&rd)) {
                    return Err(WalkErr::Invalid("unsaved FP register".into()));
                }
                d.insert(rd, val);
                Ok(())
            };

            if matches!(w & 0xFC00_0000, 0x9400_0000 | 0x1400_0000) {
                let tail = (w >> 26) == 5;
                if tail == frame {
                    return Err(WalkErr::Invalid("call with unbalanced stack".into()));
                }
                let dest_i = offset as i64 + 4 * (pc as i64 + signed(w & 0x3FF_FFFF, 26));
                if dest_i < 0 {
                    return Err(WalkErr::Invalid("unverified call destination".into()));
                }
                let name = targets
                    .get(&(dest_i as usize))
                    .ok_or_else(|| WalkErr::Invalid("unverified call destination".into()))?;
                let spec = &law.leaves[name];
                if tail && spec.abi() != law.abi {
                    return Err(WalkErr::Invalid("tail result ABI".into()));
                }
                let mut call_args = Vec::with_capacity(spec.inputs_len());
                for i in 0..spec.inputs_len() {
                    let v = d.get(&(i as u32)).ok_or(WalkErr::MissingReg)?;
                    call_args.push(SymVal::F64(v.clone()));
                }
                let raw_val = law.invoke_sym(name, &call_args)?;
                let value = match raw_val {
                    SymVal::F64(s) => SymVal::F64(bind_call_def(&mut defs, s, FP)),
                    SymVal::Bool(s) => SymVal::Bool(bind_call_def(&mut defs, s, "Bool")),
                };
                calls.push(name.clone());
                d.retain(|k, _| saved.contains(k));
                x.clear();
                less = None;
                match &value {
                    SymVal::F64(s) => {
                        d.insert(0, s.clone());
                    }
                    SymVal::Bool(s) => {
                        x.insert(0, SymX::Bool(s.clone()));
                    }
                }
                if tail {
                    results.push((guard, value, calls));
                    break;
                }
            } else if w == RET {
                if frame {
                    return Err(WalkErr::Invalid("return with unrestored stack".into()));
                }
                let value = if law.abi == "predicate" {
                    match x.get(&0).ok_or(WalkErr::MissingReg)? {
                        SymX::Bool(b) => SymVal::Bool(b.clone()),
                        SymX::Int(_) => {
                            return Err(WalkErr::Invalid("invalid result register".into()))
                        }
                    }
                } else {
                    SymVal::F64(d.get(&0).ok_or(WalkErr::MissingReg)?.clone())
                };
                results.push((guard, value, calls));
                break;
            } else if w == restore[0] {
                if !frame
                    || pc + restore.len() > words.len()
                    || words[pc..pc + restore.len()] != *restore
                {
                    return Err(WalkErr::Invalid("missing saved register restore".into()));
                }
                frame = false;
                for reg in saved.clone() {
                    d.remove(&reg);
                }
                for k in pc..pc + restore.len() {
                    visited.insert(k);
                }
                pc += restore.len() - 1;
            } else if op_e0fc == 0x4EA0_1C00 && rn == rm {
                let v = d.get(&rn).ok_or(WalkErr::MissingReg)?.clone();
                put(&mut d, v)?;
            } else if matches!(w & 0xFF00_0000, 0xB400_0000 | 0xB500_0000) {
                let v = match x.get(&rd).ok_or(WalkErr::MissingReg)? {
                    SymX::Bool(b) => b.clone(),
                    SymX::Int(_) => return Err(WalkErr::Invalid("need predicate result".into())),
                };
                let distance = signed((w >> 5) & 0x7FFFF, 19);
                if distance <= 0 {
                    return Err(WalkErr::Invalid("back edge outside induction".into()));
                }
                let jump = if (w >> 24) == 0xB5 {
                    v
                } else {
                    crate::json::s1("not", &v)
                };
                let taken = bind_call_def(&mut defs, crate::json::s2("and", &guard, &jump), "Bool");
                stack.push((
                    pc + distance as usize,
                    d.clone(),
                    x.clone(),
                    frame,
                    calls.clone(),
                    taken,
                ));
                guard = bind_call_def(&mut defs, format!("(and {guard} (not {jump}))"), "Bool");
            } else if matches!(op_ffe0, 0x1E6E_1000 | 0x1E7E_1000) {
                let unit = if (w & (1 << 20)) != 0 {
                    -1.0f64
                } else {
                    1.0f64
                };
                put(&mut d, fp_literal(unit.to_bits()))?;
            } else if op_e0fc == 0x1E60_2800 {
                let a = d.get(&rn).ok_or(WalkErr::MissingReg)?;
                let b = d.get(&rm).ok_or(WalkErr::MissingReg)?;
                let sum = bind_call_def(&mut defs, format!("(fp.add RNE {a} {b})"), FP);
                put(&mut d, sum)?;
                if rd == 0
                    && pc + 3 <= words.len()
                    && words[pc + 1] == 0x6F00_E401
                    && words[pc + 2] == 0x1E61_680A
                {
                    if !(frame && saved.contains(&10)) {
                        return Err(WalkErr::Invalid("unsaved clamp result".into()));
                    }
                    d.insert(1, ZERO.into());
                    let a0 = d.get(&0).ok_or(WalkErr::MissingReg)?;
                    let clamped = bind_call_def(
                        &mut defs,
                        format!("(ite (or (fp.isNaN {a0}) (fp.isNegative {a0})) {ZERO} {a0})"),
                        FP,
                    );
                    d.insert(10, clamped);
                    visited.insert(pc + 1);
                    visited.insert(pc + 2);
                    pc += 2;
                }
            } else if matches!(w & 0xFF80_0000, 0xD280_0000 | 0xF280_0000) {
                if rd > 17 {
                    return Err(WalkErr::Invalid("reserved register".into()));
                }
                let shift = ((w >> 21) & 3) * 16;
                let mut val = (((w >> 5) & 65535) as u64) << shift;
                if (w >> 29) == 7 {
                    let prev = match x.get(&rd).ok_or(WalkErr::MissingReg)? {
                        SymX::Int(v) => *v,
                        SymX::Bool(_) => return Err(WalkErr::Invalid("bad immediate".into())),
                    };
                    val |= prev & !(65535u64 << shift);
                }
                x.insert(rd, SymX::Int(val));
            } else if op_fc00 == 0x9E67_0000 {
                let bits = match x.get(&rn).ok_or(WalkErr::MissingReg)? {
                    SymX::Int(v) => *v,
                    SymX::Bool(_) => {
                        return Err(WalkErr::Invalid(format!(
                            "unsupported caller instruction {w:08x}"
                        )))
                    }
                };
                put(&mut d, fp_literal(bits))?;
            } else if op_e0fc1f == 0x1E60_2000 {
                let a = d.get(&rn).ok_or(WalkErr::MissingReg)?;
                let b = d.get(&rm).ok_or(WalkErr::MissingReg)?;
                less = Some(bind_call_def(
                    &mut defs,
                    crate::json::s2("fp.lt", a, b),
                    "Bool",
                ));
            } else if op_ffe0 == 0x1A9F_57E0 {
                if less.is_none() || rd > 17 {
                    return Err(WalkErr::Invalid("missing comparison".into()));
                }
                x.insert(rd, SymX::Bool(less.clone().unwrap()));
            } else {
                return Err(WalkErr::Invalid(format!(
                    "unsupported caller instruction {w:08x}"
                )));
            }
            pc += 1;
        }
    }

    if visited.len() != words.len() {
        return Err(WalkErr::Invalid("unexplored caller code".into()));
    }
    let called_set = crate::json::bset(
        results
            .iter()
            .flat_map(|(_, _, route)| route.iter().cloned()),
    );
    let expected_set = crate::json::bset(law.leaves.keys().cloned());
    if called_set != expected_set {
        return Err(WalkErr::Invalid("missing call".into()));
    }
    Ok((defs, results))
}

fn walk_concrete(
    law: &CallsContract,
    words: &[u32],
    offset: usize,
    targets: &crate::json::SmallMap<usize, String>,
    concrete: &[u64],
) -> Result<FpEval, WalkErr> {
    let (start, saved, restore, _) = layout(words)?;
    let mut d: crate::json::Regs<f64> = crate::json::Regs::new();
    for (i, &bits) in concrete.iter().enumerate() {
        d.insert(i as u32, f64::from_bits(bits));
    }
    let mut x: crate::json::Regs<ConcX> = crate::json::Regs::new();
    let mut frame = true;
    let mut pc = start;
    let mut less: Option<bool> = None;

    loop {
        if pc >= words.len() {
            return Err(WalkErr::Invalid("missing return or excessive paths".into()));
        }
        let w = words[pc];
        let rd = w & 31;
        let rn = (w >> 5) & 31;
        let rm = (w >> 16) & 31;
        let op_fc00 = w & 0xFFFF_FC00;
        let op_ffe0 = w & 0xFFFF_FFE0;
        let op_e0fc = w & 0xFFE0_FC00;
        let op_e0fc1f = w & 0xFFE0_FC1F;

        let put = |d: &mut crate::json::Regs<f64>, val: f64| -> Result<(), WalkErr> {
            if rd >= 8 && !(frame && saved.contains(&rd)) {
                return Err(WalkErr::Invalid("unsaved FP register".into()));
            }
            d.insert(rd, val);
            Ok(())
        };

        if matches!(w & 0xFC00_0000, 0x9400_0000 | 0x1400_0000) {
            let tail = (w >> 26) == 5;
            if tail == frame {
                return Err(WalkErr::Invalid("call with unbalanced stack".into()));
            }
            let dest_i = offset as i64 + 4 * (pc as i64 + signed(w & 0x3FF_FFFF, 26));
            if dest_i < 0 {
                return Err(WalkErr::Invalid("unverified call destination".into()));
            }
            let name = targets
                .get(&(dest_i as usize))
                .ok_or_else(|| WalkErr::Invalid("unverified call destination".into()))?;
            let spec = &law.leaves[name];
            if tail && spec.abi() != law.abi {
                return Err(WalkErr::Invalid("tail result ABI".into()));
            }
            let mut call_args = Vec::with_capacity(spec.inputs_len());
            for i in 0..spec.inputs_len() {
                call_args.push(FpEval::F64(*d.get(&(i as u32)).ok_or(WalkErr::MissingReg)?));
            }
            let value = law.invoke_concrete(name, &call_args)?;
            d.retain(|k, _| saved.contains(k));
            x.clear();
            less = None;
            match &value {
                FpEval::F64(v) => {
                    d.insert(0, *v);
                }
                FpEval::Bool(b) => {
                    x.insert(0, ConcX::Bool(*b));
                }
            }
            if tail {
                return Ok(value);
            }
        } else if w == RET {
            if frame {
                return Err(WalkErr::Invalid("return with unrestored stack".into()));
            }
            let value = if law.abi == "predicate" {
                match x.get(&0).ok_or(WalkErr::MissingReg)? {
                    ConcX::Bool(b) => FpEval::Bool(*b),
                    ConcX::Int(_) => {
                        return Err(WalkErr::Invalid("invalid result register".into()))
                    }
                }
            } else {
                FpEval::F64(*d.get(&0).ok_or(WalkErr::MissingReg)?)
            };
            return Ok(value);
        } else if w == restore[0] {
            if !frame
                || pc + restore.len() > words.len()
                || words[pc..pc + restore.len()] != *restore
            {
                return Err(WalkErr::Invalid("missing saved register restore".into()));
            }
            frame = false;
            for reg in saved.clone() {
                d.remove(&reg);
            }
            pc += restore.len() - 1;
        } else if op_e0fc == 0x4EA0_1C00 && rn == rm {
            let v = *d.get(&rn).ok_or(WalkErr::MissingReg)?;
            put(&mut d, v)?;
        } else if matches!(w & 0xFF00_0000, 0xB400_0000 | 0xB500_0000) {
            let v = match x.get(&rd).ok_or(WalkErr::MissingReg)? {
                ConcX::Bool(b) => *b,
                ConcX::Int(_) => return Err(WalkErr::Invalid("need predicate result".into())),
            };
            let distance = signed((w >> 5) & 0x7FFFF, 19);
            if distance <= 0 {
                return Err(WalkErr::Invalid("back edge outside induction".into()));
            }
            let jump = if (w >> 24) == 0xB5 { v } else { !v };
            if jump {
                pc = (pc as i64 + distance) as usize;
                continue;
            }
        } else if matches!(op_ffe0, 0x1E6E_1000 | 0x1E7E_1000) {
            let unit = if (w & (1 << 20)) != 0 {
                -1.0f64
            } else {
                1.0f64
            };
            put(&mut d, unit)?;
        } else if op_e0fc == 0x1E60_2800 {
            let a = *d.get(&rn).ok_or(WalkErr::MissingReg)?;
            let b = *d.get(&rm).ok_or(WalkErr::MissingReg)?;
            put(&mut d, a + b)?;
            if rd == 0
                && pc + 3 <= words.len()
                && words[pc + 1] == 0x6F00_E401
                && words[pc + 2] == 0x1E61_680A
            {
                if !(frame && saved.contains(&10)) {
                    return Err(WalkErr::Invalid("unsaved clamp result".into()));
                }
                d.insert(1, 0.0);
                let a0 = *d.get(&0).ok_or(WalkErr::MissingReg)?;
                d.insert(10, if a0.is_nan() || a0 <= 0.0 { 0.0 } else { a0 });
                pc += 2;
            }
        } else if matches!(w & 0xFF80_0000, 0xD280_0000 | 0xF280_0000) {
            if rd > 17 {
                return Err(WalkErr::Invalid("reserved register".into()));
            }
            let shift = ((w >> 21) & 3) * 16;
            let mut val = (((w >> 5) & 65535) as u64) << shift;
            if (w >> 29) == 7 {
                let prev = match x.get(&rd).ok_or(WalkErr::MissingReg)? {
                    ConcX::Int(v) => *v,
                    ConcX::Bool(_) => return Err(WalkErr::Invalid("bad immediate".into())),
                };
                val |= prev & !(65535u64 << shift);
            }
            x.insert(rd, ConcX::Int(val));
        } else if op_fc00 == 0x9E67_0000 {
            let bits = match x.get(&rn).ok_or(WalkErr::MissingReg)? {
                ConcX::Int(v) => *v,
                ConcX::Bool(_) => {
                    return Err(WalkErr::Invalid(format!(
                        "unsupported caller instruction {w:08x}"
                    )))
                }
            };
            put(&mut d, f64::from_bits(bits))?;
        } else if op_e0fc1f == 0x1E60_2000 {
            let a = *d.get(&rn).ok_or(WalkErr::MissingReg)?;
            let b = *d.get(&rm).ok_or(WalkErr::MissingReg)?;
            less = Some(a < b);
        } else if op_ffe0 == 0x1A9F_57E0 {
            if less.is_none() || rd > 17 {
                return Err(WalkErr::Invalid("missing comparison".into()));
            }
            x.insert(rd, ConcX::Bool(less.unwrap()));
        } else {
            return Err(WalkErr::Invalid(format!(
                "unsupported caller instruction {w:08x}"
            )));
        }
        pc += 1;
    }
}

fn solve_calls(
    law: &CallsContract,
    defs: &[String],
    obligations: &[(String, String, String)],
) -> Result<(Option<String>, String), String> {
    let mut q = String::from("(set-option :timeout 6500)\n(get-info :version)\n");
    for i in 0..law.inputs.len() {
        q.push_str(&format!("(declare-const a{i} {FP})\n"));
    }
    for (name, spec) in &law.leaves {
        let domains = vec![FP; spec.inputs_len()].join(" ");
        let range = if spec.abi() == "registers" {
            FP
        } else {
            "Bool"
        };
        q.push_str(&format!("(declare-fun call_{name} ({domains}) {range})\n"));
    }
    for d in defs {
        q.push_str(d);
        q.push('\n');
    }
    for (_, guard, goal) in obligations {
        q.push_str(&format!(
            "(push)\n(assert (and {guard} (not {goal})))\n(check-sat)\n(pop)\n"
        ));
    }
    let lines = run_z3(&q)?;
    let ver = parse_z3_info_version(
        lines
            .first()
            .ok_or_else(|| "missing z3 version".to_string())?,
    );
    let answers = &lines[1..];
    if answers.len() != obligations.len() {
        return Err("incomplete calls solver response".into());
    }
    for ((label, _, _), ans) in obligations.iter().zip(answers.iter()) {
        match ans.trim() {
            "unsat" => {}
            "sat" => return Ok((Some(label.clone()), ver)),
            _ => return Err(format!("inconclusive loop {label}")),
        }
    }
    Ok((None, ver))
}

fn bind(
    law: &CallsContract,
    image: &[u8],
) -> Result<(crate::json::SmallMap<usize, String>, usize), String> {
    let mut targets: crate::json::SmallMap<usize, String> = crate::json::SmallMap::new();
    let mut child_stack = 0usize;
    for (name, spec) in &law.leaves {
        let (off, data, constants) = extract_function(image, spec.machine(), true, 256)?;
        if targets.contains_key(&off) {
            return Err("aliasing linked routines".into());
        }
        let words = instructions(&data)?;
        match spec {
            LeafSpec::Calls(sub) => {
                let (_, _, _, _, _, peak, _) = prove(sub, image)?;
                child_stack = child_stack.max(peak);
            }
            LeafSpec::Fp(fp_spec) => {
                let tr = translate_fp(&words, fp_spec, image, off, &constants)?;
                let (verdicts, _) = query_fp(fp_spec, &tr, None)?;
                if verdicts != vec!["unsat"] {
                    return Err(format!("linked function differs: {name}"));
                }
            }
        }
        targets.insert(off, name.clone());
    }
    Ok((targets, child_stack))
}

type ProveResult = (
    usize,
    Vec<u8>,
    Vec<u32>,
    crate::json::SmallMap<usize, String>,
    Vec<(String, SymVal, Vec<String>)>,
    usize,
    String,
);

fn prove(law: &CallsContract, image: &[u8]) -> Result<ProveResult, String> {
    let (targets, child_stack) = bind(law, image)?;
    let (off, body, _) = extract_function(image, &law.machine, false, 256)?;
    let words = instructions(&body)?;
    let (defs, paths) = walk_symbolic(law, &words, off, &targets).map_err(|e| match e {
        WalkErr::MissingReg => "undefined caller register".to_string(),
        WalkErr::Invalid(msg) => msg,
    })?;
    let all_guards = if paths.len() == 1 {
        paths[0].0.clone()
    } else {
        format!(
            "(or {})",
            paths
                .iter()
                .map(|(p, _, _)| p.as_str())
                .collect::<Vec<_>>()
                .join(" ")
        )
    };
    let mut obligations = vec![("total".to_string(), "true".to_string(), all_guards)];
    for (guard, val, _) in &paths {
        obligations.push((
            "result".to_string(),
            guard.clone(),
            format!("(= {} {})", val.smt(), law.expected),
        ));
    }
    let (err, solver_ver) = solve_calls(law, &defs, &obligations)?;
    if let Some(failed) = err {
        return Err(format!("composed result differs {failed}"));
    }
    let (_, _, _, frame_bytes) = layout(&words)?;
    Ok((
        off,
        body,
        words,
        targets,
        paths,
        frame_bytes + child_stack,
        solver_ver,
    ))
}

pub fn verify(spec_path: &Path, trace_path: &Path, binary_path: &Path) -> Result<Json, String> {
    let raw_spec =
        fs::read(spec_path).map_err(|e| format!("cannot read {}: {e}", spec_path.display()))?;
    let source =
        std::str::from_utf8(&raw_spec).map_err(|_| "invalid UTF-8 in law file".to_string())?;
    let folder = spec_path.parent().unwrap_or_else(|| Path::new("."));
    let mut law = CallsContract::parse(source, folder)?;

    let raw_trace = fs::read(trace_path)
        .map_err(|e| format!("cannot read trace {}: {e}", trace_path.display()))?;
    let trace_str =
        std::str::from_utf8(&raw_trace).map_err(|_| "invalid UTF-8 in trace".to_string())?;
    let trace_doc = json::parse_strict(trace_str)?;
    let rows = law.replay(&trace_doc)?;

    let image = fs::read(binary_path)
        .map_err(|e| format!("cannot read binary {}: {e}", binary_path.display()))?;
    let (off, body, words, targets, paths, peak, solver_ver) = prove(&law, &image)?;
    let (_, _, _, stack_bytes) = layout(&words)?;

    // Corrupt the frame save. A valid control must fail before dispatch.
    let mut altered = words.clone();
    altered[0] ^= 1 << 15;
    match walk_symbolic(&law, &altered, off, &targets) {
        Err(WalkErr::Invalid(ref msg)) if msg == "invalid stack frame" => {}
        Err(WalkErr::Invalid(_)) | Err(WalkErr::MissingReg) => {
            return Err("wrong frame rejection".into())
        }
        Ok(_) => return Err("corrupt frame accepted".into()),
    }

    let exe_bytes = std::env::current_exe()
        .and_then(fs::read)
        .unwrap_or_default();
    let exe_hash = sha256_hex(&exe_bytes);

    // Substitute a different live argument in the first vector move.
    for (i, &w) in words.iter().enumerate() {
        if (w & 0xFFE0_FC00) != 0x4EA0_1C00 {
            continue;
        }
        let mut bad = words.clone();
        bad[i] ^= (1 << 5) | (1 << 16);
        let (bad_defs, changed) = match walk_symbolic(&law, &bad, off, &targets) {
            Ok(res) => res,
            Err(WalkErr::MissingReg) => continue,
            Err(WalkErr::Invalid(e)) => return Err(e),
        };
        let mut_obs: Vec<(String, String, String)> = changed
            .iter()
            .map(|(g, v, _)| {
                (
                    "result".to_string(),
                    g.clone(),
                    format!("(= {} {})", v.smt(), law.expected),
                )
            })
            .collect();
        let (has_diff, _) = solve_calls(&law, &bad_defs, &mut_obs)?;
        if has_diff.is_none() {
            continue;
        }
        let mut found_witness: Option<&Vec<u64>> = None;
        let mut missing_reg = false;
        for args in &law.cases {
            let actual = match walk_concrete(&law, &bad, off, &targets, args) {
                Ok(v) => v,
                Err(WalkErr::MissingReg) => {
                    missing_reg = true;
                    break;
                }
                Err(WalkErr::Invalid(e)) => return Err(e),
            };
            let fargs: Vec<f64> = args.iter().map(|&b| f64::from_bits(b)).collect();
            let expected = law.eval_concrete(&fargs)?;
            let diff = match (actual, expected) {
                (FpEval::Bool(a), FpEval::Bool(e)) => a != e,
                (FpEval::F64(a), FpEval::F64(e)) => {
                    a.to_bits() != e.to_bits() && !(a.is_nan() && e.is_nan())
                }
                _ => true,
            };
            if diff {
                found_witness = Some(args);
                break;
            }
        }
        if missing_reg {
            continue;
        }
        let Some(witness_args) = found_witness else {
            continue;
        };

        let mut cex_map = BTreeMap::new();
        for (k, &v) in law.inputs.iter().zip(witness_args.iter()) {
            cex_map.insert(k.clone(), Json::Str(format!("{v:016x}")));
        }
        let mut mut_obj = BTreeMap::new();
        mut_obj.insert("after".into(), Json::Str(format!("{:08x}", bad[i])));
        mut_obj.insert("before".into(), Json::Str(format!("{w:08x}")));
        mut_obj.insert("counterexample".into(), Json::Obj(cex_map));
        mut_obj.insert("offset".into(), Json::Num((i * 4) as f64));

        let mut mem_obj = BTreeMap::new();
        mem_obj.insert("after".into(), Json::Str(format!("{:08x}", altered[0])));
        mem_obj.insert("before".into(), Json::Str(format!("{:08x}", words[0])));
        mem_obj.insert("offset".into(), Json::Num(0.0));
        mem_obj.insert("reason".into(), Json::Str("invalid stack frame".into()));

        let routes_json: Vec<Json> = paths
            .iter()
            .map(|(_, _, r)| Json::Arr(r.iter().map(|s| Json::Str(s.clone())).collect()))
            .collect();
        let mut links_obj = BTreeMap::new();
        for (k, spec) in &law.leaves {
            links_obj.insert(spec.machine().to_string(), Json::Str(law.hashes[k].clone()));
        }

        let mut m = BTreeMap::new();
        m.insert("abi".into(), Json::Str("calls".into()));
        m.insert("calls_checker".into(), Json::Str(exe_hash.clone()));
        m.insert("checker".into(), Json::Str(exe_hash.clone()));
        m.insert("code".into(), Json::Str(sha256_hex(&body)));
        m.insert("floating".into(), Json::Str(exe_hash.clone()));
        m.insert("image".into(), Json::Str(sha256_hex(&image)));
        m.insert("instructions".into(), Json::Num(words.len() as f64));
        m.insert("links".into(), Json::Obj(links_obj));
        m.insert("memory_control".into(), Json::Obj(mem_obj));
        m.insert("mutation".into(), Json::Obj(mut_obj));
        m.insert("offset".into(), Json::Num(off as f64));
        m.insert(
            "padding".into(),
            Json::Num((body.len() - 4 * words.len()) as f64),
        );
        m.insert("paths".into(), Json::Num(paths.len() as f64));
        m.insert("paths_checker".into(), Json::Str(exe_hash.clone()));
        m.insert("result".into(), Json::Str(law.abi.clone()));
        m.insert("routes".into(), Json::Arr(routes_json));
        m.insert("stack_bound".into(), Json::Num(peak as f64));
        m.insert("stack_bytes".into(), Json::Num(stack_bytes as f64));
        m.insert("symbol".into(), Json::Str(law.machine.clone()));
        m.insert("target".into(), Json::Str("arm64-macos".into()));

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
        out.insert("machine".into(), Json::Obj(m));
        out.insert("obligations".into(), Json::Arr(obligations));
        out.insert("rows".into(), Json::Num(rows as f64));
        out.insert("solver".into(), Json::Str(solver_ver));
        out.insert("source".into(), Json::Str(sha256_hex(&raw_spec)));
        out.insert("trace".into(), Json::Str(sha256_hex(&raw_trace)));
        out.insert("version".into(), Json::Num(1.0));
        return Ok(Json::Obj(out));
    }

    Err("missing broken call witness".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn scratch_dir(tag: &str) -> std::path::PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("law_calls_test_{tag}_{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn rejects_cyclic_links() {
        let root = scratch_dir("cycle");
        let cycle = "law Self\nmachine arm64-macos self\nabi calls registers\nlink self\n";
        fs::write(root.join("self.law"), cycle).unwrap();
        let err = CallsContract::parse(cycle, &root).err().unwrap();
        assert!(err.contains("cyclic"), "{err}");
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn validates_dispatch_frame_and_rejects_corruptions() {
        let root = scratch_dir("dispatch");
        fs::write(
            root.join("add.law"),
            r#"law Add
machine arm64-macos add
abi f64 registers
input a: f64
input b: f64
output c: f64 = a + b
check sum = machine_matches_outputs
reject sum: instruction
cover ieee"#,
        )
        .unwrap();
        let caller = CallsContract::parse(
            r#"law Caller
machine arm64-macos wrapper
abi calls registers
link add
input x: f64
input y: f64
output z: f64 = add(x, y)
check total = machine_matches_outputs
reject total: instruction
cover ieee"#,
            &root,
        )
        .unwrap();
        let body: Vec<u32> = vec![
            0x6DBE23E9, 0xA9017BFD, 0x910043FD, 0x94000005, 0xA9417BFD, 0x6CC223E9, 0xD65F03C0,
        ];
        let mut targets = crate::json::SmallMap::new();
        targets.insert(32usize, "add".to_string());
        let (defs, res) = walk_symbolic(&caller, &body, 0, &targets).unwrap();
        assert_eq!(res.len(), 1);
        assert_eq!(res[0].2, vec!["add"]);
        let (err, _) = solve_calls(
            &caller,
            &defs,
            &[(
                "sum".into(),
                res[0].0.clone(),
                format!("(= {} {})", res[0].1.smt(), caller.expected),
            )],
        )
        .unwrap();
        assert!(err.is_none(), "{err:?}");

        for (i, want) in [(0usize, "stack frame"), (3, "destination"), (5, "restore")] {
            let mut bad = body.clone();
            bad[i] ^= 1;
            let e = match walk_symbolic(&caller, &bad, 0, &targets) {
                Err(WalkErr::Invalid(m)) => m,
                other => panic!("expected Invalid({want}), got {:?}", other.err()),
            };
            assert!(e.contains(want), "expected {want}, got {e}");
        }
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn evaluates_conditional_failure_and_rejects_bad_types() {
        let root = scratch_dir("cond");
        fs::write(
            root.join("ok.law"),
            r#"law Positive
machine arm64-macos positive_arg
abi f64 predicate
input a: f64
output pass_: bool = a > 0.0
check pass_ = machine_matches_outputs
reject pass_: instruction
cover ieee"#,
        )
        .unwrap();
        let spec = r#"law Valid
machine arm64-macos valid
abi calls registers
link ok
input x: f64
output value: f64 = x if ok(x) else invalid()
check valid = machine_matches_outputs
reject valid: instruction
cover ieee"#;
        let c = CallsContract::parse(spec, &root).unwrap();
        match c.eval_concrete(&[1.0]).unwrap() {
            FpEval::F64(v) => assert_eq!(v, 1.0),
            _ => panic!("expected f64"),
        }
        match c.eval_concrete(&[0.0]).unwrap() {
            FpEval::F64(v) => assert!(v.is_nan()),
            _ => panic!("expected nan"),
        }
        assert!(CallsContract::parse(&spec.replace("x if ok(x)", "ok(x) if x"), &root).is_err());
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn evaluates_predicate_positive_clamp_and_nested_calls() {
        let root = scratch_dir("nested");
        fs::write(
            root.join("add.law"),
            r#"law Add
machine arm64-macos add
abi f64 registers
input a: f64
input b: f64
output c: f64 = a + b
check sum = machine_matches_outputs
reject sum: instruction
cover ieee"#,
        )
        .unwrap();
        fs::write(
            root.join("clamped.law"),
            r#"law Clamped
machine arm64-macos clamped
abi calls registers
link add
input x: f64
input y: f64
output z: f64 = positive(add(x, y) + 1.0)
check clamped = machine_matches_outputs
reject clamped: instruction
cover ieee"#,
        )
        .unwrap();
        let pred_spec = r#"law Ordered
machine arm64-macos ordered
abi calls predicate
link clamped
input x: f64
input y: f64
output ok: bool = clamped(x, y) < 10.0 and x < y
check ordered = machine_matches_outputs
reject ordered: instruction
cover ieee"#;
        let p = CallsContract::parse(pred_spec, &root).unwrap();
        match p.eval_concrete(&[1.0, 2.0]).unwrap() {
            FpEval::Bool(b) => assert!(b),
            _ => panic!("expected bool"),
        }
        match p.eval_concrete(&[-5.0, -4.0]).unwrap() {
            FpEval::Bool(b) => assert!(b),
            _ => panic!("expected bool"),
        }
        match p.eval_concrete(&[5.0, 6.0]).unwrap() {
            FpEval::Bool(b) => assert!(!b),
            _ => panic!("expected bool"),
        }
        let _ = fs::remove_dir_all(&root);
    }
}
