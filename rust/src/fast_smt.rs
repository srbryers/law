//! Sound pure-Rust exact-rational interval & witness prover for Law v2.
//!
//! Discharges single-variable and conjunctive bound obligations (satisfiability,
//! concrete `reject` falsification, and `child => parent` monotonic inclusion)
//! in microseconds with exact `i128` rational arithmetic and ZERO false positives.
//! Any multi-variable, disjunctive (`or`), arithmetic, or failing formula returns
//! `None` so the caller falls back to Z3 for complete solving and counterexamples.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::expr::{CmpOp, Expr, Kind, Scalar};

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Rat {
    pub num: i128,
    pub den: i128, // always > 0, reduced by gcd
}

impl Rat {
    pub fn from_decimal(raw: &str) -> Option<Self> {
        let s = raw.trim();
        let (neg, body) = match s.strip_prefix('-') {
            Some(r) => (true, r),
            None => (false, s),
        };
        let (num, den): (i128, i128) = if let Some((ip, fp)) = body.split_once('.') {
            if fp.len() > 18 {
                return None;
            }
            let scale = 10i128.checked_pow(fp.len() as u32)?;
            let combined = format!("{ip}{fp}");
            let n: i128 = combined.parse().ok()?;
            (n, scale)
        } else {
            let n: i128 = body.parse().ok()?;
            (n, 1)
        };
        let signed = if neg { num.checked_neg()? } else { num };
        Self::new(signed, den)
    }

    pub fn new(num: i128, den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        let (n, d) = if den < 0 {
            (num.checked_neg()?, den.checked_neg()?)
        } else {
            (num, den)
        };
        let g = gcd(n.unsigned_abs(), d.unsigned_abs()) as i128;
        Some(Rat {
            num: n / g,
            den: d / g,
        })
    }

    pub fn add(self, other: Rat) -> Option<Rat> {
        let n1 = self.num.checked_mul(other.den)?;
        let n2 = other.num.checked_mul(self.den)?;
        let d = self.den.checked_mul(other.den)?;
        Rat::new(n1.checked_add(n2)?, d)
    }

    pub fn sub(self, other: Rat) -> Option<Rat> {
        let n1 = self.num.checked_mul(other.den)?;
        let n2 = other.num.checked_mul(self.den)?;
        let d = self.den.checked_mul(other.den)?;
        Rat::new(n1.checked_sub(n2)?, d)
    }

    pub fn cmp_exact(self, other: Rat) -> Option<Ordering> {
        let lhs = self.num.checked_mul(other.den)?;
        let rhs = other.num.checked_mul(self.den)?;
        Some(lhs.cmp(&rhs))
    }
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
enum Domain {
    /// Exact rational interval: optional lower bound (val, inclusive), optional upper bound (val, inclusive),
    /// plus optional excluded points (from `!=`).
    Num {
        lo: Option<(Rat, bool)>,
        hi: Option<(Rat, bool)>,
        neq: Vec<Rat>,
    },
    Bool(Option<bool>), // Some(v) means x == v; None means unrestricted
    Str {
        eq: Option<String>,
        neq: Vec<String>,
    },
}

impl Domain {
    fn unrestricted(kind: Kind) -> Self {
        match kind {
            Kind::Num => Domain::Num {
                lo: None,
                hi: None,
                neq: Vec::new(),
            },
            Kind::Bool => Domain::Bool(None),
            Kind::Str => Domain::Str {
                eq: None,
                neq: Vec::new(),
            },
        }
    }

    /// Tighten this domain with `var <op> scalar`. Returns `Some(true)` if tightened,
    /// `Some(false)` if immediately empty/contradictory, or `None` if unsupported.
    fn constrain(&mut self, op: CmpOp, lit: &Scalar) -> Option<bool> {
        match (self, lit) {
            (Domain::Num { lo, hi, neq }, Scalar::Num(_, raw)) => {
                let c = Rat::from_decimal(raw)?;
                match op {
                    CmpOp::Eq => {
                        *lo = merge_lo(*lo, (c, true))?;
                        *hi = merge_hi(*hi, (c, true))?;
                    }
                    CmpOp::Ge => *lo = merge_lo(*lo, (c, true))?,
                    CmpOp::Gt => *lo = merge_lo(*lo, (c, false))?,
                    CmpOp::Le => *hi = merge_hi(*hi, (c, true))?,
                    CmpOp::Lt => *hi = merge_hi(*hi, (c, false))?,
                    CmpOp::Ne => neq.push(c),
                }
                Some(self_num_nonempty(*lo, *hi, neq)?)
            }
            (Domain::Bool(cur), Scalar::Bool(b)) => {
                let want = match op {
                    CmpOp::Eq => *b,
                    CmpOp::Ne => !*b,
                    _ => return None,
                };
                match *cur {
                    None => {
                        *cur = Some(want);
                        Some(true)
                    }
                    Some(prev) => Some(prev == want),
                }
            }
            (Domain::Str { eq, neq }, Scalar::Str(s)) => match op {
                CmpOp::Eq => {
                    if neq.iter().any(|x| x == s) {
                        return Some(false);
                    }
                    match eq {
                        None => {
                            *eq = Some(s.clone());
                            Some(true)
                        }
                        Some(prev) => Some(prev == s),
                    }
                }
                CmpOp::Ne => {
                    if eq.as_deref() == Some(s.as_str()) {
                        return Some(false);
                    }
                    neq.push(s.clone());
                    Some(true)
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn is_nonempty(&self) -> Option<bool> {
        match self {
            Domain::Num { lo, hi, neq } => self_num_nonempty(*lo, *hi, neq),
            Domain::Bool(_) => Some(true),
            Domain::Str { eq, neq } => Some(match eq {
                Some(s) => !neq.iter().any(|x| x == s),
                None => true,
            }),
        }
    }

    /// Soundly checks whether `self ⊆ other` (i.e. every point in `self` belongs to `other`).
    /// Returns `Some(true)` ONLY when mathematically proved.
    fn is_subset_of(&self, other: &Domain) -> Option<bool> {
        match (self, other) {
            (
                Domain::Num {
                    lo: clo,
                    hi: chi,
                    neq: cneq,
                },
                Domain::Num {
                    lo: plo,
                    hi: phi,
                    neq: pneq,
                },
            ) => {
                if !self_num_nonempty(*clo, *chi, cneq)? {
                    return None; // let Z3 handle vacuous/unsat cases explicitly
                }
                // Check lower bound: child_lo must be >= parent_lo
                if let Some((pv, pinc)) = *plo {
                    match *clo {
                        None => return Some(false),
                        Some((cv, cinc)) => match cv.cmp_exact(pv)? {
                            Ordering::Less => return Some(false),
                            Ordering::Equal if !pinc && cinc => return Some(false),
                            _ => {}
                        },
                    }
                }
                // Check upper bound: child_hi must be <= parent_hi
                if let Some((pv, pinc)) = *phi {
                    match *chi {
                        None => return Some(false),
                        Some((cv, cinc)) => match cv.cmp_exact(pv)? {
                            Ordering::Greater => return Some(false),
                            Ordering::Equal if !pinc && cinc => return Some(false),
                            _ => {}
                        },
                    }
                }
                // Every point excluded by parent must also be outside child
                for &ex in pneq {
                    if point_in_interval(ex, *clo, *chi)? && !cneq.contains(&ex) {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (Domain::Bool(cb), Domain::Bool(pb)) => match pb {
                None => Some(true),
                Some(pv) => Some(*cb == Some(*pv)),
            },
            (Domain::Str { eq: ceq, neq: cneq }, Domain::Str { eq: peq, neq: pneq }) => {
                if let Some(ps) = peq {
                    if ceq.as_deref() != Some(ps.as_str()) {
                        return Some(false);
                    }
                }
                for ex in pneq {
                    if let Some(cs) = ceq {
                        if cs == ex {
                            return Some(false);
                        }
                    } else if !cneq.contains(ex) {
                        return Some(false);
                    }
                }
                Some(true)
            }
            _ => None,
        }
    }
}

fn merge_lo(cur: Option<(Rat, bool)>, next: (Rat, bool)) -> Option<Option<(Rat, bool)>> {
    match cur {
        None => Some(Some(next)),
        Some((cv, cinc)) => match next.0.cmp_exact(cv)? {
            Ordering::Greater => Some(Some(next)),
            Ordering::Less => Some(Some((cv, cinc))),
            Ordering::Equal => Some(Some((cv, cinc && next.1))),
        },
    }
}

fn merge_hi(cur: Option<(Rat, bool)>, next: (Rat, bool)) -> Option<Option<(Rat, bool)>> {
    match cur {
        None => Some(Some(next)),
        Some((cv, cinc)) => match next.0.cmp_exact(cv)? {
            Ordering::Less => Some(Some(next)),
            Ordering::Greater => Some(Some((cv, cinc))),
            Ordering::Equal => Some(Some((cv, cinc && next.1))),
        },
    }
}

fn point_in_interval(x: Rat, lo: Option<(Rat, bool)>, hi: Option<(Rat, bool)>) -> Option<bool> {
    if let Some((lv, linc)) = lo {
        match x.cmp_exact(lv)? {
            Ordering::Less => return Some(false),
            Ordering::Equal if !linc => return Some(false),
            _ => {}
        }
    }
    if let Some((hv, hinc)) = hi {
        match x.cmp_exact(hv)? {
            Ordering::Greater => return Some(false),
            Ordering::Equal if !hinc => return Some(false),
            _ => {}
        }
    }
    Some(true)
}

fn self_num_nonempty(
    lo: Option<(Rat, bool)>,
    hi: Option<(Rat, bool)>,
    neq: &[Rat],
) -> Option<bool> {
    match (lo, hi) {
        (Some((lv, linc)), Some((hv, hinc))) => match lv.cmp_exact(hv)? {
            Ordering::Greater => Some(false),
            Ordering::Equal => {
                if !(linc && hinc) {
                    Some(false)
                } else {
                    Some(!neq.contains(&lv))
                }
            }
            // Any non-degenerate rational interval (lv, hv) contains infinitely many rationals
            Ordering::Less => Some(true),
        },
        _ => Some(true),
    }
}

fn flip_cmp(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::Eq,
        CmpOp::Ne => CmpOp::Ne,
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
    }
}

/// Extract a conjunctive per-variable domain map if `expr` is strictly a conjunction
/// of `var <op> lit` / `lit <op> var` / `var` / `not var` atoms.
fn extract_conjunctive_domains(
    expr: &Expr,
    vars: &BTreeMap<String, Kind>,
) -> Option<crate::json::SmallMap<String, Domain>> {
    let mut domains: crate::json::SmallMap<String, Domain> = crate::json::SmallMap::new();
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            Expr::And(xs) => {
                for x in xs {
                    stack.push(x);
                }
            }
            Expr::Var(name) => {
                let kind = *vars.get(name)?;
                if kind != Kind::Bool {
                    return None;
                }
                let dom = domains
                    .entry(name.clone())
                    .or_insert_with(|| Domain::unrestricted(kind));
                if !dom.constrain(CmpOp::Eq, &Scalar::Bool(true))? {
                    return None;
                }
            }
            Expr::Not(inner) => match inner.as_ref() {
                Expr::Var(name) => {
                    let kind = *vars.get(name)?;
                    if kind != Kind::Bool {
                        return None;
                    }
                    let dom = domains
                        .entry(name.clone())
                        .or_insert_with(|| Domain::unrestricted(kind));
                    if !dom.constrain(CmpOp::Eq, &Scalar::Bool(false))? {
                        return None;
                    }
                }
                _ => return None,
            },
            Expr::Cmp(op, l, r) => match (l.as_ref(), r.as_ref()) {
                (Expr::Var(name), Expr::Lit(lit)) => {
                    let kind = *vars.get(name)?;
                    let dom = domains
                        .entry(name.clone())
                        .or_insert_with(|| Domain::unrestricted(kind));
                    if !dom.constrain(*op, lit)? {
                        return None;
                    }
                }
                (Expr::Lit(lit), Expr::Var(name)) => {
                    let kind = *vars.get(name)?;
                    let dom = domains
                        .entry(name.clone())
                        .or_insert_with(|| Domain::unrestricted(kind));
                    if !dom.constrain(flip_cmp(*op), lit)? {
                        return None;
                    }
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    if domains.is_empty() {
        return None;
    }
    Some(domains)
}

/// Returns `Some(true)` iff `expr` is proved satisfiable in exact rational/bool/str logic.
/// Returns `None` to defer to Z3.
pub fn prove_satisfiable(expr: &Expr, vars: &BTreeMap<String, Kind>) -> Option<bool> {
    let domains = extract_conjunctive_domains(expr, vars)?;
    for d in domains.values() {
        if !d.is_nonempty()? {
            return None;
        }
    }
    Some(true)
}

/// Returns `Some(true)` iff `muts` concretely falsifies `expr` (`sat(muts and not expr)`).
/// Returns `None` to defer to Z3.
pub fn prove_reject_sat(
    expr: &Expr,
    vars: &BTreeMap<String, Kind>,
    muts: &BTreeMap<String, Scalar>,
) -> Option<bool> {
    // Only fast-prove when every variable referenced in `expr` is bound by `muts`
    if vars.keys().any(|k| !muts.contains_key(k)) {
        return None;
    }
    match eval_exact(expr, muts)? {
        ExactVal::Bool(false) => Some(true),
        _ => None, // defer failures to Z3 for consistent error reporting
    }
}

/// Returns `Some(true)` iff `forall vars. child(vars) => parent(vars)` is mathematically proved
/// (`unsat(child and not parent)`). Returns `None` to defer to Z3 (including all counterexamples!).
pub fn prove_monotonic_unsat(
    child: &Expr,
    parent: &Expr,
    vars: &BTreeMap<String, Kind>,
) -> Option<bool> {
    let c_doms = extract_conjunctive_domains(child, vars)?;
    let p_doms = extract_conjunctive_domains(parent, vars)?;
    for (v, pd) in &p_doms {
        let cd = c_doms.get(v)?;
        if !cd.is_subset_of(pd)? {
            return None; // let Z3 confirm and extract a concrete counterexample
        }
    }
    Some(true)
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
enum ExactVal {
    Num(Rat),
    Bool(bool),
    Str(String),
}

fn eval_exact(expr: &Expr, env: &BTreeMap<String, Scalar>) -> Option<ExactVal> {
    match expr {
        Expr::Lit(Scalar::Bool(b)) => Some(ExactVal::Bool(*b)),
        Expr::Lit(Scalar::Str(s)) => Some(ExactVal::Str(s.clone())),
        Expr::Lit(Scalar::Num(_, raw)) => Some(ExactVal::Num(Rat::from_decimal(raw)?)),
        Expr::Var(k) => match env.get(k)? {
            Scalar::Bool(b) => Some(ExactVal::Bool(*b)),
            Scalar::Str(s) => Some(ExactVal::Str(s.clone())),
            Scalar::Num(_, raw) => Some(ExactVal::Num(Rat::from_decimal(raw)?)),
        },
        Expr::Not(e) => match eval_exact(e, env)? {
            ExactVal::Bool(b) => Some(ExactVal::Bool(!b)),
            _ => None,
        },
        Expr::Neg(e) => match eval_exact(e, env)? {
            ExactVal::Num(r) => Some(ExactVal::Num(Rat::new(r.num.checked_neg()?, r.den)?)),
            _ => None,
        },
        Expr::And(xs) => {
            for x in xs {
                if eval_exact(x, env)? == ExactVal::Bool(false) {
                    return Some(ExactVal::Bool(false));
                }
            }
            Some(ExactVal::Bool(true))
        }
        Expr::Or(xs) => {
            for x in xs {
                if eval_exact(x, env)? == ExactVal::Bool(true) {
                    return Some(ExactVal::Bool(true));
                }
            }
            Some(ExactVal::Bool(false))
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => match eval_exact(cond, env)? {
            ExactVal::Bool(true) => eval_exact(then_br, env),
            ExactVal::Bool(false) => eval_exact(else_br, env),
            _ => None,
        },
        Expr::BinArith(op, l, r) => {
            let (ExactVal::Num(a), ExactVal::Num(b)) = (eval_exact(l, env)?, eval_exact(r, env)?)
            else {
                return None;
            };
            let res = match op {
                crate::expr::ArithOp::Add => a.add(b)?,
                crate::expr::ArithOp::Sub => a.sub(b)?,
                crate::expr::ArithOp::Mul => {
                    Rat::new(a.num.checked_mul(b.num)?, a.den.checked_mul(b.den)?)?
                }
                crate::expr::ArithOp::Div => {
                    Rat::new(a.num.checked_mul(b.den)?, a.den.checked_mul(b.num)?)?
                }
            };
            Some(ExactVal::Num(res))
        }
        Expr::Cmp(op, l, r) => match (eval_exact(l, env)?, eval_exact(r, env)?) {
            (ExactVal::Num(a), ExactVal::Num(b)) => {
                let ord = a.cmp_exact(b)?;
                Some(ExactVal::Bool(match op {
                    CmpOp::Eq => ord == Ordering::Equal,
                    CmpOp::Ne => ord != Ordering::Equal,
                    CmpOp::Lt => ord == Ordering::Less,
                    CmpOp::Le => ord != Ordering::Greater,
                    CmpOp::Gt => ord == Ordering::Greater,
                    CmpOp::Ge => ord != Ordering::Less,
                }))
            }
            (ExactVal::Bool(a), ExactVal::Bool(b)) => Some(ExactVal::Bool(match op {
                CmpOp::Eq => a == b,
                CmpOp::Ne => a != b,
                _ => return None,
            })),
            (ExactVal::Str(a), ExactVal::Str(b)) => Some(ExactVal::Bool(match op {
                CmpOp::Eq => a == b,
                CmpOp::Ne => a != b,
                _ => return None,
            })),
            _ => None,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn exact_interval_inclusion_and_rejection() {
        let jsons = BTreeSet::from(["r".to_string()]);
        let files = BTreeSet::new();
        let imgs = BTreeSet::new();
        let unis = BTreeSet::new();
        let (p, pv) =
            crate::expr::parse_and_typecheck("r.x <= 2.5", &jsons, &files, &imgs, &unis).unwrap();
        let (c_tight, cv) =
            crate::expr::parse_and_typecheck("r.x <= 1.65", &jsons, &files, &imgs, &unis).unwrap();
        let (c_loose, _) =
            crate::expr::parse_and_typecheck("r.x <= 3.0", &jsons, &files, &imgs, &unis).unwrap();
        assert_eq!(prove_satisfiable(&c_tight, &cv), Some(true));
        assert_eq!(prove_monotonic_unsat(&c_tight, &p, &pv), Some(true));
        // Loosening must NOT be fast-proved (defers to Z3 for counterexample)
        assert_eq!(prove_monotonic_unsat(&c_loose, &p, &pv), None);
        // Tight reject 2.05 falsifies <= 1.65
        let muts = BTreeMap::from([("r.x".to_string(), Scalar::Num(2.05, "2.05".into()))]);
        assert_eq!(prove_reject_sat(&c_tight, &cv, &muts), Some(true));
    }
}
