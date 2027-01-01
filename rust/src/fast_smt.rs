//! Sound pure-Rust exact-rational interval & witness prover for Law v2.
//!
//! Discharges single-variable and conjunctive bound obligations (satisfiability,
//! concrete `reject` falsification, and `child => parent` monotonic inclusion
//! including verified counterexamples) in microseconds with exact `i128`
//! rational arithmetic and ZERO false positives.
//! Any multi-variable, disjunctive (`or`), or arithmetic formula returns
//! `None` so the caller falls back to Z3 for complete solving.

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

    pub fn midpoint(self, other: Rat) -> Option<Rat> {
        let sum = self.add(other)?;
        Rat::new(sum.num, sum.den.checked_mul(2)?)
    }

    /// Format as a decimal or SMT-style rational string for counterexamples.
    pub fn to_smt_value(self) -> String {
        if self.den == 1 {
            return format!("{}.0", self.num);
        }
        // Check if denominator is 2^a * 5^b (terminating decimal)
        let mut d = self.den;
        let mut twos = 0u32;
        let mut fives = 0u32;
        while d % 2 == 0 {
            d /= 2;
            twos += 1;
        }
        while d % 5 == 0 {
            d /= 5;
            fives += 1;
        }
        if d == 1 {
            let places = twos.max(fives);
            if places <= 12 {
                let scale = 10i128.pow(places);
                if let Some(scaled) = self.num.checked_mul(scale / self.den) {
                    let neg = scaled < 0;
                    let abs = scaled.unsigned_abs();
                    let s = scale as u128;
                    let whole = abs / s;
                    let frac = abs % s;
                    let frac_str = format!("{:0width$}", frac, width = places as usize);
                    let trimmed = frac_str.trim_end_matches('0');
                    let frac_out = if trimmed.is_empty() { "0" } else { trimmed };
                    return if neg {
                        format!("(- {whole}.{frac_out})")
                    } else {
                        format!("{whole}.{frac_out}")
                    };
                }
            }
        }
        if self.num < 0 {
            format!("(/ (- {}.0) {}.0)", self.num.unsigned_abs(), self.den)
        } else {
            format!("(/ {}.0 {}.0)", self.num, self.den)
        }
    }

    /// Convert to a `Scalar::Num` when representable as a finite decimal (for self-verification).
    pub fn to_scalar(self) -> Option<Scalar> {
        let mut d = self.den;
        let mut twos = 0u32;
        let mut fives = 0u32;
        while d % 2 == 0 {
            d /= 2;
            twos += 1;
        }
        while d % 5 == 0 {
            d /= 5;
            fives += 1;
        }
        if d != 1 {
            return None;
        }
        let places = twos.max(fives);
        if places > 18 {
            return None;
        }
        let scale = 10i128.checked_pow(places)?;
        let scaled = self.num.checked_mul(scale / self.den)?;
        let neg = scaled < 0;
        let abs = scaled.unsigned_abs();
        let s = scale as u128;
        let raw = if places == 0 {
            format!("{}{}", if neg { "-" } else { "" }, abs)
        } else {
            let whole = abs / s;
            let frac = abs % s;
            let frac_str = format!("{:0width$}", frac, width = places as usize);
            let trimmed = frac_str.trim_end_matches('0');
            if trimmed.is_empty() {
                format!("{}{whole}", if neg { "-" } else { "" })
            } else {
                format!("{}{whole}.{trimmed}", if neg { "-" } else { "" })
            }
        };
        let f: f64 = raw.parse().ok()?;
        Some(Scalar::Num(f, raw))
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

    /// Pick a concrete `ExactVal` inside `self` (for building full counterexample assignments).
    fn pick_sample(&self) -> Option<ExactVal> {
        match self {
            Domain::Num { lo, hi, neq } => {
                if !self_num_nonempty(*lo, *hi, neq)? {
                    return None;
                }
                let one = Rat { num: 1, den: 1 };
                let zero = Rat { num: 0, den: 1 };
                match (*lo, *hi) {
                    (Some((lv, linc)), Some((hv, hinc))) => {
                        if linc && !neq.contains(&lv) {
                            return Some(ExactVal::Num(lv));
                        }
                        if hinc && !neq.contains(&hv) {
                            return Some(ExactVal::Num(hv));
                        }
                        let a = lv;
                        let mut b = hv;
                        for _ in 0..64 {
                            let m = a.midpoint(b)?;
                            if !neq.contains(&m) {
                                return Some(ExactVal::Num(m));
                            }
                            b = m;
                            if a.cmp_exact(b) == Some(Ordering::Equal) {
                                break;
                            }
                        }
                        None
                    }
                    (Some((lv, linc)), None) => {
                        let mut cand = if linc { lv } else { lv.add(one)? };
                        for _ in 0..64 {
                            if !neq.contains(&cand) {
                                return Some(ExactVal::Num(cand));
                            }
                            cand = cand.add(one)?;
                        }
                        None
                    }
                    (None, Some((hv, hinc))) => {
                        let mut cand = if hinc { hv } else { hv.sub(one)? };
                        for _ in 0..64 {
                            if !neq.contains(&cand) {
                                return Some(ExactVal::Num(cand));
                            }
                            cand = cand.sub(one)?;
                        }
                        None
                    }
                    (None, None) => {
                        let mut cand = zero;
                        for _ in 0..64 {
                            if !neq.contains(&cand) {
                                return Some(ExactVal::Num(cand));
                            }
                            cand = cand.add(one)?;
                        }
                        None
                    }
                }
            }
            Domain::Bool(Some(b)) => Some(ExactVal::Bool(*b)),
            Domain::Bool(None) => Some(ExactVal::Bool(false)),
            Domain::Str { eq: Some(s), neq } => {
                if neq.iter().any(|x| x == s) {
                    None
                } else {
                    Some(ExactVal::Str(s.clone()))
                }
            }
            Domain::Str { eq: None, neq } => {
                for i in 0..64 {
                    let cand = if i == 0 {
                        String::new()
                    } else {
                        format!("v{i}")
                    };
                    if !neq.iter().any(|x| x == &cand) {
                        return Some(ExactVal::Str(cand));
                    }
                }
                None
            }
        }
    }

    /// Pick a concrete value inside `self` that is strictly OUTSIDE `other`.
    fn pick_witness_outside(&self, other: &Domain) -> Option<ExactVal> {
        let one = Rat { num: 1, den: 1 };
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
                    return None;
                }
                // Violation on lower bound: pick x in child with x < pv (or x == pv when !pinc)
                if let Some((pv, pinc)) = *plo {
                    match *clo {
                        None => {
                            let mut cand = pv.sub(one)?;
                            if let Some((hv, _)) = *chi {
                                if cand.cmp_exact(hv)? != Ordering::Less {
                                    cand = hv.sub(one)?;
                                }
                            }
                            for _ in 0..64 {
                                if point_in_interval(cand, *clo, *chi)? && !cneq.contains(&cand) {
                                    return Some(ExactVal::Num(cand));
                                }
                                cand = cand.sub(one)?;
                            }
                        }
                        Some((cv, cinc)) => match cv.cmp_exact(pv)? {
                            Ordering::Less => {
                                if cinc && !cneq.contains(&cv) {
                                    return Some(ExactVal::Num(cv));
                                }
                                let upper = match *chi {
                                    Some((hv, _)) if hv.cmp_exact(pv)? == Ordering::Less => hv,
                                    _ => pv,
                                };
                                let a = cv;
                                let mut b = upper;
                                for _ in 0..64 {
                                    let m = a.midpoint(b)?;
                                    if !cneq.contains(&m) {
                                        return Some(ExactVal::Num(m));
                                    }
                                    b = m;
                                }
                            }
                            Ordering::Equal if !pinc && cinc && !cneq.contains(&cv) => {
                                return Some(ExactVal::Num(cv));
                            }
                            _ => {}
                        },
                    }
                }
                // Violation on upper bound: pick x in child with x > pv (or x == pv when !pinc)
                if let Some((pv, pinc)) = *phi {
                    match *chi {
                        None => {
                            let mut cand = pv.add(one)?;
                            if let Some((lv, _)) = *clo {
                                if cand.cmp_exact(lv)? != Ordering::Greater {
                                    cand = lv.add(one)?;
                                }
                            }
                            for _ in 0..64 {
                                if point_in_interval(cand, *clo, *chi)? && !cneq.contains(&cand) {
                                    return Some(ExactVal::Num(cand));
                                }
                                cand = cand.add(one)?;
                            }
                        }
                        Some((cv, cinc)) => match cv.cmp_exact(pv)? {
                            Ordering::Greater => {
                                if cinc && !cneq.contains(&cv) {
                                    return Some(ExactVal::Num(cv));
                                }
                                let lower = match *clo {
                                    Some((lv, _)) if lv.cmp_exact(pv)? == Ordering::Greater => lv,
                                    _ => pv,
                                };
                                let mut a = lower;
                                let b = cv;
                                for _ in 0..64 {
                                    let m = a.midpoint(b)?;
                                    if !cneq.contains(&m) {
                                        return Some(ExactVal::Num(m));
                                    }
                                    a = m;
                                }
                            }
                            Ordering::Equal if !pinc && cinc && !cneq.contains(&cv) => {
                                return Some(ExactVal::Num(cv));
                            }
                            _ => {}
                        },
                    }
                }
                // Violation on excluded points in parent
                for &ex in pneq {
                    if point_in_interval(ex, *clo, *chi)? && !cneq.contains(&ex) {
                        return Some(ExactVal::Num(ex));
                    }
                }
                None
            }
            (Domain::Bool(cb), Domain::Bool(Some(pv))) => match *cb {
                None => Some(ExactVal::Bool(!pv)),
                Some(cv) if cv != *pv => Some(ExactVal::Bool(cv)),
                _ => None,
            },
            (Domain::Str { eq: ceq, neq: cneq }, Domain::Str { eq: peq, neq: pneq }) => {
                if let Some(ps) = peq {
                    if let Some(cs) = ceq {
                        if cs != ps && !cneq.contains(cs) {
                            return Some(ExactVal::Str(cs.clone()));
                        }
                    } else {
                        for i in 0..64 {
                            let cand = format!("other_{i}");
                            if &cand != ps && !cneq.contains(&cand) {
                                return Some(ExactVal::Str(cand));
                            }
                        }
                    }
                }
                for ex in pneq {
                    if let Some(cs) = ceq {
                        if cs == ex && !cneq.contains(cs) {
                            return Some(ExactVal::Str(cs.clone()));
                        }
                    } else if !cneq.contains(ex) {
                        return Some(ExactVal::Str(ex.clone()));
                    }
                }
                None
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

/// Outcome of `extract_conjunctive_domains`: valid domains, proved contradiction, or unsupported formula.
enum ExtractOutcome {
    Domains(crate::json::SmallMap<String, Domain>),
    Contradiction,
    Unsupported,
}

/// Extract a conjunctive per-variable domain map if `expr` is strictly a conjunction
/// of `var <op> lit` / `lit <op> var` / `var` / `not var` atoms.
fn extract_conjunctive_domains(
    expr: &Expr,
    vars: &BTreeMap<String, Kind>,
) -> ExtractOutcome {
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
                let Some(&kind) = vars.get(name) else {
                    return ExtractOutcome::Unsupported;
                };
                if kind != Kind::Bool {
                    return ExtractOutcome::Unsupported;
                }
                let dom = domains
                    .entry(name.clone())
                    .or_insert_with(|| Domain::unrestricted(kind));
                match dom.constrain(CmpOp::Eq, &Scalar::Bool(true)) {
                    Some(true) => {}
                    Some(false) => return ExtractOutcome::Contradiction,
                    None => return ExtractOutcome::Unsupported,
                }
            }
            Expr::Not(inner) => match inner.as_ref() {
                Expr::Var(name) => {
                    let Some(&kind) = vars.get(name) else {
                        return ExtractOutcome::Unsupported;
                    };
                    if kind != Kind::Bool {
                        return ExtractOutcome::Unsupported;
                    }
                    let dom = domains
                        .entry(name.clone())
                        .or_insert_with(|| Domain::unrestricted(kind));
                    match dom.constrain(CmpOp::Eq, &Scalar::Bool(false)) {
                        Some(true) => {}
                        Some(false) => return ExtractOutcome::Contradiction,
                        None => return ExtractOutcome::Unsupported,
                    }
                }
                _ => return ExtractOutcome::Unsupported,
            },
            Expr::Cmp(op, l, r) => match (l.as_ref(), r.as_ref()) {
                (Expr::Var(name), Expr::Lit(lit)) => {
                    let Some(&kind) = vars.get(name) else {
                        return ExtractOutcome::Unsupported;
                    };
                    let dom = domains
                        .entry(name.clone())
                        .or_insert_with(|| Domain::unrestricted(kind));
                    match dom.constrain(*op, lit) {
                        Some(true) => {}
                        Some(false) => return ExtractOutcome::Contradiction,
                        None => return ExtractOutcome::Unsupported,
                    }
                }
                (Expr::Lit(lit), Expr::Var(name)) => {
                    let Some(&kind) = vars.get(name) else {
                        return ExtractOutcome::Unsupported;
                    };
                    let dom = domains
                        .entry(name.clone())
                        .or_insert_with(|| Domain::unrestricted(kind));
                    match dom.constrain(flip_cmp(*op), lit) {
                        Some(true) => {}
                        Some(false) => return ExtractOutcome::Contradiction,
                        None => return ExtractOutcome::Unsupported,
                    }
                }
                _ => return ExtractOutcome::Unsupported,
            },
            _ => return ExtractOutcome::Unsupported,
        }
    }
    if domains.is_empty() {
        return ExtractOutcome::Unsupported;
    }
    ExtractOutcome::Domains(domains)
}

/// Returns `Some(true)` iff `expr` is proved satisfiable, `Some(false)` iff proved
/// unsatisfiable, or `None` to defer to Z3.
pub fn prove_satisfiable(expr: &Expr, vars: &BTreeMap<String, Kind>) -> Option<bool> {
    match extract_conjunctive_domains(expr, vars) {
        ExtractOutcome::Contradiction => Some(false),
        ExtractOutcome::Unsupported => None,
        ExtractOutcome::Domains(domains) => {
            for d in domains.values() {
                if !d.is_nonempty()? {
                    return Some(false);
                }
            }
            Some(true)
        }
    }
}

/// Returns `Some(true)` iff `muts` concretely falsifies `expr` (`sat(muts and not expr)`),
/// `Some(false)` iff `muts` still satisfies `expr` (anti-vacuity failure), or `None` to defer to Z3.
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
        ExactVal::Bool(true) => Some(false),
        _ => None,
    }
}

/// Result of pure-Rust monotonic inclusion check `forall vars. child(vars) => parent(vars)`.
#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub enum MonotonicCheck {
    /// Mathematically proved: `child => parent` holds for all values.
    Proved,
    /// Mathematically disproved with a self-verified concrete counterexample in SMT format.
    Counterexample(String),
    /// Unsupported formula shape; caller should defer to Z3.
    Unknown,
}

fn format_exact_smt(val: &ExactVal) -> String {
    match val {
        ExactVal::Num(r) => r.to_smt_value(),
        ExactVal::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        ExactVal::Str(s) => format!("\"{}\"", s.replace('"', "\"\"")),
    }
}

fn exact_to_scalar(val: &ExactVal) -> Option<Scalar> {
    match val {
        ExactVal::Num(r) => r.to_scalar(),
        ExactVal::Bool(b) => Some(Scalar::Bool(*b)),
        ExactVal::Str(s) => Some(Scalar::Str(s.clone())),
    }
}

/// Checks `forall vars. child(vars) => parent(vars)` in exact rational/bool/str logic.
/// Produces a self-verified concrete counterexample when loosened so `--against` never
/// requires Z3 for conjunctive contracts.
pub fn check_monotonic(
    child: &Expr,
    parent: &Expr,
    vars: &BTreeMap<String, Kind>,
    env: &BTreeMap<String, String>,
) -> MonotonicCheck {
    let c_doms = match extract_conjunctive_domains(child, vars) {
        ExtractOutcome::Domains(d) => d,
        ExtractOutcome::Contradiction | ExtractOutcome::Unsupported => {
            return MonotonicCheck::Unknown;
        }
    };
    let p_doms = match extract_conjunctive_domains(parent, vars) {
        ExtractOutcome::Domains(d) => d,
        ExtractOutcome::Contradiction | ExtractOutcome::Unsupported => {
            return MonotonicCheck::Unknown;
        }
    };
    let mut failing_var: Option<(String, ExactVal)> = None;
    for (v, pd) in &p_doms {
        let Some(&kind) = vars.get(v) else {
            return MonotonicCheck::Unknown;
        };
        let fallback_dom = Domain::unrestricted(kind);
        let cd = c_doms.get(v).unwrap_or(&fallback_dom);
        match cd.is_subset_of(pd) {
            Some(true) => {}
            Some(false) => {
                if let Some(w) = cd.pick_witness_outside(pd) {
                    failing_var = Some((v.clone(), w));
                    break;
                }
                return MonotonicCheck::Unknown;
            }
            None => return MonotonicCheck::Unknown,
        }
    }
    let Some((bad_var, bad_val)) = failing_var else {
        return MonotonicCheck::Proved;
    };

    // Build full concrete assignment across all vars and self-verify child(w) == true && parent(w) == false
    let mut witness_vals: BTreeMap<String, ExactVal> = BTreeMap::new();
    let mut witness_scalars: BTreeMap<String, Scalar> = BTreeMap::new();
    for (v, &kind) in vars {
        let val = if v == &bad_var {
            bad_val.clone()
        } else if let Some(cd) = c_doms.get(v) {
            let Some(s) = cd.pick_sample() else {
                return MonotonicCheck::Unknown;
            };
            s
        } else {
            let Some(s) = Domain::unrestricted(kind).pick_sample() else {
                return MonotonicCheck::Unknown;
            };
            s
        };
        let Some(sc) = exact_to_scalar(&val) else {
            return MonotonicCheck::Unknown;
        };
        witness_vals.insert(v.clone(), val);
        witness_scalars.insert(v.clone(), sc);
    }

    if eval_exact(child, &witness_scalars) != Some(ExactVal::Bool(true))
        || eval_exact(parent, &witness_scalars) != Some(ExactVal::Bool(false))
    {
        return MonotonicCheck::Unknown;
    }

    let pairs: Vec<String> = vars
        .keys()
        .filter_map(|v| {
            let sym = env.get(v)?;
            let val = witness_vals.get(v)?;
            Some(format!("({sym} {})", format_exact_smt(val)))
        })
        .collect();
    MonotonicCheck::Counterexample(format!("sat ({})", pairs.join(" ")))
}

/// Convenience wrapper for callers that only need the boolean proved result.
pub fn prove_monotonic_unsat(
    child: &Expr,
    parent: &Expr,
    vars: &BTreeMap<String, Kind>,
) -> Option<bool> {
    let env: BTreeMap<String, String> = vars
        .keys()
        .enumerate()
        .map(|(i, k)| (k.clone(), format!("v_{i}")))
        .collect();
    match check_monotonic(child, parent, vars, &env) {
        MonotonicCheck::Proved => Some(true),
        MonotonicCheck::Counterexample(_) => Some(false),
        MonotonicCheck::Unknown => None,
    }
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
        // Loosening must be disproved with a verified counterexample in pure Rust (zero Z3)
        assert_eq!(prove_monotonic_unsat(&c_loose, &p, &pv), Some(false));
        let env = BTreeMap::from([("r.x".to_string(), "v_0".to_string())]);
        assert_eq!(
            check_monotonic(&c_loose, &p, &pv, &env),
            MonotonicCheck::Counterexample("sat ((v_0 3.0))".into())
        );
        // Tight reject 2.05 falsifies <= 1.65; non-falsifying reject 1.0 returns Some(false)
        let muts = BTreeMap::from([("r.x".to_string(), Scalar::Num(2.05, "2.05".into()))]);
        assert_eq!(prove_reject_sat(&c_tight, &cv, &muts), Some(true));
        let bad_muts = BTreeMap::from([("r.x".to_string(), Scalar::Num(1.0, "1.0".into()))]);
        assert_eq!(prove_reject_sat(&c_tight, &cv, &bad_muts), Some(false));
    }
}
