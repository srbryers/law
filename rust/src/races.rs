//! First-class async race-condition verification rules (`race <id> on <universe> { ... }`)
//! for Law v2.2.
//!
//! Verifies timing bounds (`min_fallback_ms >= N`, `js_fallback_ms > M`), teardown hooks
//! (`require_cancel_on ["pagehide", "beforeunload"]`), monotonic completion fences
//! (`require_monotonic_fence`, `max_unfenced <= K`), and bridge pairing (`max_unpaired <= K`).
//!
//! Enforces:
//!   - Exact-rational SMT satisfiability & monotonicity via `fast_smt.rs`
//!   - Automatic static synthetic-violation anti-vacuity falsification (`race_self_test`, Axiom A4)
//!   - Live synthetic-injection falsification (`race_reject_live`) against real extracted universes
//!   - Scoped `allow` exemptions that cannot be broadened in child contracts (and wildcard `allow *`
//!     bypass attempts are caught automatically by `race_self_test`)

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::expr::{CmpOp, Expr, Kind, Scalar};
use crate::fast_smt::{self, Rat};
use crate::json::Json;
use crate::universe::{
    BridgeMeta, EntityKey, EntitySig, ExtractedUniverse, ExtractorKind, RaceMeta,
};

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct RaceAllowEntry {
    pub pattern: String,
    pub reason: String,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq)]
pub enum TimingRhs {
    Literal(f64, String), // finite value + exact decimal string
    JsonField(String),    // e.g. "bench.native_p99_ms"
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq)]
pub struct TimingBound {
    pub op: CmpOp, // CmpOp::Ge or CmpOp::Gt
    pub rhs: TimingRhs,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct RaceSpec {
    pub universe: String,
    pub min_fallback_ms: Option<(CmpOp, f64, String)>,
    pub js_fallback_ms: Option<TimingBound>,
    pub require_cancel_on: Vec<String>,
    pub require_monotonic_fence: bool,
    pub max_unfenced: Option<usize>,
    pub max_unpaired: Option<usize>,
    pub allows: Vec<RaceAllowEntry>,
}

impl RaceSpec {
    pub fn is_empty(&self) -> bool {
        self.min_fallback_ms.is_none()
            && self.js_fallback_ms.is_none()
            && self.require_cancel_on.is_empty()
            && !self.require_monotonic_fence
            && self.max_unfenced.is_none()
            && self.max_unpaired.is_none()
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct RaceEvalResult {
    pub universe_name: String,
    pub universe_digest: String,
    pub total_sites: usize,
    pub evaluated_sites: usize,
    pub allowed_count: usize,
    pub timer_fallback_count: usize,
    pub unfenced_count: usize,
    pub unpaired_count: usize,
    pub min_observed_fallback_ms: Option<u64>,
    pub entities: Vec<String>,
    pub allowed_entities: Vec<String>,
}

impl RaceEvalResult {
    pub fn to_json(&self) -> Json {
        let mut obj = BTreeMap::new();
        obj.insert("universe".into(), Json::Str(self.universe_name.clone()));
        obj.insert(
            "universe_digest".into(),
            Json::Str(self.universe_digest.clone()),
        );
        obj.insert("total_sites".into(), Json::Num(self.total_sites as f64));
        obj.insert(
            "evaluated_sites".into(),
            Json::Num(self.evaluated_sites as f64),
        );
        obj.insert("allowed_count".into(), Json::Num(self.allowed_count as f64));
        obj.insert(
            "timer_fallback_count".into(),
            Json::Num(self.timer_fallback_count as f64),
        );
        obj.insert(
            "unfenced_count".into(),
            Json::Num(self.unfenced_count as f64),
        );
        obj.insert(
            "unpaired_count".into(),
            Json::Num(self.unpaired_count as f64),
        );
        obj.insert(
            "min_observed_fallback_ms".into(),
            match self.min_observed_fallback_ms {
                Some(ms) => Json::Num(ms as f64),
                None => Json::Null,
            },
        );
        obj.insert(
            "entities".into(),
            Json::Arr(self.entities.iter().cloned().map(Json::Str).collect()),
        );
        obj.insert(
            "allowed_entities".into(),
            Json::Arr(
                self.allowed_entities
                    .iter()
                    .cloned()
                    .map(Json::Str)
                    .collect(),
            ),
        );
        Json::Obj(obj)
    }
}

// ---------------------------------------------------------------------------
// Exact-rational SMT helpers using `fast_smt.rs`
// ---------------------------------------------------------------------------

fn build_lower_bound_expr(
    var_name: &str,
    op: CmpOp,
    val: f64,
    raw: &str,
) -> (Expr, BTreeMap<String, Kind>) {
    let vars = BTreeMap::from([(var_name.to_string(), Kind::Num)]);
    let expr = Expr::And(vec![
        Expr::Cmp(
            CmpOp::Ge,
            Box::new(Expr::Var(var_name.to_string())),
            Box::new(Expr::Lit(Scalar::Num(0.0, "0".into()))),
        ),
        Expr::Cmp(
            op,
            Box::new(Expr::Var(var_name.to_string())),
            Box::new(Expr::Lit(Scalar::Num(val, raw.to_string()))),
        ),
    ]);
    (expr, vars)
}

fn build_upper_bound_expr(var_name: &str, bound: usize) -> (Expr, BTreeMap<String, Kind>) {
    let vars = BTreeMap::from([(var_name.to_string(), Kind::Num)]);
    let raw = bound.to_string();
    let expr = Expr::And(vec![
        Expr::Cmp(
            CmpOp::Ge,
            Box::new(Expr::Var(var_name.to_string())),
            Box::new(Expr::Lit(Scalar::Num(0.0, "0".into()))),
        ),
        Expr::Cmp(
            CmpOp::Le,
            Box::new(Expr::Var(var_name.to_string())),
            Box::new(Expr::Lit(Scalar::Num(bound as f64, raw))),
        ),
    ]);
    (expr, vars)
}

/// Proves every numeric timing/cap bound in `spec` is satisfiable in exact rational arithmetic.
pub fn prove_race_static_smt(key: &str, spec: &RaceSpec) -> Result<(), String> {
    if spec.is_empty() {
        return Err(format!(
            "race {key}: rule has no active constraints (vacuous race rule rejected)"
        ));
    }
    if let Some((op, val, ref raw)) = spec.min_fallback_ms {
        let (expr, vars) = build_lower_bound_expr("min_fallback_ms", op, val, raw);
        if fast_smt::prove_satisfiable(&expr, &vars) != Some(true) {
            return Err(format!(
                "race {key}: min_fallback_ms bound ({raw}) is unsatisfiable"
            ));
        }
        if let Some(r) = Rat::from_decimal(raw) {
            if r.num < 0 || (op == CmpOp::Ge && r.num == 0) {
                return Err(format!(
                    "race {key}: min_fallback_ms must enforce a strictly positive fallback bound (> 0), got {raw}"
                ));
            }
        }
    }
    if let Some(tb) = &spec.js_fallback_ms {
        if let TimingRhs::Literal(val, ref raw) = tb.rhs {
            let (expr, vars) = build_lower_bound_expr("js_fallback_ms", tb.op, val, raw);
            if fast_smt::prove_satisfiable(&expr, &vars) != Some(true) {
                return Err(format!(
                    "race {key}: js_fallback_ms bound ({raw}) is unsatisfiable"
                ));
            }
            if let Some(r) = Rat::from_decimal(raw) {
                if r.num < 0 || (tb.op == CmpOp::Ge && r.num == 0) {
                    return Err(format!(
                        "race {key}: js_fallback_ms must enforce a positive bound, got {raw}"
                    ));
                }
            }
        }
    }
    if let Some(max_u) = spec.max_unfenced {
        let (expr, vars) = build_upper_bound_expr("max_unfenced", max_u);
        if fast_smt::prove_satisfiable(&expr, &vars) != Some(true) {
            return Err(format!(
                "race {key}: max_unfenced bound ({max_u}) is unsatisfiable"
            ));
        }
    }
    if let Some(max_p) = spec.max_unpaired {
        let (expr, vars) = build_upper_bound_expr("max_unpaired", max_p);
        if fast_smt::prove_satisfiable(&expr, &vars) != Some(true) {
            return Err(format!(
                "race {key}: max_unpaired bound ({max_p}) is unsatisfiable"
            ));
        }
    }
    Ok(())
}

/// Exact-rational SMT monotonicity proof across `extends` / `--against` (Axiom A3).
/// Ensures a child contract can NEVER lower `min_fallback_ms`, raise `max_unfenced`/`max_unpaired`,
/// drop `require_cancel_on` hooks or `require_monotonic_fence`, or broaden `allow` exemptions.
pub fn check_race_monotonicity(
    key: &str,
    parent: &RaceSpec,
    child: &RaceSpec,
    tag: &str,
) -> Result<(), String> {
    if child.universe != parent.universe {
        return Err(format!(
            "{tag}: race {key} cannot change universe ({:?} -> {:?})",
            parent.universe, child.universe
        ));
    }

    // 1. `min_fallback_ms` monotonicity via `fast_smt::prove_monotonic_unsat`
    if let Some((p_op, p_val, ref p_raw)) = parent.min_fallback_ms {
        match &child.min_fallback_ms {
            Some((c_op, c_val, c_raw)) => {
                let (p_expr, vars) = build_lower_bound_expr("min_fallback_ms", p_op, p_val, p_raw);
                let (c_expr, _) = build_lower_bound_expr("min_fallback_ms", *c_op, *c_val, c_raw);
                if fast_smt::prove_monotonic_unsat(&c_expr, &p_expr, &vars) != Some(true) {
                    return Err(format!(
                        "{tag}: race {key} weakened min_fallback_ms ({} {c_raw} does not imply {} {p_raw})",
                        cmp_str(*c_op),
                        cmp_str(p_op)
                    ));
                }
            }
            None => {
                return Err(format!(
                    "{tag}: race {key} dropped inherited min_fallback_ms {} {p_raw}",
                    cmp_str(p_op)
                ));
            }
        }
    }

    // 2. `js_fallback_ms` monotonicity via `fast_smt::prove_monotonic_unsat`
    if let Some(pb) = &parent.js_fallback_ms {
        let Some(cb) = &child.js_fallback_ms else {
            return Err(format!(
                "{tag}: race {key} dropped inherited js_fallback_ms timing bound"
            ));
        };
        match (&pb.rhs, &cb.rhs) {
            (TimingRhs::Literal(pv, praw), TimingRhs::Literal(cv, craw)) => {
                let (p_expr, vars) = build_lower_bound_expr("js_fallback_ms", pb.op, *pv, praw);
                let (c_expr, _) = build_lower_bound_expr("js_fallback_ms", cb.op, *cv, craw);
                if fast_smt::prove_monotonic_unsat(&c_expr, &p_expr, &vars) != Some(true) {
                    return Err(format!(
                        "{tag}: race {key} weakened js_fallback_ms ({} {craw} does not imply {} {praw})",
                        cmp_str(cb.op),
                        cmp_str(pb.op)
                    ));
                }
            }
            (TimingRhs::JsonField(pf), TimingRhs::JsonField(cf)) => {
                if pf != cf {
                    return Err(format!(
                        "{tag}: race {key} changed js_fallback_ms reference field ({pf:?} -> {cf:?})"
                    ));
                }
                if pb.op == CmpOp::Gt && cb.op == CmpOp::Ge {
                    return Err(format!(
                        "{tag}: race {key} weakened js_fallback_ms from '>' to '>=' on {pf}"
                    ));
                }
            }
            _ => {
                return Err(format!(
                    "{tag}: race {key} changed js_fallback_ms RHS kind incompatibly"
                ));
            }
        }
    }

    // 3. `max_unfenced` monotonicity via `fast_smt::prove_monotonic_unsat`
    if let Some(p_max) = parent.max_unfenced {
        match child.max_unfenced {
            Some(c_max) => {
                let (p_expr, vars) = build_upper_bound_expr("max_unfenced", p_max);
                let (c_expr, _) = build_upper_bound_expr("max_unfenced", c_max);
                if fast_smt::prove_monotonic_unsat(&c_expr, &p_expr, &vars) != Some(true) {
                    return Err(format!(
                        "{tag}: race {key} loosened max_unfenced ({c_max} > {p_max})"
                    ));
                }
            }
            None => {
                return Err(format!(
                    "{tag}: race {key} dropped inherited max_unfenced <= {p_max}"
                ));
            }
        }
    }

    // 4. `max_unpaired` monotonicity via `fast_smt::prove_monotonic_unsat`
    if let Some(p_max) = parent.max_unpaired {
        match child.max_unpaired {
            Some(c_max) => {
                let (p_expr, vars) = build_upper_bound_expr("max_unpaired", p_max);
                let (c_expr, _) = build_upper_bound_expr("max_unpaired", c_max);
                if fast_smt::prove_monotonic_unsat(&c_expr, &p_expr, &vars) != Some(true) {
                    return Err(format!(
                        "{tag}: race {key} loosened max_unpaired ({c_max} > {p_max})"
                    ));
                }
            }
            None => {
                return Err(format!(
                    "{tag}: race {key} dropped inherited max_unpaired <= {p_max}"
                ));
            }
        }
    }

    // 5. `require_cancel_on`: child must keep all parent teardown hooks
    let child_hooks: BTreeSet<&str> = child.require_cancel_on.iter().map(String::as_str).collect();
    for ph in &parent.require_cancel_on {
        if !child_hooks.contains(ph.as_str()) {
            return Err(format!(
                "{tag}: race {key} dropped required cancel hook {ph:?}"
            ));
        }
    }

    // 6. `require_monotonic_fence`
    if parent.require_monotonic_fence && !child.require_monotonic_fence {
        return Err(format!(
            "{tag}: race {key} dropped inherited require_monotonic_fence"
        ));
    }

    // 7. `allow`: child cannot add new allow exemptions not authorized in parent
    let parent_allows: BTreeSet<&str> = parent.allows.iter().map(|a| a.pattern.as_str()).collect();
    for ca in &child.allows {
        if !parent_allows.contains(ca.pattern.as_str()) {
            return Err(format!(
                "{tag}: race {key} added new allow exemption {:?} not present in parent",
                ca.pattern
            ));
        }
    }

    Ok(())
}

fn cmp_str(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Ge => ">=",
        CmpOp::Gt => ">",
        CmpOp::Le => "<=",
        CmpOp::Lt => "<",
        CmpOp::Eq => "==",
        CmpOp::Ne => "!=",
    }
}

fn check_lower_bound_rat(observed_ms: u64, op: CmpOp, bound_raw: &str, bound_f64: f64) -> bool {
    let obs_rat = Rat::new(observed_ms as i128, 1);
    let bnd_rat = Rat::from_decimal(bound_raw);
    if let (Some(o), Some(b)) = (obs_rat, bnd_rat) {
        if let Some(ord) = o.cmp_exact(b) {
            return match op {
                CmpOp::Ge => ord != Ordering::Less,
                CmpOp::Gt => ord == Ordering::Greater,
                _ => false,
            };
        }
    }
    match op {
        CmpOp::Ge => (observed_ms as f64) >= bound_f64,
        CmpOp::Gt => (observed_ms as f64) > bound_f64,
        _ => false,
    }
}

fn wildcard_match_str(pat: &str, text: &str) -> bool {
    let p: Vec<char> = pat.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let (mut pi, mut ti) = (0, 0);
    let (mut star, mut match_idx) = (None, 0);
    while ti < t.len() {
        if pi < p.len() && (p[pi] == '?' || p[pi] == t[ti]) {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == '*' {
            star = Some(pi);
            match_idx = ti;
            pi += 1;
        } else if let Some(s) = star {
            pi = s + 1;
            match_idx += 1;
            ti = match_idx;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}

fn entity_is_allowed(key: &EntityKey, allows: &[RaceAllowEntry]) -> bool {
    let cid = key.canonical_id();
    for entry in allows {
        let pat = entry.pattern.as_str();
        if pat == cid
            || pat == key.rel_path
            || wildcard_match_str(pat, &cid)
            || wildcard_match_str(pat, &key.rel_path)
        {
            return true;
        }
    }
    false
}

fn resolve_json_num(docs: &BTreeMap<String, Json>, path: &str) -> Result<(f64, String), String> {
    let mut segs = path.split('.');
    let root = segs
        .next()
        .ok_or_else(|| format!("invalid json field {path:?}"))?;
    let mut cur = docs
        .get(root)
        .ok_or_else(|| format!("missing json artifact {root:?} for {path}"))?;
    for seg in segs {
        cur = cur
            .as_obj()
            .and_then(|m| m.get(seg))
            .ok_or_else(|| format!("missing json field {path}"))?;
    }
    match cur {
        Json::Int(i) => Ok((*i as f64, i.to_string())),
        Json::Num(n) if n.is_finite() => Ok((*n, format!("{n}"))),
        other => Err(format!("{path}: expected numeric value, got {other:?}")),
    }
}

/// Evaluates a `race` contract rule against an extracted `AsyncRaces` or `BridgePairs` universe.
pub fn evaluate_race_rule(
    key: &str,
    spec: &RaceSpec,
    uni: &ExtractedUniverse,
    json_docs: &BTreeMap<String, Json>,
) -> Result<RaceEvalResult, String> {
    let mut violations: Vec<String> = Vec::new();
    let mut evaluated_sites = 0usize;
    let mut allowed_entities = Vec::new();
    let mut entities = Vec::new();
    let mut timer_fallback_count = 0usize;
    let mut unfenced_entities: Vec<String> = Vec::new();
    let mut unpaired_entities: Vec<String> = Vec::new();
    let mut min_observed_fallback_ms: Option<u64> = None;

    let resolved_js_bound: Option<(CmpOp, f64, String)> = match &spec.js_fallback_ms {
        Some(tb) => match &tb.rhs {
            TimingRhs::Literal(v, raw) => Some((tb.op, *v, raw.clone())),
            TimingRhs::JsonField(field) => {
                let (v, raw) = resolve_json_num(json_docs, field)?;
                Some((tb.op, v, raw))
            }
        },
        None => None,
    };

    for (ekey, sig) in &uni.entities {
        let cid = ekey.canonical_id();
        entities.push(cid.clone());
        if entity_is_allowed(ekey, &spec.allows) {
            allowed_entities.push(cid);
            continue;
        }
        evaluated_sites += 1;

        if let Some(rm) = &sig.race {
            if rm.race_kind == "timer_fallback" {
                timer_fallback_count += 1;
                if let Some(ms) = rm.timeout_ms {
                    min_observed_fallback_ms =
                        Some(min_observed_fallback_ms.map_or(ms, |prev| prev.min(ms)));
                }

                if let Some((op, b_val, ref b_raw)) = spec.min_fallback_ms {
                    match rm.timeout_ms {
                        Some(ms) => {
                            if !check_lower_bound_rat(ms, op, b_raw, b_val) {
                                violations.push(format!(
                                    "{cid} (line {}): timer_fallback timeout {}ms violates min_fallback_ms {} {b_raw}ms",
                                    sig.line,
                                    ms,
                                    cmp_str(op)
                                ));
                            }
                        }
                        None => {
                            violations.push(format!(
                                "{cid} (line {}): timer_fallback timeout {:?} cannot be statically proven {} {b_raw}ms",
                                sig.line,
                                rm.timer_expr.as_deref().unwrap_or("<dynamic>"),
                                cmp_str(op)
                            ));
                        }
                    }
                }

                if let Some((op, b_val, ref b_raw)) = resolved_js_bound {
                    match rm.timeout_ms {
                        Some(ms) => {
                            if !check_lower_bound_rat(ms, op, b_raw, b_val) {
                                violations.push(format!(
                                    "{cid} (line {}): timer_fallback timeout {}ms violates js_fallback_ms {} {b_raw}ms",
                                    sig.line,
                                    ms,
                                    cmp_str(op)
                                ));
                            }
                        }
                        None => {
                            violations.push(format!(
                                "{cid} (line {}): timer_fallback timeout cannot be proven {} {b_raw}ms",
                                sig.line,
                                cmp_str(op)
                            ));
                        }
                    }
                }

                if !spec.require_cancel_on.is_empty() {
                    let missing: Vec<&String> = spec
                        .require_cancel_on
                        .iter()
                        .filter(|req| !rm.cancel_hooks.iter().any(|h| h == *req))
                        .collect();
                    if !missing.is_empty() {
                        violations.push(format!(
                            "{cid} (line {}): timer_fallback missing required cancel hook(s) {:?}",
                            sig.line, missing
                        ));
                    }
                }
            }

            if !rm.fenced {
                unfenced_entities.push(format!("{cid} (line {}, {})", sig.line, rm.race_kind));
            }
        } else if let Some(bm) = &sig.bridge {
            if !bm.has_emitter || !bm.has_receiver {
                let side = if bm.has_emitter {
                    "emitter-only"
                } else {
                    "receiver-only"
                };
                unpaired_entities.push(format!("{cid} ({side})"));
            }
            if let Some(ms) = bm.js_timeout_ms {
                timer_fallback_count += 1;
                min_observed_fallback_ms =
                    Some(min_observed_fallback_ms.map_or(ms, |prev| prev.min(ms)));
                if let Some((op, b_val, ref b_raw)) = spec.min_fallback_ms {
                    if !check_lower_bound_rat(ms, op, b_raw, b_val) {
                        violations.push(format!(
                            "{cid}: JS fallback timeout {}ms violates min_fallback_ms {} {b_raw}ms",
                            ms,
                            cmp_str(op)
                        ));
                    }
                }
                if let Some((op, b_val, ref b_raw)) = resolved_js_bound {
                    if !check_lower_bound_rat(ms, op, b_raw, b_val) {
                        violations.push(format!(
                            "{cid}: JS fallback timeout {}ms violates js_fallback_ms {} {b_raw}ms",
                            ms,
                            cmp_str(op)
                        ));
                    }
                }
            }
            if bm.native_async_op && !bm.has_native_fence {
                unfenced_entities.push(format!("{cid} (native async handler unfenced)"));
            }
        }
    }

    let unfenced_count = unfenced_entities.len();
    let unpaired_count = unpaired_entities.len();

    if spec.require_monotonic_fence && unfenced_count > 0 {
        violations.push(format!(
            "require_monotonic_fence violated by {} site(s): {}",
            unfenced_count,
            unfenced_entities.join(", ")
        ));
    }
    if let Some(max_u) = spec.max_unfenced {
        if unfenced_count > max_u {
            violations.push(format!(
                "max_unfenced violated: {unfenced_count} > {max_u} ({})",
                unfenced_entities.join(", ")
            ));
        }
    }
    if let Some(max_p) = spec.max_unpaired {
        if unpaired_count > max_p {
            violations.push(format!(
                "max_unpaired violated: {unpaired_count} > {max_p} ({})",
                unpaired_entities.join(", ")
            ));
        }
    }

    if !violations.is_empty() {
        return Err(format!(
            "race {key} on {} failed ({} violation(s)):\n  - {}",
            spec.universe,
            violations.len(),
            violations.join("\n  - ")
        ));
    }

    Ok(RaceEvalResult {
        universe_name: uni.name.clone(),
        universe_digest: uni.digest.clone(),
        total_sites: uni.entities.len(),
        evaluated_sites,
        allowed_count: allowed_entities.len(),
        timer_fallback_count,
        unfenced_count,
        unpaired_count,
        min_observed_fallback_ms,
        entities,
        allowed_entities,
    })
}

// ---------------------------------------------------------------------------
// Axiom A4: Automatic Anti-Vacuity Falsification (`race_self_test` & `race_reject_live`)
// ---------------------------------------------------------------------------

fn synthetic_bad_timeout(op: CmpOp, bound_val: f64) -> u64 {
    if bound_val > 650.0 {
        650
    } else if op == CmpOp::Gt {
        (bound_val.floor().max(0.0)) as u64
    } else {
        (bound_val.floor().max(1.0) as u64).saturating_sub(1)
    }
}

/// Static automatic anti-vacuity falsification (Axiom A4).
/// Injects synthetic violations in memory (650ms competing timer fallback, missing cancel hooks,
/// unfenced callback, unpaired bridge) and proves that `spec` strictly rejects EVERY active clause.
pub fn run_static_self_test(key: &str, spec: &RaceSpec) -> Result<(), String> {
    let empty_docs = BTreeMap::new();

    // 1. Test `min_fallback_ms` with a synthetic competing fallback timer (e.g. 650ms)
    if let Some((op, val, _)) = spec.min_fallback_ms {
        let bad_ms = synthetic_bad_timeout(op, val);
        let mut ents = BTreeMap::new();
        ents.insert(
            EntityKey {
                rel_path: "__law_synthetic_race_test__.ts".into(),
                symbol: "timer_fallback::synthetic_650ms".into(),
            },
            EntitySig {
                kind: "timer_fallback".into(),
                line: 1,
                variants: vec!["postMessage".into()],
                race: Some(RaceMeta {
                    race_kind: "timer_fallback".into(),
                    timeout_ms: Some(bad_ms),
                    fenced: true,
                    cleanup: true,
                    cancel_hooks: spec.require_cancel_on.clone(),
                    timer_expr: Some(bad_ms.to_string()),
                    side_effects: vec!["postMessage".into()],
                }),
                bridge: None,
                metrics: None,
            },
        );
        let synth_uni = ExtractedUniverse::from_entities(
            spec.universe.clone(),
            ExtractorKind::AsyncRaces,
            ents,
        );
        if evaluate_race_rule(key, spec, &synth_uni, &empty_docs).is_ok() {
            return Err(format!(
                "race_self_test {key} failed: synthetic {bad_ms}ms fallback was NOT rejected (check broad allowlist or vacuous bound)"
            ));
        }
    }

    // 2. Test literal `js_fallback_ms` bound
    if let Some(tb) = &spec.js_fallback_ms {
        if let TimingRhs::Literal(val, _) = tb.rhs {
            let bad_ms = synthetic_bad_timeout(tb.op, val);
            let mut ents = BTreeMap::new();
            ents.insert(
                EntityKey {
                    rel_path: "__law_synthetic_race_test__.ts".into(),
                    symbol: "timer_fallback::synthetic_js_fallback".into(),
                },
                EntitySig {
                    kind: "timer_fallback".into(),
                    line: 1,
                    variants: vec!["postMessage".into()],
                    race: Some(RaceMeta {
                        race_kind: "timer_fallback".into(),
                        timeout_ms: Some(bad_ms),
                        fenced: true,
                        cleanup: true,
                        cancel_hooks: spec.require_cancel_on.clone(),
                        timer_expr: Some(bad_ms.to_string()),
                        side_effects: vec!["postMessage".into()],
                    }),
                    bridge: None,
                    metrics: None,
                },
            );
            let synth_uni = ExtractedUniverse::from_entities(
                spec.universe.clone(),
                ExtractorKind::AsyncRaces,
                ents,
            );
            if evaluate_race_rule(key, spec, &synth_uni, &empty_docs).is_ok() {
                return Err(format!(
                    "race_self_test {key} failed: synthetic {bad_ms}ms js_fallback_ms violation was NOT rejected"
                ));
            }
        }
    }

    // 3. Test `require_cancel_on` with a synthetic timer lacking teardown hooks
    if !spec.require_cancel_on.is_empty() {
        let mut ents = BTreeMap::new();
        ents.insert(
            EntityKey {
                rel_path: "__law_synthetic_race_test__.ts".into(),
                symbol: "timer_fallback::synthetic_no_cancel".into(),
            },
            EntitySig {
                kind: "timer_fallback".into(),
                line: 1,
                variants: vec!["postMessage".into()],
                race: Some(RaceMeta {
                    race_kind: "timer_fallback".into(),
                    timeout_ms: Some(60_000),
                    fenced: true,
                    cleanup: true,
                    cancel_hooks: Vec::new(),
                    timer_expr: Some("60000".into()),
                    side_effects: vec!["postMessage".into()],
                }),
                bridge: None,
                metrics: None,
            },
        );
        let synth_uni = ExtractedUniverse::from_entities(
            spec.universe.clone(),
            ExtractorKind::AsyncRaces,
            ents,
        );
        if evaluate_race_rule(key, spec, &synth_uni, &empty_docs).is_ok() {
            return Err(format!(
                "race_self_test {key} failed: synthetic timer missing cancel hooks {:?} was NOT rejected",
                spec.require_cancel_on
            ));
        }
    }

    // 4. Test `require_monotonic_fence` / `max_unfenced` with synthetic unfenced callback(s)
    if spec.require_monotonic_fence || spec.max_unfenced.is_some() {
        let count = if spec.require_monotonic_fence {
            1
        } else {
            spec.max_unfenced.unwrap_or(0) + 1
        };
        let mut ents = BTreeMap::new();
        for idx in 0..count {
            ents.insert(
                EntityKey {
                    rel_path: "__law_synthetic_race_test__.swift".into(),
                    symbol: format!("unfenced_callback::synthetic_unfenced_{idx}"),
                },
                EntitySig {
                    kind: "unfenced_callback".into(),
                    line: idx + 1,
                    variants: vec!["load".into()],
                    race: Some(RaceMeta {
                        race_kind: "unfenced_callback".into(),
                        timeout_ms: None,
                        fenced: false,
                        cleanup: false,
                        cancel_hooks: Vec::new(),
                        timer_expr: None,
                        side_effects: vec!["load".into()],
                    }),
                    bridge: None,
                    metrics: None,
                },
            );
        }
        let synth_uni = ExtractedUniverse::from_entities(
            spec.universe.clone(),
            ExtractorKind::AsyncRaces,
            ents,
        );
        if evaluate_race_rule(key, spec, &synth_uni, &empty_docs).is_ok() {
            return Err(format!(
                "race_self_test {key} failed: {count} synthetic unfenced callback(s) were NOT rejected"
            ));
        }
    }

    // 5. Test `max_unpaired` with synthetic unpaired bridge channel(s)
    if let Some(max_p) = spec.max_unpaired {
        let count = max_p + 1;
        let mut ents = BTreeMap::new();
        for idx in 0..count {
            let ch = format!("__law_synthetic_orphan_{idx}");
            ents.insert(
                EntityKey {
                    rel_path: "bridge_pair".into(),
                    symbol: ch.clone(),
                },
                EntitySig {
                    kind: "bridge_unpaired_emitter".into(),
                    line: idx + 1,
                    variants: vec!["emitter".into()],
                    race: None,
                    bridge: Some(BridgeMeta {
                        channel: ch,
                        has_emitter: true,
                        has_receiver: false,
                        emitters: vec!["__law_synthetic__.ts:1".into()],
                        receivers: Vec::new(),
                        js_timeout_ms: None,
                        has_native_fence: false,
                        native_async_op: false,
                    }),
                    metrics: None,
                },
            );
        }
        let synth_uni = ExtractedUniverse::from_entities(
            spec.universe.clone(),
            ExtractorKind::BridgePairs,
            ents,
        );
        if evaluate_race_rule(key, spec, &synth_uni, &empty_docs).is_ok() {
            return Err(format!(
                "race_self_test {key} failed: {count} synthetic unpaired bridge(s) were NOT rejected"
            ));
        }
    }

    Ok(())
}

/// Live anti-vacuity falsification: injects a synthetic violation into the REAL extracted
/// universe and proves `evaluate_race_rule` rejects the mutated workspace.
pub fn run_live_injection_falsification(
    key: &str,
    spec: &RaceSpec,
    uni: &ExtractedUniverse,
    json_docs: &BTreeMap<String, Json>,
) -> Result<(), String> {
    let mut mutated = uni.entities.clone();
    if uni.kind == ExtractorKind::BridgePairs {
        let count = spec.max_unpaired.unwrap_or(0) + 1;
        for idx in 0..count {
            let ch = format!("__law_live_synth_orphan_{idx}");
            mutated.insert(
                EntityKey {
                    rel_path: "bridge_pair".into(),
                    symbol: ch.clone(),
                },
                EntitySig {
                    kind: "bridge_unpaired_emitter".into(),
                    line: 1,
                    variants: vec!["emitter".into(), "native_async".into()],
                    race: None,
                    bridge: Some(BridgeMeta {
                        channel: ch,
                        has_emitter: true,
                        has_receiver: false,
                        emitters: vec!["__law_live_synth__.ts:1".into()],
                        receivers: Vec::new(),
                        js_timeout_ms: Some(1),
                        has_native_fence: false,
                        native_async_op: true,
                    }),
                    metrics: None,
                },
            );
        }
    } else {
        let count = spec.max_unfenced.unwrap_or(0) + 1;
        for idx in 0..count {
            mutated.insert(
                EntityKey {
                    rel_path: "__law_live_synth__.ts".into(),
                    symbol: format!("timer_fallback::live_synth_{idx}"),
                },
                EntitySig {
                    kind: "timer_fallback".into(),
                    line: 1,
                    variants: vec!["postMessage".into()],
                    race: Some(RaceMeta {
                        race_kind: "timer_fallback".into(),
                        timeout_ms: Some(1),
                        fenced: false,
                        cleanup: false,
                        cancel_hooks: Vec::new(),
                        timer_expr: Some("1".into()),
                        side_effects: vec!["postMessage".into()],
                    }),
                    bridge: None,
                    metrics: None,
                },
            );
        }
    }
    let mutated_uni = ExtractedUniverse::from_entities(uni.name.clone(), uni.kind, mutated);
    if evaluate_race_rule(key, spec, &mutated_uni, json_docs).is_ok() {
        return Err(format!(
            "race_reject_live {key} failed: injecting synthetic race violation into live universe {:?} still passed",
            uni.name
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Probe helpers for `expr.rs` / `contract.rs`
// ---------------------------------------------------------------------------

pub fn compute_race_probe(
    var: &str,
    universes: &BTreeMap<String, ExtractedUniverse>,
) -> Result<Option<f64>, String> {
    let Some(open) = var.find('(') else {
        return Ok(None);
    };
    if !var.ends_with(')') {
        return Ok(None);
    }
    let fn_name = &var[..open];
    let inner = &var[open + 1..var.len() - 1];
    match fn_name {
        "race_count" => {
            let u = universes
                .get(inner)
                .ok_or_else(|| format!("missing extracted universe {inner:?}"))?;
            let count = u.entities.values().filter(|s| s.race.is_some()).count();
            Ok(Some(count as f64))
        }
        "unfenced_race_count" => {
            let u = universes
                .get(inner)
                .ok_or_else(|| format!("missing extracted universe {inner:?}"))?;
            let count = u
                .entities
                .values()
                .filter(|s| {
                    s.race.as_ref().is_some_and(|r| !r.fenced)
                        || s.bridge
                            .as_ref()
                            .is_some_and(|b| b.native_async_op && !b.has_native_fence)
                })
                .count();
            Ok(Some(count as f64))
        }
        "min_fallback_ms" => {
            let u = universes
                .get(inner)
                .ok_or_else(|| format!("missing extracted universe {inner:?}"))?;
            let mut min_ms: Option<u64> = None;
            for sig in u.entities.values() {
                if let Some(r) = &sig.race {
                    if r.race_kind == "timer_fallback" {
                        if let Some(ms) = r.timeout_ms {
                            min_ms = Some(min_ms.map_or(ms, |p| p.min(ms)));
                        }
                    }
                }
                if let Some(b) = &sig.bridge {
                    if let Some(ms) = b.js_timeout_ms {
                        min_ms = Some(min_ms.map_or(ms, |p| p.min(ms)));
                    }
                }
            }
            let val = min_ms.ok_or_else(|| {
                format!("min_fallback_ms({inner}): no timed fallback found in universe {inner:?}")
            })?;
            Ok(Some(val as f64))
        }
        "bridge_pair_count" => {
            let u = universes
                .get(inner)
                .ok_or_else(|| format!("missing extracted universe {inner:?}"))?;
            let count = u
                .entities
                .values()
                .filter(|s| {
                    s.bridge
                        .as_ref()
                        .is_some_and(|b| b.has_emitter && b.has_receiver)
                })
                .count();
            Ok(Some(count as f64))
        }
        "unpaired_bridge_count" => {
            let u = universes
                .get(inner)
                .ok_or_else(|| format!("missing extracted universe {inner:?}"))?;
            let count = u
                .entities
                .values()
                .filter(|s| {
                    s.bridge
                        .as_ref()
                        .is_some_and(|b| !b.has_emitter || !b.has_receiver)
                })
                .count();
            Ok(Some(count as f64))
        }
        _ => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contract;
    use crate::ratchet;
    use crate::universe::{extract_async_races_from_sources, extract_bridge_pairs_from_sources};
    use std::fs;
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn make_temp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("law_v22_race_{tag}_{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn catches_650ms_fallback_and_passes_4500ms_with_pagehide_cancel() {
        let tmp = make_temp_dir("reload_650_vs_4500");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("ui")).unwrap();

        let contract_path = tmp.join("reload.law");
        fs::write(
            &contract_path,
            r#"law ReloadRaceV1
abi contract

sources ui = "ui/**/*.tsx"
universe ui_races = extract async_races from ui

race reload_fallback on ui_races {
  min_fallback_ms >= 4500
  require_cancel_on ["pagehide", "beforeunload"]
  require_monotonic_fence
  max_unfenced <= 0
}
"#,
        )
        .unwrap();

        // Pre-fix bug: 650ms fallback racing webkit.messageHandlers.appReload.postMessage
        fs::write(
            repo.join("ui/lazy-chunk.tsx"),
            r#"
export function hardReload(freshUrl: string) {
  const timer = window.setTimeout(() => {
    window.location.replace(freshUrl);
  }, 650);
  try {
    (window as any).webkit.messageHandlers.appReload.postMessage({ url: freshUrl });
  } catch {
    window.clearTimeout(timer);
    window.location.replace(freshUrl);
  }
}
"#,
        )
        .unwrap();

        let err = contract::verify(&contract_path, Some(&repo), None, None, false).unwrap_err();
        assert!(
            err.contains("650ms"),
            "expected 650ms violation, got: {err}"
        );
        assert!(
            err.contains("pagehide"),
            "expected missing pagehide hook, got: {err}"
        );

        // Post-fix: 4500ms fallback + pagehide/beforeunload cancel + unloading guard
        fs::write(
            repo.join("ui/lazy-chunk.tsx"),
            r#"
let activeTimer: number | null = null;
let pageUnloadingForReload = false;

function cancelTimers() {
  if (activeTimer !== null) {
    window.clearTimeout(activeTimer);
    activeTimer = null;
  }
}

window.addEventListener('pagehide', () => {
  pageUnloadingForReload = true;
  cancelTimers();
});
window.addEventListener('beforeunload', () => {
  pageUnloadingForReload = true;
  cancelTimers();
});

export function hardReload(freshUrl: string) {
  activeTimer = window.setTimeout(() => {
    if (pageUnloadingForReload) return;
    window.location.replace(freshUrl);
  }, 4_500);
  (window as any).webkit.messageHandlers.appReload.postMessage({ url: freshUrl });
}
"#,
        )
        .unwrap();

        let ok = contract::verify(&contract_path, Some(&repo), None, None, true).unwrap();
        let obj = ok.as_obj().unwrap();
        let races_obj = obj.get("races").unwrap().as_obj().unwrap();
        let rf = races_obj.get("reload_fallback").unwrap().as_obj().unwrap();
        assert_eq!(rf.get("unfenced_count"), Some(&Json::Num(0.0)));
        assert_eq!(rf.get("min_observed_fallback_ms"), Some(&Json::Num(4500.0)));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn resolves_cross_file_named_constants_and_plan_properties() {
        let machine = r#"
export const RELOAD_NATIVE_FALLBACK_MS = 4_500;
export function resolvePlan() {
  return {
    nativeFallbackMs: RELOAD_NATIVE_FALLBACK_MS,
  };
}
"#;
        let lazy = r#"
export function run(plan: any) {
  window.addEventListener('pagehide', () => clearTimeout(t));
  const t = window.setTimeout(() => {
    location.replace('/');
  }, plan.nativeFallbackMs);
  iosReloadHandler.postMessage({ url: '/' });
}
"#;
        let ents =
            extract_async_races_from_sources(&[("ui/machine.ts", machine), ("ui/lazy.tsx", lazy)]);
        let tf = ents
            .values()
            .find(|s| s.kind == "timer_fallback")
            .expect("expected timer_fallback entity");
        let rm = tf.race.as_ref().unwrap();
        assert_eq!(rm.timeout_ms, Some(4500));
        assert!(rm.cancel_hooks.contains(&"pagehide".to_string()));
        assert!(rm.fenced);
    }

    #[test]
    fn catches_unfenced_swift_remove_data_and_passes_monotonic_generation_guard() {
        let tmp = make_temp_dir("swift_remove_data");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("ios")).unwrap();

        let contract_path = tmp.join("swift_race.law");
        fs::write(
            &contract_path,
            r#"law SwiftRaceV1
abi contract

sources ios = "ios/**/*.swift"
universe ios_races = extract async_races from ios

race native_reload_fence on ios_races {
  require_monotonic_fence
  max_unfenced <= 0
}
"#,
        )
        .unwrap();

        // Pre-fix Swift: completion handler loadFresh mutates webView.load without generation fence
        fs::write(
            repo.join("ios/AppWebView.swift"),
            r#"
func handleReload(webView: WKWebView, freshURL: URL) {
    let loadFresh: () -> Void = {
        _ = webView.load(URLRequest(url: freshURL))
    }
    WKWebsiteDataStore.default().removeData(
        ofTypes: safeTypes,
        modifiedSince: Date(timeIntervalSince1970: 0),
        completionHandler: loadFresh
    )
}
"#,
        )
        .unwrap();

        let err = contract::verify(&contract_path, Some(&repo), None, None, false).unwrap_err();
        assert!(
            err.contains("require_monotonic_fence") && err.contains("loadFresh"),
            "expected unfenced loadFresh violation, got: {err}"
        );

        // Post-fix Swift: guarded by nativeReloadGeneration == expectedGeneration
        fs::write(
            repo.join("ios/AppWebView.swift"),
            r#"
func handleReload(webView: WKWebView, freshURL: URL) {
    self.nativeReloadGeneration &+= 1
    let expectedGeneration = self.nativeReloadGeneration
    let loadFresh: () -> Void = { [weak self, weak webView] in
        guard let self, let webView, self.nativeReloadGeneration == expectedGeneration else { return }
        _ = webView.load(URLRequest(url: freshURL))
    }
    WKWebsiteDataStore.default().removeData(
        ofTypes: safeTypes,
        modifiedSince: Date(timeIntervalSince1970: 0),
        completionHandler: loadFresh
    )
}
"#,
        )
        .unwrap();

        let ok = contract::verify(&contract_path, Some(&repo), None, None, false).unwrap();
        let obs = ok
            .as_obj()
            .unwrap()
            .get("obligations")
            .unwrap()
            .as_arr()
            .unwrap();
        assert!(obs
            .iter()
            .any(|v| v.as_str() == Some("race native_reload_fence")));
        assert!(obs
            .iter()
            .any(|v| v.as_str() == Some("race_self_test native_reload_fence")));
        assert!(obs
            .iter()
            .any(|v| v.as_str() == Some("race_reject_live native_reload_fence")));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn catches_uncancelled_react_use_effect_and_passes_cancelled_cleanup() {
        let tmp = make_temp_dir("react_effect");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src")).unwrap();

        let contract_path = tmp.join("effects.law");
        fs::write(
            &contract_path,
            r#"law EffectRaceV1
abi contract

sources ui = "src/**/*.tsx"
universe effect_races = extract async_races from ui

race effect_cleanup on effect_races {
  require_monotonic_fence
  max_unfenced <= 0
}
"#,
        )
        .unwrap();

        // Bad: fetch inside useEffect with no cleanup return or cancellation guard
        fs::write(
            repo.join("src/Panel.tsx"),
            r#"
export function Panel({ id }: { id: string }) {
  useEffect(() => {
    fetch(`/api/${id}`).then(r => r.json()).then(d => setState(d));
  }, [id]);
  return null;
}
"#,
        )
        .unwrap();

        let err = contract::verify(&contract_path, Some(&repo), None, None, false).unwrap_err();
        assert!(
            err.contains("uncancelled_effect"),
            "expected uncancelled_effect error, got: {err}"
        );

        // Fixed: cancelled boolean + cleanup return
        fs::write(
            repo.join("src/Panel.tsx"),
            r#"
export function Panel({ id }: { id: string }) {
  useEffect(() => {
    let cancelled = false;
    fetch(`/api/${id}`).then(r => r.json()).then(d => {
      if (!cancelled) setState(d);
    });
    return () => {
      cancelled = true;
    };
  }, [id]);
  return null;
}
"#,
        )
        .unwrap();

        let ok = contract::verify(&contract_path, Some(&repo), None, None, false).unwrap();
        let races_obj = ok.as_obj().unwrap().get("races").unwrap().as_obj().unwrap();
        assert_eq!(
            races_obj
                .get("effect_cleanup")
                .unwrap()
                .as_obj()
                .unwrap()
                .get("unfenced_count"),
            Some(&Json::Num(0.0))
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn comment_and_string_immunity_while_catching_real_race_after_comment() {
        let safe_with_comments = r#"
// setTimeout(() => location.replace('/'), 100);
/* window.webkit.messageHandlers.appReload.postMessage({}); setTimeout(fn, 100); */
const doc = "setTimeout(() => location.reload(), 100); fetch('/x');";
export function noop() {
  return doc;
}
"#;
        let ents = extract_async_races_from_sources(&[("src/safe.ts", safe_with_comments)]);
        assert!(
            ents.is_empty(),
            "comments and strings must not trigger false positives: {ents:?}"
        );

        let hidden_after_comment = r#"
// Safe comment explaining timer
const msg = "setTimeout(fn, 100)";
export function trigger() {
  // comment right before real bug
  setTimeout(() => location.replace('/'), 100);
  fetch('/reload');
}
"#;
        let ents2 = extract_async_races_from_sources(&[("src/bug.ts", hidden_after_comment)]);
        assert_eq!(ents2.len(), 1);
        let sig = ents2.values().next().unwrap();
        assert_eq!(sig.kind, "timer_fallback");
        assert_eq!(sig.race.as_ref().unwrap().timeout_ms, Some(100));
        assert_eq!(sig.line, 6);
    }

    #[test]
    fn extracts_bridge_pairs_and_flags_orphaned_channels() {
        let ts = r#"
export function sendReload(url: string) {
  const iosReloadHandler = (window as any).webkit?.messageHandlers?.appReload;
  setTimeout(() => location.replace(url), 4500);
  iosReloadHandler.postMessage({ url });
  (window as any).webkit.messageHandlers.ghostChannel.postMessage({ ok: true });
  window.addEventListener('app-push-deeplink', () => {});
}
"#;
        let swift = r#"
func userContentController(_ controller: WKUserContentController, didReceive message: WKScriptMessage) {
    switch message.name {
    case "appReload":
        self.nativeReloadGeneration &+= 1
        let expectedGeneration = self.nativeReloadGeneration
        WKWebsiteDataStore.default().removeData(ofTypes: types, modifiedSince: .distantPast) {
            guard self.nativeReloadGeneration == expectedGeneration else { return }
            webView.load(req)
        }
    default:
        break
    }
}
func sendDeepLink() {
    let js = "window.dispatchEvent(new CustomEvent('app-push-deeplink', { detail: {} }));"
    webView.evaluateJavaScript(js, completionHandler: nil)
}
"#;
        let ents =
            extract_bridge_pairs_from_sources(&[("ui/lazy.tsx", ts), ("ios/WebView.swift", swift)]);

        let reload = ents
            .get(&EntityKey {
                rel_path: "bridge_pair".into(),
                symbol: "appReload".into(),
            })
            .expect("expected bridge_pair::appReload");
        assert_eq!(reload.kind, "bridge_pair");
        let rm = reload.bridge.as_ref().unwrap();
        assert!(rm.has_emitter && rm.has_receiver);
        assert_eq!(rm.js_timeout_ms, Some(4500));
        assert!(rm.native_async_op);
        assert!(rm.has_native_fence);

        let deeplink = ents
            .get(&EntityKey {
                rel_path: "bridge_pair".into(),
                symbol: "app-push-deeplink".into(),
            })
            .expect("expected bridge_pair::app-push-deeplink");
        assert_eq!(deeplink.kind, "bridge_pair");

        let ghost = ents
            .get(&EntityKey {
                rel_path: "bridge_pair".into(),
                symbol: "ghostChannel".into(),
            })
            .expect("expected bridge_pair::ghostChannel");
        assert_eq!(ghost.kind, "bridge_unpaired_emitter");
        assert!(ghost.bridge.as_ref().unwrap().has_emitter);
        assert!(!ghost.bridge.as_ref().unwrap().has_receiver);
    }

    #[test]
    fn against_monotonicity_rejects_lowering_min_fallback_or_raising_max_unfenced() {
        let tmp = make_temp_dir("monotonicity");
        let base_path = tmp.join("base.law");
        let weak_ms_path = tmp.join("weak_ms.law");
        let weak_unf_path = tmp.join("weak_unf.law");
        let drop_hook_path = tmp.join("drop_hook.law");
        let add_allow_path = tmp.join("add_allow.law");
        let stronger_path = tmp.join("stronger.law");

        fs::write(
            &base_path,
            r#"law BaseV1
abi contract

sources ui = "ui/**/*.ts"
universe r = extract async_races from ui

race guard on r {
  min_fallback_ms >= 4500
  require_cancel_on ["pagehide", "beforeunload"]
  require_monotonic_fence
  max_unfenced <= 1
}
"#,
        )
        .unwrap();

        // 1. Weakening min_fallback_ms from 4500 -> 650 MUST FAIL
        fs::write(
            &weak_ms_path,
            r#"law WeakMsV2
abi contract

sources ui = "ui/**/*.ts"
universe r = extract async_races from ui

race guard on r {
  min_fallback_ms >= 650
  require_cancel_on ["pagehide", "beforeunload"]
  require_monotonic_fence
  max_unfenced <= 1
}
"#,
        )
        .unwrap();
        let err1 =
            contract::verify(&weak_ms_path, None, None, Some(&base_path), false).unwrap_err();
        assert!(err1.contains("weakened min_fallback_ms"), "got: {err1}");

        // 2. Raising max_unfenced from 1 -> 2 MUST FAIL
        fs::write(
            &weak_unf_path,
            r#"law WeakUnfV2
abi contract

sources ui = "ui/**/*.ts"
universe r = extract async_races from ui

race guard on r {
  min_fallback_ms >= 4500
  require_cancel_on ["pagehide", "beforeunload"]
  require_monotonic_fence
  max_unfenced <= 2
}
"#,
        )
        .unwrap();
        let err2 =
            contract::verify(&weak_unf_path, None, None, Some(&base_path), false).unwrap_err();
        assert!(err2.contains("loosened max_unfenced"), "got: {err2}");

        // 3. Dropping required cancel hook MUST FAIL
        fs::write(
            &drop_hook_path,
            r#"law DropHookV2
abi contract

sources ui = "ui/**/*.ts"
universe r = extract async_races from ui

race guard on r {
  min_fallback_ms >= 4500
  require_cancel_on ["pagehide"]
  require_monotonic_fence
  max_unfenced <= 1
}
"#,
        )
        .unwrap();
        let err3 =
            contract::verify(&drop_hook_path, None, None, Some(&base_path), false).unwrap_err();
        assert!(err3.contains("beforeunload"), "got: {err3}");

        // 4. Adding a new allow exemption MUST FAIL
        fs::write(
            &add_allow_path,
            r#"law AddAllowV2
abi contract

sources ui = "ui/**/*.ts"
universe r = extract async_races from ui

race guard on r {
  min_fallback_ms >= 4500
  require_cancel_on ["pagehide", "beforeunload"]
  require_monotonic_fence
  max_unfenced <= 1
  allow "ui/bad.ts" reason "try to bypass"
}
"#,
        )
        .unwrap();
        let err4 =
            contract::verify(&add_allow_path, None, None, Some(&base_path), false).unwrap_err();
        assert!(err4.contains("added new allow"), "got: {err4}");

        // 5. Tightening min_fallback_ms 4500 -> 5000 and max_unfenced 1 -> 0 MUST PASS
        fs::write(
            &stronger_path,
            r#"law StrongerV2
abi contract

sources ui = "ui/**/*.ts"
universe r = extract async_races from ui

race guard on r {
  min_fallback_ms >= 5000
  require_cancel_on ["pagehide", "beforeunload"]
  require_monotonic_fence
  max_unfenced <= 0
}
"#,
        )
        .unwrap();
        let ok = contract::verify(&stronger_path, None, None, Some(&base_path), false).unwrap();
        let obs = ok
            .as_obj()
            .unwrap()
            .get("obligations")
            .unwrap()
            .as_arr()
            .unwrap();
        assert!(obs
            .iter()
            .any(|v| v.as_str() == Some("monotonic_race guard (against:BaseV1)")));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn ratchet_auto_tightens_max_unfenced_downward_and_self_verifies() {
        let tmp = make_temp_dir("ratchet_race");
        let repo = tmp.join("repo");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::create_dir_all(&specs).unwrap();

        fs::write(
            repo.join("src/app.tsx"),
            r#"
export function App() {
  useEffect(() => {
    let cancelled = false;
    fetch('/api').then(r => { if (!cancelled) setState(r); });
    return () => { cancelled = true; };
  }, []);
  return null;
}
"#,
        )
        .unwrap();

        let base_law = specs.join("races_v1.law");
        fs::write(
            &base_law,
            r#"law RacesV1
abi contract

sources ui = "src/**/*.tsx"
universe ui_races = extract async_races from ui

race clean_effects on ui_races {
  max_unfenced <= 3
}
"#,
        )
        .unwrap();

        let next_law = specs.join("races_v2.law");
        let report = ratchet::run(&base_law, &next_law, None, Some(&repo), None, false).unwrap();
        assert_eq!(report.next_name, "RacesV2");
        assert_eq!(report.tightened.len(), 1);
        assert_eq!(report.tightened[0].key, "race:clean_effects");
        let emitted = fs::read_to_string(&next_law).unwrap();
        assert!(emitted.contains("extends races_v1.law"));
        assert!(emitted.contains("max_unfenced <= 0"));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn race_self_test_rejects_wildcard_allow_bypass() {
        let tmp = make_temp_dir("self_test_bypass");
        let contract_path = tmp.join("cheater.law");
        fs::write(
            &contract_path,
            r#"law CheaterV1
abi contract

sources ui = "src/**/*.ts"
universe r = extract async_races from ui

race bypassed on r {
  min_fallback_ms >= 4500
  allow "*" reason "trying to hide all violations"
}
"#,
        )
        .unwrap();

        let err = contract::verify(&contract_path, None, None, None, false).unwrap_err();
        assert!(
            err.contains("race_self_test bypassed failed"),
            "wildcard allow must fail anti-vacuity self-test, got: {err}"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn evaluates_all_five_race_and_bridge_probes_and_json_js_fallback_bound() {
        let tmp = make_temp_dir("probes_and_json_bound");
        let repo = tmp.join("repo");
        let arts = tmp.join("arts");
        fs::create_dir_all(repo.join("ui")).unwrap();
        fs::create_dir_all(repo.join("ios")).unwrap();
        fs::create_dir_all(&arts).unwrap();

        fs::write(
            repo.join("ui/reload.tsx"),
            r#"
window.addEventListener('pagehide', () => clearTimeout(timer));
let timer: any = null;
export function trigger() {
  timer = window.setTimeout(() => location.replace('/'), 4500);
  (window as any).webkit.messageHandlers.appReload.postMessage({ url: '/' });
}
"#,
        )
        .unwrap();
        fs::write(
            repo.join("ios/Bridge.swift"),
            r#"
func userContentController(_ c: WKUserContentController, didReceive message: WKScriptMessage) {
    if message.name == "appReload" {
        self.reloadGeneration += 1
        let expectedGeneration = self.reloadGeneration
        WKWebsiteDataStore.default().removeData(ofTypes: types, modifiedSince: .distantPast) {
            guard self.reloadGeneration == expectedGeneration else { return }
            webView.load(req)
        }
    }
}
"#,
        )
        .unwrap();
        fs::write(arts.join("bench.json"), r#"{"native_p99_ms": 2500}"#).unwrap();

        let contract_path = tmp.join("probes.law");
        fs::write(
            &contract_path,
            r#"law ProbesV1
abi contract

sources all_src = "ui/**/*.tsx" | "ios/**/*.swift"
json bench = "@artifacts/bench.json"

universe races_u = extract async_races from all_src
universe bridges_u = extract bridge_pairs from all_src

race reload_timing on races_u {
  min_fallback_ms >= 4500
  js_fallback_ms > bench.native_p99_ms
  require_cancel_on ["pagehide"]
  require_monotonic_fence
  max_unfenced <= 0
}

race bridge_health on bridges_u {
  max_unpaired <= 0
  require_monotonic_fence
}

measure has_races = race_count(races_u) >= 2
reject has_races: race_count(races_u) = 0

ratchet zero_unfenced = unfenced_race_count(races_u) <= 0
reject zero_unfenced: unfenced_race_count(races_u) = 1

ratchet fallback_floor = min_fallback_ms(races_u) >= 4500
reject fallback_floor: min_fallback_ms(races_u) = 650

measure paired_bridges = bridge_pair_count(bridges_u) >= 1
reject paired_bridges: bridge_pair_count(bridges_u) = 0

ratchet zero_unpaired = unpaired_bridge_count(bridges_u) <= 0
reject zero_unpaired: unpaired_bridge_count(bridges_u) = 1
"#,
        )
        .unwrap();

        let res = contract::verify(&contract_path, Some(&repo), Some(&arts), None, true).unwrap();
        let obj = res.as_obj().unwrap();
        let meas = obj.get("measurements").unwrap().as_obj().unwrap();
        assert_eq!(
            meas.get("fallback_floor")
                .unwrap()
                .as_obj()
                .unwrap()
                .get("min_fallback_ms(races_u)"),
            Some(&Json::Num(4500.0))
        );
        assert_eq!(
            meas.get("paired_bridges")
                .unwrap()
                .as_obj()
                .unwrap()
                .get("bridge_pair_count(bridges_u)"),
            Some(&Json::Num(1.0))
        );

        let brief = contract::format_brief(&contract_path, Some(&repo), Some(&arts)).unwrap();
        assert!(brief.contains("RACE PREVENTION OBLIGATIONS"));
        assert!(brief.contains("reload_timing"));
        assert!(brief.contains("LIVE STATUS: PASS"));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn extracts_rust_tokio_sleep_and_spawn_races_ignoring_cfg_test() {
        let rs = r#"
pub async fn sync_state() {
    tokio::time::sleep(Duration::from_millis(650)).await;
    fetch("/sync").await;
}

pub fn spawn_writer() {
    tokio::spawn(async move {
        commit_directory("/tmp");
    });
}

pub fn spawn_fenced_writer(expected_generation: u64) {
    tokio::spawn(async move {
        if current_generation() != expected_generation { return; }
        commit_directory("/tmp");
    });
}

#[cfg(test)]
mod tests {
    async fn fake_test_race() {
        tokio::time::sleep(Duration::from_millis(10)).await;
        fetch("/test").await;
    }
}
"#;
        let ents = extract_async_races_from_sources(&[("src/worker.rs", rs)]);
        assert_eq!(
            ents.len(),
            3,
            "expected 3 non-test race sites, got: {ents:?}"
        );
        let sleep_site = ents
            .values()
            .find(|s| s.kind == "timer_fallback")
            .expect("expected timer_fallback");
        assert_eq!(sleep_site.race.as_ref().unwrap().timeout_ms, Some(650));

        let unfenced_spawns = ents
            .values()
            .filter(|s| s.kind == "unfenced_callback" && !s.race.as_ref().unwrap().fenced)
            .count();
        let fenced_spawns = ents
            .values()
            .filter(|s| s.kind == "unfenced_callback" && s.race.as_ref().unwrap().fenced)
            .count();
        assert_eq!(unfenced_spawns, 1);
        assert_eq!(fenced_spawns, 1);
    }

    #[test]
    fn extracts_swift_async_after_and_standalone_js_then_callbacks() {
        let swift = r#"
func retryLoad() {
    WKWebsiteDataStore.default().removeData(ofTypes: types, modifiedSince: .distantPast) {
        webView.load(req)
    }
    DispatchQueue.main.asyncAfter(deadline: .now() + 0.65) {
        webView.load(req)
    }
}
"#;
        let js = r#"
export function loadDir(attemptId: number) {
  fetch('/dir').then(d => {
    commitDirectory(d);
  });
  fetch('/dir2').then(d => {
    if (currentAttemptId !== attemptId) return;
    commitDirectory(d);
  });
}
"#;
        let ents =
            extract_async_races_from_sources(&[("ios/Retry.swift", swift), ("ui/dir.ts", js)]);
        let swift_timer = ents
            .iter()
            .find(|(k, s)| k.rel_path == "ios/Retry.swift" && s.kind == "timer_fallback")
            .map(|(_, s)| s)
            .expect("expected swift timer_fallback");
        assert_eq!(swift_timer.race.as_ref().unwrap().timeout_ms, Some(650));

        let js_callbacks: Vec<bool> = ents
            .iter()
            .filter(|(k, s)| k.rel_path == "ui/dir.ts" && s.kind == "unfenced_callback")
            .map(|(_, s)| s.race.as_ref().unwrap().fenced)
            .collect();
        assert_eq!(js_callbacks.len(), 2);
        assert!(js_callbacks.contains(&false));
        assert!(js_callbacks.contains(&true));
    }

    #[test]
    fn extracts_rust_cef_bridge_pairs() {
        let js = r#"
export function callHost() {
  window.cefQuery({ request: "desktop.reload" });
  window.addEventListener("host-status", () => {});
}
"#;
        let rs = r#"
pub fn handle_cef_bridge(name: &str, expected_epoch: u64) {
    match name {
        "desktop.reload" => {
            if cur_epoch() == expected_epoch {
                reload();
            }
        }
        _ => {}
    }
    eval_js("window.dispatchEvent(new CustomEvent('host-status', {}))");
}
"#;
        let ents = extract_bridge_pairs_from_sources(&[("ui/host.ts", js), ("src/cef.rs", rs)]);
        let reload = ents
            .get(&EntityKey {
                rel_path: "bridge_pair".into(),
                symbol: "desktop.reload".into(),
            })
            .expect("expected desktop.reload pair");
        assert_eq!(reload.kind, "bridge_pair");
        assert!(reload.bridge.as_ref().unwrap().has_native_fence);

        let status = ents
            .get(&EntityKey {
                rel_path: "bridge_pair".into(),
                symbol: "host-status".into(),
            })
            .expect("expected host-status pair");
        assert_eq!(status.kind, "bridge_pair");
    }

    #[test]
    fn feeds_async_races_seamlessly_into_complete_partition() {
        let tmp = make_temp_dir("complete_on_races");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(
            repo.join("src/reload.ts"),
            r#"
window.addEventListener('pagehide', () => clearTimeout(t));
let t: any = null;
export function reload() {
  t = setTimeout(() => location.replace('/'), 4500);
  webkit.messageHandlers.appReload.postMessage({});
}
"#,
        )
        .unwrap();
        let ents = extract_async_races_from_sources(&[(
            "src/reload.ts",
            &fs::read_to_string(repo.join("src/reload.ts")).unwrap(),
        )]);
        let cid = ents.keys().next().unwrap().canonical_id();
        fs::write(
            repo.join("registry.json"),
            format!(
                r#"{{"entries": [{{"key": "{cid}", "status": "covered", "evidence": "reload_test"}}]}}"#
            ),
        )
        .unwrap();
        let contract_path = tmp.join("complete_races.law");
        fs::write(
            &contract_path,
            r#"law CompleteRacesV1
abi contract

sources ui = "src/**/*.ts"
json reg = "registry.json"
universe u = extract async_races from ui

complete race_coverage on u
    using reg
    min_tier empirical
    max_gaps 0
"#,
        )
        .unwrap();

        let res = contract::verify(&contract_path, Some(&repo), None, None, false).unwrap();
        let comp = res
            .as_obj()
            .unwrap()
            .get("completeness")
            .unwrap()
            .as_obj()
            .unwrap();
        assert_eq!(
            comp.get("race_coverage")
                .unwrap()
                .as_obj()
                .unwrap()
                .get("covered_count"),
            Some(&Json::Num(1.0))
        );

        let _ = fs::remove_dir_all(&tmp);
    }
}
