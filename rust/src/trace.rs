//! Generic runtime `--trace <json>` invariant verification rules (`trace <rule_name>`)
//! for Law v2.3.
//!
//! Evaluates deterministic aggregate assertions (`max`, `min`, `count`, `p95`) over JSON
//! paths from any runtime test trace (Playwright, XCUITest, GPUI, API benchmarks, etc.).
//! Fails closed on missing fields, non-numeric samples, empty sample sets for `max`/`min`/`p95`,
//! or violated numeric bounds. Enforces exact-rational SMT monotonicity across `extends` and
//! `--against`.

use std::collections::BTreeMap;

use crate::expr::{CmpOp, Expr, Kind, Scalar};
use crate::fast_smt;
use crate::json::Json;

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
// universal-law:stateless(trace aggregate operator tag)
pub enum TraceAgg {
    Max,
    Min,
    Count,
    P95,
}

impl TraceAgg {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "max" => Some(Self::Max),
            "min" => Some(Self::Min),
            "count" => Some(Self::Count),
            "p95" => Some(Self::P95),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Max => "max",
            Self::Min => "min",
            Self::Count => "count",
            Self::P95 => "p95",
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq)]
pub struct TraceAssertion {
    pub agg: TraceAgg,
    pub path: String,
    pub op: CmpOp,
    pub bound: f64,
    pub bound_raw: String,
}

impl TraceAssertion {
    pub fn op_str(&self) -> &'static str {
        cmp_op_str(self.op)
    }

    pub fn format_expr(&self) -> String {
        format!(
            "{}({}) {} {}",
            self.agg.as_str(),
            self.path,
            self.op_str(),
            self.bound_raw
        )
    }

    pub fn metric_key(&self) -> String {
        format!("{}({})", self.agg.as_str(), self.path)
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct TraceSpec {
    pub assertions: Vec<TraceAssertion>,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct TraceAssertionResult {
    pub expr: String,
    pub agg: String,
    pub path: String,
    pub op: String,
    pub bound: f64,
    pub observed: f64,
    pub sample_count: usize,
    pub passed: bool,
}

impl TraceAssertionResult {
    pub fn to_json(&self) -> Json {
        let mut obj = BTreeMap::new();
        obj.insert("assert".into(), Json::Str(self.expr.clone()));
        obj.insert("agg".into(), Json::Str(self.agg.clone()));
        obj.insert("path".into(), Json::Str(self.path.clone()));
        obj.insert("op".into(), Json::Str(self.op.clone()));
        obj.insert("bound".into(), Json::Num(self.bound));
        obj.insert("observed".into(), Json::Num(self.observed));
        obj.insert("sample_count".into(), Json::Num(self.sample_count as f64));
        obj.insert("passed".into(), Json::Bool(self.passed));
        Json::Obj(obj)
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct TraceEvalResult {
    pub rule_name: String,
    pub status: String, // "passed" | "skipped (no --trace)"
    pub assertions: Vec<TraceAssertionResult>,
}

impl TraceEvalResult {
    pub fn skipped(rule_name: &str) -> Self {
        Self {
            rule_name: rule_name.to_string(),
            status: "skipped (no --trace)".into(),
            assertions: Vec::new(),
        }
    }

    pub fn to_json(&self) -> Json {
        let mut obj = BTreeMap::new();
        obj.insert("rule".into(), Json::Str(self.rule_name.clone()));
        obj.insert("status".into(), Json::Str(self.status.clone()));
        obj.insert(
            "assertions".into(),
            Json::Arr(
                self.assertions
                    .iter()
                    .map(TraceAssertionResult::to_json)
                    .collect(),
            ),
        );
        Json::Obj(obj)
    }
}

fn cmp_op_str(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "==",
        CmpOp::Ne => "!=",
        CmpOp::Lt => "<",
        CmpOp::Le => "<=",
        CmpOp::Gt => ">",
        CmpOp::Ge => ">=",
    }
}

fn build_metric_conjunction(
    metric: &str,
    agg: TraceAgg,
    assertions: &[&TraceAssertion],
) -> (Expr, BTreeMap<String, Kind>) {
    let vars = BTreeMap::from([(metric.to_string(), Kind::Num)]);
    let mut terms = Vec::with_capacity(assertions.len() + 1);
    if agg == TraceAgg::Count {
        terms.push(Expr::Cmp(
            CmpOp::Ge,
            Box::new(Expr::Var(metric.to_string())),
            Box::new(Expr::Lit(Scalar::Num(0.0, "0".into()))),
        ));
    }
    for a in assertions {
        terms.push(Expr::Cmp(
            a.op,
            Box::new(Expr::Var(metric.to_string())),
            Box::new(Expr::Lit(Scalar::Num(a.bound, a.bound_raw.clone()))),
        ));
    }
    let expr = if terms.len() == 1 {
        terms.pop().unwrap()
    } else {
        Expr::And(terms)
    };
    (expr, vars)
}

/// Proves every assertion group in `spec` is satisfiable in exact rational arithmetic.
pub fn prove_trace_static_smt(key: &str, spec: &TraceSpec) -> Result<(), String> {
    if spec.assertions.is_empty() {
        return Err(format!(
            "trace {key}: rule has no assertions (vacuous trace rule rejected)"
        ));
    }
    let mut grouped: BTreeMap<(TraceAgg, String), Vec<&TraceAssertion>> = BTreeMap::new();
    for a in &spec.assertions {
        grouped.entry((a.agg, a.path.clone())).or_default().push(a);
    }
    for ((agg, path), list) in grouped {
        let mkey = format!("{}({path})", agg.as_str());
        let (expr, vars) = build_metric_conjunction(&mkey, agg, &list);
        if fast_smt::prove_satisfiable(&expr, &vars) != Some(true) {
            return Err(format!("trace {key}: unsatisfiable assertions on {mkey}"));
        }
    }
    Ok(())
}

/// Exact-rational SMT monotonicity proof across `extends` / `--against` (Axiom A3).
/// Ensures child contracts keep every parent trace assertion metric and only tighten bounds.
pub fn check_trace_monotonicity(
    key: &str,
    parent: &TraceSpec,
    child: &TraceSpec,
    tag: &str,
) -> Result<(), String> {
    let mut p_grouped: BTreeMap<(TraceAgg, String), Vec<&TraceAssertion>> = BTreeMap::new();
    for a in &parent.assertions {
        p_grouped
            .entry((a.agg, a.path.clone()))
            .or_default()
            .push(a);
    }
    let mut c_grouped: BTreeMap<(TraceAgg, String), Vec<&TraceAssertion>> = BTreeMap::new();
    for a in &child.assertions {
        c_grouped
            .entry((a.agg, a.path.clone()))
            .or_default()
            .push(a);
    }

    for ((agg, path), p_list) in p_grouped {
        let mkey = format!("{}({path})", agg.as_str());
        let Some(c_list) = c_grouped.get(&(agg, path.clone())) else {
            return Err(format!(
                "{tag}: trace {key} dropped inherited assertion on {mkey}"
            ));
        };
        let (p_expr, vars) = build_metric_conjunction(&mkey, agg, &p_list);
        let (c_expr, _) = build_metric_conjunction(&mkey, agg, c_list);
        if fast_smt::prove_monotonic_unsat(&c_expr, &p_expr, &vars) != Some(true) {
            return Err(format!("{tag}: trace {key} weakened bound on {mkey}"));
        }
    }
    Ok(())
}

/// Resolve a dotted path like `events.overflow_px` across nested objects and arrays of objects.
/// Fails closed if any path segment is completely absent or traverses an empty array before
/// reaching the target leaf field.
fn resolve_trace_samples<'a>(doc: &'a Json, path: &str) -> Result<Vec<&'a Json>, String> {
    let segs: Vec<&str> = path.split('.').collect();
    if segs.is_empty() || segs.iter().any(|s| s.is_empty()) {
        return Err(format!("invalid trace path {path:?}"));
    }

    let mut current: Vec<&'a Json> = vec![doc];
    for (idx, seg) in segs.iter().enumerate() {
        let mut expanded: Vec<&'a Json> = Vec::new();
        let mut saw_empty_array = false;
        for node in current {
            match node {
                Json::Arr(items) => {
                    if items.is_empty() {
                        saw_empty_array = true;
                    } else {
                        for it in items {
                            expanded.push(it);
                        }
                    }
                }
                other => expanded.push(other),
            }
        }
        let mut next: Vec<&'a Json> = Vec::new();
        for node in expanded {
            if let Json::Obj(map) = node {
                if let Some(v) = map.get(*seg) {
                    next.push(v);
                }
            }
        }
        if next.is_empty() {
            let prefix = segs[..=idx].join(".");
            if saw_empty_array {
                return Err(format!(
                    "trace path {path:?} hit empty array before field {seg:?} (at {prefix})"
                ));
            }
            return Err(format!("missing trace field {prefix:?} in --trace JSON"));
        }
        current = next;
    }

    // Flatten leaf arrays so both `{"events": {"clipping_violations": []}}` and
    // `{"events": [{"clipping_violations": []}]}` work uniformly.
    let mut flattened: Vec<&'a Json> = Vec::new();
    for node in current {
        match node {
            Json::Arr(items) => {
                for it in items {
                    flattened.push(it);
                }
            }
            other => flattened.push(other),
        }
    }
    Ok(flattened)
}

fn json_as_finite_f64(v: &Json) -> Option<f64> {
    match v {
        Json::Int(i) => Some(*i as f64),
        Json::Num(n) if n.is_finite() => Some(*n),
        _ => None,
    }
}

fn eval_cmp(op: CmpOp, lhs: f64, rhs: f64) -> bool {
    match op {
        CmpOp::Eq => (lhs - rhs).abs() <= 1e-12,
        CmpOp::Ne => (lhs - rhs).abs() > 1e-12,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Gt => lhs > rhs,
        CmpOp::Ge => lhs >= rhs,
    }
}

/// Evaluate all assertions in `spec` against the parsed `--trace` JSON document.
pub fn evaluate_trace_rule(
    key: &str,
    spec: &TraceSpec,
    doc: &Json,
) -> Result<TraceEvalResult, String> {
    let mut results = Vec::with_capacity(spec.assertions.len());

    for a in &spec.assertions {
        let samples =
            resolve_trace_samples(doc, &a.path).map_err(|e| format!("trace {key}: {e}"))?;
        let sample_count = samples.len();

        let observed = match a.agg {
            TraceAgg::Count => sample_count as f64,
            TraceAgg::Max | TraceAgg::Min | TraceAgg::P95 => {
                if samples.is_empty() {
                    return Err(format!(
                        "trace {key}: {}({}) has 0 samples (cannot compute aggregate on empty array)",
                        a.agg.as_str(),
                        a.path
                    ));
                }
                let mut nums = Vec::with_capacity(samples.len());
                for s in samples {
                    let Some(v) = json_as_finite_f64(s) else {
                        return Err(format!(
                            "trace {key}: {}({}) encountered non-numeric sample {:?}",
                            a.agg.as_str(),
                            a.path,
                            s
                        ));
                    };
                    nums.push(v);
                }
                nums.sort_by(|x, y| x.total_cmp(y));
                match a.agg {
                    TraceAgg::Min => nums[0],
                    TraceAgg::Max => nums[nums.len() - 1],
                    TraceAgg::P95 => {
                        let rank = ((0.95 * (nums.len() as f64)).ceil() as usize)
                            .saturating_sub(1)
                            .min(nums.len() - 1);
                        nums[rank]
                    }
                    TraceAgg::Count => unreachable!(),
                }
            }
        };

        let passed = eval_cmp(a.op, observed, a.bound);
        if !passed {
            return Err(format!(
                "trace {key} failed: {} observed {} (samples={}) violates {} {}",
                a.metric_key(),
                observed,
                sample_count,
                a.op_str(),
                a.bound_raw
            ));
        }

        results.push(TraceAssertionResult {
            expr: a.format_expr(),
            agg: a.agg.as_str().to_string(),
            path: a.path.clone(),
            op: a.op_str().to_string(),
            bound: a.bound,
            observed,
            sample_count,
            passed,
        });
    }

    Ok(TraceEvalResult {
        rule_name: key.to_string(),
        status: "passed".into(),
        assertions: results,
    })
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    use crate::contract::{self, VerifyOptions};
    use crate::json::Json;

    fn make_temp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("law_v23_trace_{tag}_{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn trace_evaluates_max_min_count_p95_on_array_of_objects_and_object_of_arrays() {
        let tmp = make_temp_dir("pass_shapes");
        let law_path = tmp.join("ui.law");
        fs::write(
            &law_path,
            r#"law UiTraceV1
abi contract

trace ui_geometry_and_latency
    assert max(events.overflow_px) <= 0
    assert min(events.fps) >= 58
    assert count(events.clipping_violations) == 0
    assert p95(events.lead_reply_ms) <= 3000
"#,
        )
        .unwrap();

        // Shape 1: array of event objects (20 events so p95 = 19th sorted = 2800ms)
        let mut events_json = String::from("{\"events\":[");
        for i in 1..=20 {
            if i > 1 {
                events_json.push(',');
            }
            let ms = if i == 20 { 3500 } else { i * 100 + 900 };
            events_json.push_str(&format!(
                "{{\"overflow_px\":0,\"fps\":60,\"clipping_violations\":[],\"lead_reply_ms\":{ms}}}"
            ));
        }
        events_json.push_str("]}");
        let trace1 = tmp.join("trace1.json");
        fs::write(&trace1, &events_json).unwrap();

        let res1 = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                trace: Some(&trace1),
                ..Default::default()
            },
        )
        .unwrap();
        let traces1 = res1
            .as_obj()
            .unwrap()
            .get("traces")
            .unwrap()
            .as_obj()
            .unwrap();
        let r1 = traces1
            .get("ui_geometry_and_latency")
            .unwrap()
            .as_obj()
            .unwrap();
        assert_eq!(r1.get("status").and_then(Json::as_str), Some("passed"));
        let asserts1 = r1.get("assertions").unwrap().as_arr().unwrap();
        assert_eq!(asserts1.len(), 4);
        assert_eq!(
            asserts1[3].as_obj().unwrap().get("observed"),
            Some(&Json::Num(2800.0))
        );

        // Shape 2: object of arrays
        let trace2 = tmp.join("trace2.json");
        fs::write(
            &trace2,
            r#"{
              "events": {
                "overflow_px": [0, 0, 0],
                "fps": [59, 60, 60],
                "clipping_violations": [],
                "lead_reply_ms": [800, 1200, 2400]
              }
            }"#,
        )
        .unwrap();
        let res2 = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                trace: Some(&trace2),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(
            res2.as_obj()
                .unwrap()
                .get("implementation")
                .and_then(Json::as_str),
            Some("verified")
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn trace_fails_closed_on_violated_bounds() {
        let tmp = make_temp_dir("fail_bounds");
        let law_path = tmp.join("ui.law");
        fs::write(
            &law_path,
            r#"law UiTraceV1
abi contract

trace ui_geometry_and_latency
    assert max(events.overflow_px) <= 0
    assert count(events.clipping_violations) == 0
    assert p95(events.lead_reply_ms) <= 3000
"#,
        )
        .unwrap();

        let bad_overflow = tmp.join("bad_overflow.json");
        fs::write(
            &bad_overflow,
            r#"{"events":[{"overflow_px":0,"clipping_violations":[],"lead_reply_ms":900},{"overflow_px":14,"clipping_violations":[],"lead_reply_ms":1100}]}"#,
        )
        .unwrap();
        let err = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                trace: Some(&bad_overflow),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(
            err.message.contains("max(events.overflow_px) observed 14"),
            "{}",
            err.message
        );

        let bad_clip = tmp.join("bad_clip.json");
        fs::write(
            &bad_clip,
            r#"{"events":[{"overflow_px":0,"clipping_violations":["header-chip"],"lead_reply_ms":900}]}"#,
        )
        .unwrap();
        let err2 = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                trace: Some(&bad_clip),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(
            err2.message
                .contains("count(events.clipping_violations) observed 1"),
            "{}",
            err2.message
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn trace_fails_closed_on_missing_fields_and_empty_numeric_arrays() {
        let tmp = make_temp_dir("missing_fields");
        let law_path = tmp.join("ui.law");
        fs::write(
            &law_path,
            r#"law UiTraceV1
abi contract

trace ui_latency
    assert p95(events.lead_reply_ms) <= 3000
"#,
        )
        .unwrap();

        let missing_field = tmp.join("missing.json");
        fs::write(&missing_field, r#"{"events":[{"overflow_px":0}]}"#).unwrap();
        let e1 = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                trace: Some(&missing_field),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(e1.message.contains("missing trace field"), "{}", e1.message);

        let empty_arr = tmp.join("empty.json");
        fs::write(&empty_arr, r#"{"events":{"lead_reply_ms":[]}}"#).unwrap();
        let e2 = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                trace: Some(&empty_arr),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(e2.message.contains("0 samples"), "{}", e2.message);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn trace_skips_cleanly_without_flag_and_fails_with_strict_trace() {
        let tmp = make_temp_dir("strict_vs_skip");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(repo.join("src/a.ts"), "export const ok = 1;\n").unwrap();

        let law_path = tmp.join("combo.law");
        fs::write(
            &law_path,
            r#"law ComboV1
abi contract

sources src = "src/**/*.ts"
universe mods = extract files from src

singularity one_mod on mods
    max_count 1

trace runtime
    assert max(events.overflow_px) <= 0
"#,
        )
        .unwrap();

        // Without --trace and without --strict-trace: reports skipped cleanly
        let ok = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                root: Some(&repo),
                ..Default::default()
            },
        )
        .unwrap();
        let traces = ok
            .as_obj()
            .unwrap()
            .get("traces")
            .unwrap()
            .as_obj()
            .unwrap();
        assert_eq!(
            traces
                .get("runtime")
                .unwrap()
                .as_obj()
                .unwrap()
                .get("status")
                .and_then(Json::as_str),
            Some("skipped (no --trace)")
        );

        // With --strict-trace and no --trace: fails closed
        let err = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                root: Some(&repo),
                strict_trace: true,
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(err.message.contains("--strict-trace"), "{}", err.message);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn trace_against_and_extends_monotonicity_rejects_loosening_or_dropping_asserts() {
        let tmp = make_temp_dir("trace_mono");
        let base = tmp.join("base.law");
        fs::write(
            &base,
            r#"law TraceBaseV1
abi contract

trace ui_perf
    assert max(events.overflow_px) <= 0
    assert p95(events.lead_reply_ms) <= 3000
"#,
        )
        .unwrap();

        let tighter = tmp.join("tighter.law");
        fs::write(
            &tighter,
            r#"law TraceBaseV2
abi contract
extends base.law

trace ui_perf
    assert p95(events.lead_reply_ms) <= 2200
"#,
        )
        .unwrap();
        contract::verify(&tighter, None, None, Some(&base), false).unwrap();

        let looser = tmp.join("looser.law");
        fs::write(
            &looser,
            r#"law TraceLoose
abi contract

trace ui_perf
    assert max(events.overflow_px) <= 0
    assert p95(events.lead_reply_ms) <= 3500
"#,
        )
        .unwrap();
        let e1 = contract::verify(&looser, None, None, Some(&base), false).unwrap_err();
        assert!(
            e1.contains("weakened bound on p95(events.lead_reply_ms)"),
            "{e1}"
        );

        let dropped = tmp.join("dropped.law");
        fs::write(
            &dropped,
            r#"law TraceDropped
abi contract

trace ui_perf
    assert p95(events.lead_reply_ms) <= 2500
"#,
        )
        .unwrap();
        let e2 = contract::verify(&dropped, None, None, Some(&base), false).unwrap_err();
        assert!(
            e2.contains("dropped inherited assertion on max(events.overflow_px)"),
            "{e2}"
        );

        let _ = fs::remove_dir_all(&tmp);
    }
}
