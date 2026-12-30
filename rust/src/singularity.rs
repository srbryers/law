//! First-class `singularity` architectural ceiling & anti-stuffing rules for Law v2.3.
//!
//! Enforces:
//!   - Hard entity-count ceilings (`max_count N`) on any `universe`
//!   - Anti-stuffing per-entity caps (`max_lines L`, `max_exports E`) so an agent cannot
//!     merge multiple components/services into a single oversized monolith to bypass `max_count`
//!   - Exact-rational SMT satisfiability & monotonicity across `extends` / `--against`
//!   - Static self-test & live injection anti-vacuity falsification (Axiom A4)
//!   - Structured offending-entity diagnostics in both human output and `--json`

use std::collections::BTreeMap;

use crate::expr::{CmpOp, Expr, Kind, Scalar};
use crate::fast_smt;
use crate::json::Json;
use crate::universe::{EntityKey, EntityMetrics, EntitySig, ExtractedUniverse};

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct SingularitySpec {
    pub universe: String,
    pub max_count: usize,
    pub max_lines: Option<usize>,
    pub max_exports: Option<usize>,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct SingularityEntitySummary {
    pub id: String,
    pub rel_path: String,
    pub symbol: String,
    pub line: usize,
    pub lines: usize,
    pub exports: usize,
    pub functions: usize,
    pub state_hooks: usize,
}

impl SingularityEntitySummary {
    pub fn to_json(&self) -> Json {
        let mut obj = BTreeMap::new();
        obj.insert("id".into(), Json::Str(self.id.clone()));
        obj.insert("rel_path".into(), Json::Str(self.rel_path.clone()));
        obj.insert("symbol".into(), Json::Str(self.symbol.clone()));
        obj.insert("line".into(), Json::Num(self.line as f64));
        obj.insert("lines".into(), Json::Num(self.lines as f64));
        obj.insert("exports".into(), Json::Num(self.exports as f64));
        obj.insert("functions".into(), Json::Num(self.functions as f64));
        obj.insert("state_hooks".into(), Json::Num(self.state_hooks as f64));
        Json::Obj(obj)
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct SingularityOffender {
    pub id: String,
    pub rel_path: String,
    pub symbol: String,
    pub line: usize,
    pub violation: String, // "max_count" | "max_lines" | "max_exports"
    pub observed: usize,
    pub limit: usize,
    pub lines: usize,
    pub exports: usize,
}

impl SingularityOffender {
    pub fn to_json(&self) -> Json {
        let mut obj = BTreeMap::new();
        obj.insert("id".into(), Json::Str(self.id.clone()));
        obj.insert("rel_path".into(), Json::Str(self.rel_path.clone()));
        obj.insert("symbol".into(), Json::Str(self.symbol.clone()));
        obj.insert("line".into(), Json::Num(self.line as f64));
        obj.insert("violation".into(), Json::Str(self.violation.clone()));
        obj.insert("observed".into(), Json::Num(self.observed as f64));
        obj.insert("limit".into(), Json::Num(self.limit as f64));
        obj.insert("lines".into(), Json::Num(self.lines as f64));
        obj.insert("exports".into(), Json::Num(self.exports as f64));
        Json::Obj(obj)
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct SingularityEvalResult {
    pub rule_name: String,
    pub universe_name: String,
    pub universe_digest: String,
    pub count: usize,
    pub max_count: usize,
    pub max_observed_lines: usize,
    pub max_lines: Option<usize>,
    pub max_observed_exports: usize,
    pub max_exports: Option<usize>,
    pub entities: Vec<SingularityEntitySummary>,
    pub offenders: Vec<SingularityOffender>,
}

impl SingularityEvalResult {
    pub fn to_json(&self) -> Json {
        let mut obj = BTreeMap::new();
        obj.insert("rule".into(), Json::Str(self.rule_name.clone()));
        obj.insert("universe".into(), Json::Str(self.universe_name.clone()));
        obj.insert(
            "universe_digest".into(),
            Json::Str(self.universe_digest.clone()),
        );
        obj.insert("count".into(), Json::Num(self.count as f64));
        obj.insert("max_count".into(), Json::Num(self.max_count as f64));
        obj.insert(
            "max_observed_lines".into(),
            Json::Num(self.max_observed_lines as f64),
        );
        obj.insert(
            "max_lines".into(),
            match self.max_lines {
                Some(v) => Json::Num(v as f64),
                None => Json::Null,
            },
        );
        obj.insert(
            "max_observed_exports".into(),
            Json::Num(self.max_observed_exports as f64),
        );
        obj.insert(
            "max_exports".into(),
            match self.max_exports {
                Some(v) => Json::Num(v as f64),
                None => Json::Null,
            },
        );
        obj.insert(
            "entities".into(),
            Json::Arr(
                self.entities
                    .iter()
                    .map(SingularityEntitySummary::to_json)
                    .collect(),
            ),
        );
        obj.insert(
            "offenders".into(),
            Json::Arr(
                self.offenders
                    .iter()
                    .map(SingularityOffender::to_json)
                    .collect(),
            ),
        );
        Json::Obj(obj)
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct SingularityViolation {
    pub message: String,
    pub result: SingularityEvalResult,
}

fn build_upper_bound_expr(var_name: &str, bound: usize) -> (Expr, BTreeMap<String, Kind>) {
    let vars = BTreeMap::from([(var_name.to_string(), Kind::Num)]);
    let expr = Expr::And(vec![
        Expr::Cmp(
            CmpOp::Ge,
            Box::new(Expr::Var(var_name.to_string())),
            Box::new(Expr::Lit(Scalar::Num(0.0, "0".into()))),
        ),
        Expr::Cmp(
            CmpOp::Le,
            Box::new(Expr::Var(var_name.to_string())),
            Box::new(Expr::Lit(Scalar::Num(bound as f64, bound.to_string()))),
        ),
    ]);
    (expr, vars)
}

/// Proves every ceiling in `spec` is satisfiable in exact rational arithmetic.
pub fn prove_singularity_static_smt(key: &str, spec: &SingularitySpec) -> Result<(), String> {
    let (expr, vars) = build_upper_bound_expr("max_count", spec.max_count);
    if fast_smt::prove_satisfiable(&expr, &vars) != Some(true) {
        return Err(format!(
            "singularity {key}: max_count ({}) is unsatisfiable",
            spec.max_count
        ));
    }
    if let Some(ml) = spec.max_lines {
        if ml == 0 && spec.max_count > 0 {
            return Err(format!(
                "singularity {key}: max_lines must be >= 1 when max_count > 0"
            ));
        }
        let (lexpr, lvars) = build_upper_bound_expr("max_lines", ml);
        if fast_smt::prove_satisfiable(&lexpr, &lvars) != Some(true) {
            return Err(format!(
                "singularity {key}: max_lines ({ml}) is unsatisfiable"
            ));
        }
    }
    if let Some(me) = spec.max_exports {
        let (eexpr, evars) = build_upper_bound_expr("max_exports", me);
        if fast_smt::prove_satisfiable(&eexpr, &evars) != Some(true) {
            return Err(format!(
                "singularity {key}: max_exports ({me}) is unsatisfiable"
            ));
        }
    }
    Ok(())
}

/// Exact-rational SMT monotonicity proof across `extends` / `--against` (Axiom A3).
/// Loosening `max_count`, `max_lines`, or `max_exports` (or dropping `max_lines` / `max_exports`)
/// fails closed immediately.
pub fn check_singularity_monotonicity(
    key: &str,
    parent: &SingularitySpec,
    child: &SingularitySpec,
    tag: &str,
) -> Result<(), String> {
    if child.universe != parent.universe {
        return Err(format!(
            "{tag}: singularity {key} cannot change universe ({:?} -> {:?})",
            parent.universe, child.universe
        ));
    }

    let (p_cnt, vars_cnt) = build_upper_bound_expr("max_count", parent.max_count);
    let (c_cnt, _) = build_upper_bound_expr("max_count", child.max_count);
    if fast_smt::prove_monotonic_unsat(&c_cnt, &p_cnt, &vars_cnt) != Some(true) {
        return Err(format!(
            "{tag}: singularity {key} weakened max_count ({} -> {})",
            parent.max_count, child.max_count
        ));
    }

    if let Some(p_lines) = parent.max_lines {
        match child.max_lines {
            Some(c_lines) => {
                let (p_expr, vars) = build_upper_bound_expr("max_lines", p_lines);
                let (c_expr, _) = build_upper_bound_expr("max_lines", c_lines);
                if fast_smt::prove_monotonic_unsat(&c_expr, &p_expr, &vars) != Some(true) {
                    return Err(format!(
                        "{tag}: singularity {key} weakened max_lines ({p_lines} -> {c_lines})"
                    ));
                }
            }
            None => {
                return Err(format!(
                    "{tag}: singularity {key} dropped max_lines ceiling (was {p_lines})"
                ));
            }
        }
    }

    if let Some(p_exports) = parent.max_exports {
        match child.max_exports {
            Some(c_exports) => {
                let (p_expr, vars) = build_upper_bound_expr("max_exports", p_exports);
                let (c_expr, _) = build_upper_bound_expr("max_exports", c_exports);
                if fast_smt::prove_monotonic_unsat(&c_expr, &p_expr, &vars) != Some(true) {
                    return Err(format!(
                        "{tag}: singularity {key} weakened max_exports ({p_exports} -> {c_exports})"
                    ));
                }
            }
            None => {
                return Err(format!(
                    "{tag}: singularity {key} dropped max_exports ceiling (was {p_exports})"
                ));
            }
        }
    }

    Ok(())
}

/// Inspect a universe against `spec` without failing, returning full entity & offender data.
pub fn inspect_singularity(
    key: &str,
    spec: &SingularitySpec,
    uni: &ExtractedUniverse,
    fallback_file_metrics: Option<&BTreeMap<String, EntityMetrics>>,
) -> SingularityEvalResult {
    let mut entities = Vec::with_capacity(uni.entities.len());
    let mut offenders = Vec::new();
    let mut max_observed_lines = 0usize;
    let mut max_observed_exports = 0usize;
    let count = uni.entities.len();

    for (ekey, sig) in &uni.entities {
        let metrics = sig
            .metrics
            .or_else(|| fallback_file_metrics.and_then(|m| m.get(&ekey.rel_path).copied()))
            .unwrap_or_default();
        max_observed_lines = max_observed_lines.max(metrics.lines);
        max_observed_exports = max_observed_exports.max(metrics.exports);

        let id = ekey.canonical_id();
        entities.push(SingularityEntitySummary {
            id: id.clone(),
            rel_path: ekey.rel_path.clone(),
            symbol: ekey.symbol.clone(),
            line: sig.line,
            lines: metrics.lines,
            exports: metrics.exports,
            functions: metrics.functions,
            state_hooks: metrics.state_hooks,
        });

        if count > spec.max_count {
            offenders.push(SingularityOffender {
                id: id.clone(),
                rel_path: ekey.rel_path.clone(),
                symbol: ekey.symbol.clone(),
                line: sig.line,
                violation: "max_count".into(),
                observed: count,
                limit: spec.max_count,
                lines: metrics.lines,
                exports: metrics.exports,
            });
        }
        if let Some(ml) = spec.max_lines {
            if metrics.lines > ml {
                offenders.push(SingularityOffender {
                    id: id.clone(),
                    rel_path: ekey.rel_path.clone(),
                    symbol: ekey.symbol.clone(),
                    line: sig.line,
                    violation: "max_lines".into(),
                    observed: metrics.lines,
                    limit: ml,
                    lines: metrics.lines,
                    exports: metrics.exports,
                });
            }
        }
        if let Some(me) = spec.max_exports {
            if metrics.exports > me {
                offenders.push(SingularityOffender {
                    id,
                    rel_path: ekey.rel_path.clone(),
                    symbol: ekey.symbol.clone(),
                    line: sig.line,
                    violation: "max_exports".into(),
                    observed: metrics.exports,
                    limit: me,
                    lines: metrics.lines,
                    exports: metrics.exports,
                });
            }
        }
    }

    SingularityEvalResult {
        rule_name: key.to_string(),
        universe_name: uni.name.clone(),
        universe_digest: uni.digest.clone(),
        count,
        max_count: spec.max_count,
        max_observed_lines,
        max_lines: spec.max_lines,
        max_observed_exports,
        max_exports: spec.max_exports,
        entities,
        offenders,
    }
}

/// Evaluate `singularity` fail-closed against an extracted universe.
pub fn evaluate_singularity(
    key: &str,
    spec: &SingularitySpec,
    uni: &ExtractedUniverse,
    fallback_file_metrics: Option<&BTreeMap<String, EntityMetrics>>,
) -> Result<SingularityEvalResult, Box<SingularityViolation>> {
    let res = inspect_singularity(key, spec, uni, fallback_file_metrics);
    if res.offenders.is_empty() {
        return Ok(res);
    }

    let mut reasons = Vec::new();
    if res.count > res.max_count {
        reasons.push(format!(
            "count {} exceeds max_count {}",
            res.count, res.max_count
        ));
    }
    let mut detail_items = Vec::new();
    for off in &res.offenders {
        match off.violation.as_str() {
            "max_lines" => detail_items.push(format!(
                "{} (lines {} > max_lines {}, exports {})",
                off.id, off.lines, off.limit, off.exports
            )),
            "max_exports" => detail_items.push(format!(
                "{} (exports {} > max_exports {}, lines {})",
                off.id, off.exports, off.limit, off.lines
            )),
            _ => {}
        }
    }
    if res.count > res.max_count {
        let listed: Vec<String> = res
            .entities
            .iter()
            .take(12)
            .map(|e| format!("{} ({}L, {}E)", e.id, e.lines, e.exports))
            .collect();
        let suffix = if res.entities.len() > 12 {
            format!(" ... +{} more", res.entities.len() - 12)
        } else {
            String::new()
        };
        reasons.push(format!("entities: [{}{}]", listed.join(", "), suffix));
    }
    if !detail_items.is_empty() {
        reasons.push(format!(
            "anti-stuffing violations: [{}]",
            detail_items.join("; ")
        ));
    }

    let message = format!(
        "singularity {key} on {} failed: {}",
        spec.universe,
        reasons.join(" · ")
    );
    Err(Box::new(SingularityViolation {
        message,
        result: res,
    }))
}

/// Static anti-vacuity self-test (Axiom A4): proves synthetic breaches of `max_count`,
/// `max_lines`, and `max_exports` are each caught fail-closed.
pub fn run_static_self_test(key: &str, spec: &SingularitySpec) -> Result<(), String> {
    // 1. Exceed `max_count`
    let mut over_count = BTreeMap::new();
    for idx in 0..=spec.max_count {
        let p = format!("__law_synth_singularity_{idx}.ts");
        over_count.insert(
            EntityKey {
                rel_path: p.clone(),
                symbol: p,
            },
            EntitySig::with_metrics(
                "file",
                1,
                EntityMetrics {
                    lines: 1,
                    exports: 0,
                    functions: 0,
                    state_hooks: 0,
                },
            ),
        );
    }
    let uni_cnt = ExtractedUniverse::from_entities(
        spec.universe.clone(),
        crate::universe::ExtractorKind::Files,
        over_count,
    );
    if evaluate_singularity(key, spec, &uni_cnt, None).is_ok() {
        return Err(format!(
            "singularity_self_test {key} failed: synthetic count {} was NOT rejected by max_count {}",
            spec.max_count + 1,
            spec.max_count
        ));
    }

    // 2. Exceed `max_lines` (anti-stuffing)
    if let Some(ml) = spec.max_lines {
        let mut over_lines = BTreeMap::new();
        over_lines.insert(
            EntityKey {
                rel_path: "__law_synth_monolith.ts".into(),
                symbol: "__law_synth_monolith.ts".into(),
            },
            EntitySig::with_metrics(
                "file",
                1,
                EntityMetrics {
                    lines: ml + 1,
                    exports: 0,
                    functions: 1,
                    state_hooks: 0,
                },
            ),
        );
        let uni_l = ExtractedUniverse::from_entities(
            spec.universe.clone(),
            crate::universe::ExtractorKind::Files,
            over_lines,
        );
        if evaluate_singularity(key, spec, &uni_l, None).is_ok() {
            return Err(format!(
                "singularity_self_test {key} failed: synthetic monolith ({} lines) was NOT rejected by max_lines {ml}",
                ml + 1
            ));
        }
    }

    // 3. Exceed `max_exports` (anti-stuffing)
    if let Some(me) = spec.max_exports {
        let mut over_exports = BTreeMap::new();
        over_exports.insert(
            EntityKey {
                rel_path: "__law_synth_barrel.ts".into(),
                symbol: "__law_synth_barrel.ts".into(),
            },
            EntitySig::with_metrics(
                "file",
                1,
                EntityMetrics {
                    lines: 1,
                    exports: me + 1,
                    functions: 1,
                    state_hooks: 0,
                },
            ),
        );
        let uni_e = ExtractedUniverse::from_entities(
            spec.universe.clone(),
            crate::universe::ExtractorKind::Files,
            over_exports,
        );
        if evaluate_singularity(key, spec, &uni_e, None).is_ok() {
            return Err(format!(
                "singularity_self_test {key} failed: synthetic barrel ({} exports) was NOT rejected by max_exports {me}",
                me + 1
            ));
        }
    }

    Ok(())
}

/// Live anti-vacuity falsification: injects entities into the REAL extracted universe until
/// `max_count` is breached and proves `evaluate_singularity` fails closed.
pub fn run_live_injection_falsification(
    key: &str,
    spec: &SingularitySpec,
    uni: &ExtractedUniverse,
    fallback_file_metrics: Option<&BTreeMap<String, EntityMetrics>>,
) -> Result<(), String> {
    let mut mutated = uni.entities.clone();
    let needed = (spec.max_count + 1).saturating_sub(mutated.len()).max(1);
    for idx in 0..needed {
        let p = format!("__law_live_synth_{idx}.ts");
        mutated.insert(
            EntityKey {
                rel_path: p.clone(),
                symbol: p,
            },
            EntitySig::with_metrics(
                "file",
                1,
                EntityMetrics {
                    lines: spec.max_lines.map_or(10, |l| l + 1),
                    exports: spec.max_exports.map_or(1, |e| e + 1),
                    functions: 1,
                    state_hooks: 0,
                },
            ),
        );
    }
    let mutated_uni = ExtractedUniverse::from_entities(uni.name.clone(), uni.kind, mutated);
    if evaluate_singularity(key, spec, &mutated_uni, fallback_file_metrics).is_ok() {
        return Err(format!(
            "singularity_reject_live {key} failed: injecting synthetic entity into live universe {:?} still passed",
            uni.name
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    use crate::contract::{self, VerifyOptions};
    use crate::json::Json;
    use crate::ratchet;

    fn make_temp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("law_v23_sing_{tag}_{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn singularity_passes_within_count_lines_and_exports_caps() {
        let tmp = make_temp_dir("pass");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src/status")).unwrap();
        fs::write(
            repo.join("src/status/Banner.tsx"),
            "export function Banner() { return null; }\nexport const VERSION = 1;\n",
        )
        .unwrap();
        fs::write(
            repo.join("src/status/Badge.tsx"),
            "export function Badge() { return null; }\n",
        )
        .unwrap();

        let law_path = tmp.join("sing.law");
        fs::write(
            &law_path,
            r#"law StatusSingularityV1
abi contract

sources status_ui = "src/status/**/*.tsx"
universe status_files = extract files from status_ui

singularity minimal_status_surfaces on status_files
    max_count 2
    max_lines 100
    max_exports 4
"#,
        )
        .unwrap();

        let res = contract::verify(&law_path, Some(&repo), None, None, true).unwrap();
        let obj = res.as_obj().unwrap();
        assert_eq!(
            obj.get("solver").and_then(Json::as_str),
            Some("law-exact-rational-v1")
        );
        let sings = obj.get("singularities").unwrap().as_obj().unwrap();
        let rule = sings
            .get("minimal_status_surfaces")
            .unwrap()
            .as_obj()
            .unwrap();
        assert_eq!(rule.get("count"), Some(&Json::Num(2.0)));
        assert_eq!(rule.get("max_count"), Some(&Json::Num(2.0)));
        assert_eq!(rule.get("max_observed_exports"), Some(&Json::Num(2.0)));
        assert!(rule.get("offenders").unwrap().as_arr().unwrap().is_empty());

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn singularity_rejects_excess_count_with_structured_human_and_json_offenders() {
        let tmp = make_temp_dir("over_count");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src/status")).unwrap();
        for name in ["A.tsx", "B.tsx", "C.tsx"] {
            fs::write(
                repo.join("src/status").join(name),
                "export function Surface() { return null; }\n",
            )
            .unwrap();
        }

        let law_path = tmp.join("sing.law");
        fs::write(
            &law_path,
            r#"law StatusSingularityV1
abi contract

sources status_ui = "src/status/**/*.tsx"
universe status_files = extract files from status_ui

singularity minimal_status_surfaces on status_files
    max_count 2
    max_lines 100
    max_exports 4
"#,
        )
        .unwrap();

        let err = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                root: Some(&repo),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(
            err.message.contains("count 3 exceeds max_count 2"),
            "{}",
            err.message
        );
        assert!(err.message.contains("src/status/A.tsx"), "{}", err.message);

        let err_json = err.to_json();
        let eobj = err_json.as_obj().unwrap();
        assert_eq!(eobj.get("ok"), Some(&Json::Bool(false)));
        let diag = eobj.get("diagnostics").unwrap().as_obj().unwrap();
        let offenders = diag.get("offenders").unwrap().as_arr().unwrap();
        assert_eq!(offenders.len(), 3);
        assert_eq!(
            offenders[0]
                .as_obj()
                .unwrap()
                .get("violation")
                .and_then(Json::as_str),
            Some("max_count")
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn singularity_anti_stuffing_rejects_oversized_monolith_exceeding_max_lines() {
        let tmp = make_temp_dir("anti_stuff_lines");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src")).unwrap();
        let mut big_file = String::from("export function Monolith() {\n");
        for i in 0..30 {
            big_file.push_str(&format!("  const v{i} = {i};\n"));
        }
        big_file.push_str("  return v0;\n}\n");
        fs::write(repo.join("src/monolith.ts"), &big_file).unwrap();

        let law_path = tmp.join("monolith.law");
        fs::write(
            &law_path,
            r#"law NoMonolithV1
abi contract

sources src = "src/**/*.ts"
universe mods = extract files from src

singularity one_clean_owner on mods
    max_count 1
    max_lines 20
    max_exports 5
"#,
        )
        .unwrap();

        let err = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                root: Some(&repo),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(err.message.contains("max_lines 20"), "{}", err.message);
        assert!(err.message.contains("src/monolith.ts"), "{}", err.message);
        let offenders = err
            .diagnostics
            .unwrap()
            .as_obj()
            .unwrap()
            .get("offenders")
            .unwrap()
            .as_arr()
            .unwrap()
            .to_vec();
        assert_eq!(offenders.len(), 1);
        assert_eq!(
            offenders[0]
                .as_obj()
                .unwrap()
                .get("violation")
                .and_then(Json::as_str),
            Some("max_lines")
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn singularity_anti_stuffing_rejects_god_module_exceeding_max_exports() {
        let tmp = make_temp_dir("anti_stuff_exports");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(
            repo.join("src/god.ts"),
            "export const a = 1;\nexport const b = 2;\nexport const c = 3;\nexport const d = 4;\n",
        )
        .unwrap();

        let law_path = tmp.join("exports.law");
        fs::write(
            &law_path,
            r#"law NoGodBarrelV1
abi contract

sources src = "src/**/*.ts"
universe mods = extract files from src

singularity slim_api on mods
    max_count 1
    max_lines 100
    max_exports 2
"#,
        )
        .unwrap();

        let err = contract::verify_detailed(
            &law_path,
            VerifyOptions {
                root: Some(&repo),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(
            err.message.contains("exports 4 > max_exports 2"),
            "{}",
            err.message
        );
        let offenders = err
            .diagnostics
            .unwrap()
            .as_obj()
            .unwrap()
            .get("offenders")
            .unwrap()
            .as_arr()
            .unwrap()
            .to_vec();
        assert_eq!(
            offenders[0]
                .as_obj()
                .unwrap()
                .get("violation")
                .and_then(Json::as_str),
            Some("max_exports")
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn singularity_works_on_exported_symbols_and_pattern_matches_universes() {
        let tmp = make_temp_dir("syms_and_pats");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(
            repo.join("src/rollup.ts"),
            r#"
export function computeSummaryRollup(rows: number[]) {
  return rows.reduce((a, b) => a + b, 0);
}
export function helperFormat(v: number) {
  return String(v);
}
// router.get("/commented-route", noop)
router.get("/api/summary", computeSummaryRollup);
router.post("/api/recompute", computeSummaryRollup);
"#,
        )
        .unwrap();

        let law_path = tmp.join("arch.law");
        fs::write(
            &law_path,
            r#"law ArchBudgetV1
abi contract

sources src = "src/**/*.ts"
universe rollup_fns = extract exported_symbols from src matching "Rollup$"
universe api_routes = extract pattern_matches from src matching "router\.(get|post)\(\"/"

singularity single_rollup_owner on rollup_fns
    max_count 1
    max_lines 50
    max_exports 4

singularity minimal_routes on api_routes
    max_count 2
    max_lines 50
"#,
        )
        .unwrap();

        let res = contract::verify(&law_path, Some(&repo), None, None, true).unwrap();
        let sings = res
            .as_obj()
            .unwrap()
            .get("singularities")
            .unwrap()
            .as_obj()
            .unwrap();
        assert_eq!(
            sings
                .get("single_rollup_owner")
                .unwrap()
                .as_obj()
                .unwrap()
                .get("count"),
            Some(&Json::Num(1.0))
        );
        assert_eq!(
            sings
                .get("minimal_routes")
                .unwrap()
                .as_obj()
                .unwrap()
                .get("count"),
            Some(&Json::Num(2.0))
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn singularity_max_count_zero_allows_empty_while_nonzero_rejects_vacuous_regex() {
        let tmp = make_temp_dir("zero_vs_vacuous");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(repo.join("src/clean.ts"), "export const ok = true;\n").unwrap();

        let zero_law = tmp.join("zero.law");
        fs::write(
            &zero_law,
            r#"law ZeroLegacyV1
abi contract

sources src = "src/**/*.ts"
universe legacy = extract pattern_matches from src matching "LEGACY_HACK"

singularity no_legacy on legacy
    max_count 0
"#,
        )
        .unwrap();
        contract::verify(&zero_law, Some(&repo), None, None, false).unwrap();

        // Adding a match violates max_count 0
        fs::write(repo.join("src/clean.ts"), "const x = LEGACY_HACK;\n").unwrap();
        let err = contract::verify(&zero_law, Some(&repo), None, None, false).unwrap_err();
        assert!(err.contains("count 1 exceeds max_count 0"), "{err}");

        // Meanwhile max_count 1 with 0 matches must reject as vacuous!
        fs::write(repo.join("src/clean.ts"), "export const ok = true;\n").unwrap();
        let vac_law = tmp.join("vacuous.law");
        fs::write(
            &vac_law,
            r#"law VacuousV1
abi contract

sources src = "src/**/*.ts"
universe missing = extract pattern_matches from src matching "TYPO_NEVER_MATCHES"

singularity one_expected on missing
    max_count 1
"#,
        )
        .unwrap();
        let verr = contract::verify(&vac_law, Some(&repo), None, None, false).unwrap_err();
        assert!(verr.contains("vacuous"), "{verr}");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn singularity_against_and_extends_monotonicity_rejects_loosening_any_cap() {
        let tmp = make_temp_dir("monotonic");
        let base = tmp.join("base.law");
        fs::write(
            &base,
            r#"law SingBaseV1
abi contract

sources src = "src/**/*.ts"
universe mods = extract files from src

singularity core_cap on mods
    max_count 3
    max_lines 400
    max_exports 10
"#,
        )
        .unwrap();

        let tighter = tmp.join("tighter.law");
        fs::write(
            &tighter,
            r#"law SingBaseV2
abi contract
extends base.law

singularity core_cap on mods
    max_count 2
    max_lines 350
    max_exports 8
"#,
        )
        .unwrap();
        contract::verify(&tighter, None, None, Some(&base), false).unwrap();

        let loose_count = tmp.join("loose_count.law");
        fs::write(
            &loose_count,
            r#"law LooseCount
abi contract

sources src = "src/**/*.ts"
universe mods = extract files from src

singularity core_cap on mods
    max_count 4
    max_lines 400
    max_exports 10
"#,
        )
        .unwrap();
        let e1 = contract::verify(&loose_count, None, None, Some(&base), false).unwrap_err();
        assert!(e1.contains("weakened max_count"), "{e1}");

        let loose_lines = tmp.join("loose_lines.law");
        fs::write(
            &loose_lines,
            r#"law LooseLines
abi contract

sources src = "src/**/*.ts"
universe mods = extract files from src

singularity core_cap on mods
    max_count 3
    max_lines 500
    max_exports 10
"#,
        )
        .unwrap();
        let e2 = contract::verify(&loose_lines, None, None, Some(&base), false).unwrap_err();
        assert!(e2.contains("weakened max_lines"), "{e2}");

        let drop_exports = tmp.join("drop_exports.law");
        fs::write(
            &drop_exports,
            r#"law DropExports
abi contract

sources src = "src/**/*.ts"
universe mods = extract files from src

singularity core_cap on mods
    max_count 3
    max_lines 400
"#,
        )
        .unwrap();
        let e3 = contract::verify(&drop_exports, None, None, Some(&base), false).unwrap_err();
        assert!(e3.contains("dropped max_exports"), "{e3}");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn downward_ratchet_tightens_singularity_max_count_and_preserves_anti_stuffing_caps() {
        let tmp = make_temp_dir("ratchet_sing");
        let repo = tmp.join("repo");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("src/surfaces")).unwrap();
        fs::create_dir_all(&specs).unwrap();

        fs::write(
            repo.join("src/surfaces/One.tsx"),
            "export function One() { return 1; }\n",
        )
        .unwrap();
        fs::write(
            repo.join("src/surfaces/Two.tsx"),
            "export function Two() { return 2; }\n",
        )
        .unwrap();

        let v1 = specs.join("arch_v1.law");
        fs::write(
            &v1,
            r#"law ArchV1
abi contract

sources ui = "src/surfaces/**/*.tsx"
universe surfaces = extract files from ui

singularity surface_cap on surfaces
    max_count 4
    max_lines 300
    max_exports 6
"#,
        )
        .unwrap();

        let v2 = specs.join("arch_v2.law");
        let report = ratchet::run(&v1, &v2, None, Some(&repo), None, false).unwrap();
        assert_eq!(report.next_name, "ArchV2");
        assert_eq!(report.tightened.len(), 1);
        assert_eq!(report.tightened[0].key, "singularity:surface_cap");
        assert_eq!(report.tightened[0].new_expr, "max_count 2");

        let emitted = fs::read_to_string(&v2).unwrap();
        assert!(emitted.contains("extends arch_v1.law"), "{emitted}");
        assert!(emitted.contains("max_count 2"), "{emitted}");

        // Loaded child contract inherits max_lines 300 and max_exports 6 from parent!
        let loaded = contract::Contract::load(&v2).unwrap();
        let cap = loaded.singularities.get("surface_cap").unwrap();
        assert_eq!(cap.max_count, 2);
        assert_eq!(cap.max_lines, Some(300));
        assert_eq!(cap.max_exports, Some(6));

        // Adding a 3rd file now FAILS the ratcheted v2 contract!
        fs::write(
            repo.join("src/surfaces/Three.tsx"),
            "export function Three() { return 3; }\n",
        )
        .unwrap();
        let err = contract::verify(&v2, Some(&repo), None, Some(&v1), false).unwrap_err();
        assert!(err.contains("count 3 exceeds max_count 2"), "{err}");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn downward_ratchet_tightens_universe_size_le_and_preserves_upward_coverage_ratchets() {
        let tmp = make_temp_dir("ratchet_usize");
        let repo = tmp.join("repo");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::create_dir_all(&specs).unwrap();
        fs::write(repo.join("src/a.ts"), "export const a = 1;\n").unwrap();
        fs::write(repo.join("src/b.ts"), "export const b = 2;\n").unwrap();
        fs::write(repo.join("src/c.ts"), "export const c = 3;\n").unwrap();
        fs::write(
            repo.join("registry.json"),
            r#"{"entries":[
                {"file":"src/a.ts","symbol":"src/a.ts","status":"covered","evidence":"unit-a"},
                {"file":"src/b.ts","symbol":"src/b.ts","status":"covered","evidence":"unit-b"},
                {"file":"src/c.ts","symbol":"src/c.ts","status":"covered","evidence":"unit-c"}
            ]}"#,
        )
        .unwrap();

        let v1 = specs.join("simplify_v1.law");
        fs::write(
            &v1,
            r#"law SimplifyV1
abi contract

sources src = "src/**/*.ts"
universe mods = extract files from src
json reg = "registry.json"

complete mod_closure on mods
    using reg
    min_tier empirical
    max_gaps 0

ratchet module_ceiling = universe_size(mods) >= 1 and universe_size(mods) <= 5
reject  module_ceiling: universe_size(mods) = 6

ratchet direct_ceiling = universe_size(mods) <= 5
reject  direct_ceiling: universe_size(mods) = 6

ratchet cov = covered_ratio(mods) >= 0.8
reject  cov: covered_ratio(mods) = 0.0

measure zero_gaps = gap_count(mods) == 0
reject  zero_gaps: gap_count(mods) = 1
"#,
        )
        .unwrap();

        let v2 = specs.join("simplify_v2.law");
        let report = ratchet::run(&v1, &v2, None, Some(&repo), None, false).unwrap();
        assert_eq!(report.next_name, "SimplifyV2");
        let emitted = fs::read_to_string(&v2).unwrap();
        assert!(
            emitted.contains(
                "ratchet module_ceiling = universe_size(mods) >= 1 and universe_size(mods) <= 3"
            ),
            "{emitted}"
        );
        assert!(
            emitted.contains("ratchet direct_ceiling = universe_size(mods) <= 3"),
            "{emitted}"
        );
        assert!(
            emitted.contains("ratchet cov = covered_ratio(mods) >= 1"),
            "{emitted}"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn law_brief_renders_live_singularity_ceilings_trace_and_race_rules_compactly() {
        let tmp = make_temp_dir("brief_v23");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(
            repo.join("src/a.tsx"),
            "export function A() {\n  const t = setTimeout(() => location.replace('/'), 5000);\n  window.addEventListener('pagehide', () => clearTimeout(t));\n  return null;\n}\n",
        )
        .unwrap();
        fs::write(
            repo.join("src/b.tsx"),
            "export function B() { return null; }\n",
        )
        .unwrap();
        fs::write(
            repo.join("src/c.tsx"),
            "export function C() { return null; }\n",
        )
        .unwrap();

        let law_path = tmp.join("brief.law");
        fs::write(
            &law_path,
            r#"law SteeringWheelV1
abi contract

sources ui = "src/**/*.tsx"
universe ui_files = extract files from ui
universe ui_races = extract async_races from ui

singularity surface_cap on ui_files
    max_count 2
    max_lines 400
    max_exports 8

race ui_timing on ui_races {
    min_fallback_ms >= 4500
    require_cancel_on ["pagehide"]
}

trace ui_runtime
    assert max(events.overflow_px) <= 0
    assert p95(events.lead_reply_ms) <= 3000

forbid call no_eval = "eval" in ui
"#,
        )
        .unwrap();

        let brief = contract::format_brief(&law_path, Some(&repo), None).unwrap();
        assert!(brief.contains("SINGULARITY CEILINGS"), "{brief}");
        assert!(brief.contains("live 3/2 [OVER]"), "{brief}");
        assert!(brief.contains("max_lines 400, max_exports 8"), "{brief}");
        assert!(brief.contains("RACE PREVENTION OBLIGATIONS"), "{brief}");
        assert!(brief.contains("RUNTIME TRACE INVARIANTS"), "{brief}");
        assert!(brief.contains("max(events.overflow_px) <= 0"), "{brief}");
        assert!(
            brief.contains("p95(events.lead_reply_ms) <= 3000"),
            "{brief}"
        );
        assert!(brief.contains("FORBIDDEN SHORTCUTS"), "{brief}");
        // Compact token budget check (< 400 tokens ~ < 1600 chars)
        assert!(
            brief.len() < 1600,
            "brief too verbose ({} chars):\n{brief}",
            brief.len()
        );

        let _ = fs::remove_dir_all(&tmp);
    }
}
