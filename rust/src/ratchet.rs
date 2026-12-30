//! Automatic monotonic contract ratcheting (`law ratchet`).
//!
//! Evaluates a base `abi contract` file live against a workspace, tightens any
//! numeric `ratchet` bounds where the live measurement strictly beat the old
//! threshold, emits a child `.law` file with `extends`, and self-verifies it
//! against `--against <base.law>` before writing.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

use crate::contract::{self, Contract};
use crate::expr::{self, ArithOp, CmpOp, Expr, Scalar, Val};
use crate::json::Json;

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct TightenedRule {
    pub key: String,
    pub old_expr: String,
    pub new_expr: String,
    pub live_value: f64,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct RatchetReport {
    pub base_name: String,
    pub next_name: String,
    pub out_path: PathBuf,
    pub tightened: Vec<TightenedRule>,
    pub unchanged: Vec<String>,
}

/// Derive the next contract name by incrementing a trailing `V<n>` suffix
/// (e.g. `PipelineV9` -> `PipelineV10`), or appending `V2`.
pub fn derive_next_name(base_name: &str) -> String {
    let bytes = base_name.as_bytes();
    let mut digit_start = bytes.len();
    while digit_start > 0 && bytes[digit_start - 1].is_ascii_digit() {
        digit_start -= 1;
    }
    if digit_start < bytes.len() && digit_start > 0 && bytes[digit_start - 1] == b'V' {
        if let Ok(n) = base_name[digit_start..].parse::<u64>() {
            return format!("{}V{}", &base_name[..digit_start - 1], n + 1);
        }
    }
    format!("{base_name}V2")
}

/// Compute a clean relative path from directory `from_dir` to file `to_file`.
pub fn relative_path(from_dir: &Path, to_file: &Path) -> PathBuf {
    let from_comps: Vec<Component<'_>> = from_dir.components().collect();
    let to_comps: Vec<Component<'_>> = to_file.components().collect();

    let mut common = 0usize;
    while common < from_comps.len()
        && common < to_comps.len()
        && from_comps[common] == to_comps[common]
    {
        common += 1;
    }

    let mut rel = PathBuf::new();
    for comp in &from_comps[common..] {
        if matches!(comp, Component::Normal(_)) {
            rel.push("..");
        }
    }
    for comp in &to_comps[common..] {
        rel.push(comp.as_os_str());
    }
    if rel.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        rel
    }
}

fn flip_cmp(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
        CmpOp::Eq => CmpOp::Eq,
        CmpOp::Ne => CmpOp::Ne,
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

fn arith_op_str(op: ArithOp) -> &'static str {
    match op {
        ArithOp::Add => "+",
        ArithOp::Sub => "-",
        ArithOp::Mul => "*",
        ArithOp::Div => "/",
    }
}

fn format_expr(e: &Expr) -> String {
    format_expr_inner(e, false)
}

fn format_expr_inner(e: &Expr, need_parens: bool) -> String {
    match e {
        Expr::Lit(Scalar::Num(_, raw)) => raw.clone(),
        Expr::Lit(Scalar::Bool(b)) => if *b { "true" } else { "false" }.to_string(),
        Expr::Lit(Scalar::Str(s)) => format!("{s:?}"),
        Expr::Var(name) => name.clone(),
        Expr::Not(inner) => format!("not {}", format_expr_inner(inner, true)),
        Expr::Neg(inner) => match inner.as_ref() {
            Expr::Var(_) | Expr::Lit(_) => format!("-{}", format_expr_inner(inner, false)),
            _ => format!("-({})", format_expr_inner(inner, false)),
        },
        Expr::BinArith(op, lhs, rhs) => {
            let body = format!(
                "{} {} {}",
                format_expr_inner(lhs, true),
                arith_op_str(*op),
                format_expr_inner(rhs, true)
            );
            if need_parens {
                format!("({body})")
            } else {
                body
            }
        }
        Expr::Cmp(op, lhs, rhs) => {
            let body = format!(
                "{} {} {}",
                format_expr_inner(lhs, true),
                cmp_op_str(*op),
                format_expr_inner(rhs, true)
            );
            if need_parens {
                format!("({body})")
            } else {
                body
            }
        }
        Expr::And(items) => {
            let parts: Vec<String> = items.iter().map(|x| format_expr_inner(x, true)).collect();
            let body = parts.join(" and ");
            if need_parens {
                format!("({body})")
            } else {
                body
            }
        }
        Expr::Or(items) => {
            let parts: Vec<String> = items.iter().map(|x| format_expr_inner(x, true)).collect();
            let body = parts.join(" or ");
            if need_parens {
                format!("({body})")
            } else {
                body
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            let body = format!(
                "{} if {} else {}",
                format_expr_inner(then_br, true),
                format_expr_inner(cond, true),
                format_expr_inner(else_br, true)
            );
            if need_parens {
                format!("({body})")
            } else {
                body
            }
        }
    }
}

fn format_scalar(s: &Scalar) -> String {
    match s {
        Scalar::Num(_, raw) => raw.clone(),
        Scalar::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Scalar::Str(v) => format!("{v:?}"),
    }
}

fn trim_decimal_zeros(mut s: String) -> String {
    if s.contains('.') {
        while s.ends_with('0') {
            s.pop();
        }
        if s.ends_with('.') {
            s.pop();
        }
    }
    if s == "-0" {
        "0".to_string()
    } else {
        s
    }
}

fn format_num_for_law(val: f64, op: CmpOp, old_bound: f64) -> Result<String, String> {
    if !val.is_finite() {
        return Err("cannot ratchet non-finite measurement".into());
    }
    if val == 0.0 {
        return Ok("0".to_string());
    }
    let raw = if val.fract() == 0.0 && val.abs() < 1e15 {
        format!("{val:.0}")
    } else {
        format!("{val}")
    };
    let frac_len = raw.split_once('.').map(|(_, f)| f.len()).unwrap_or(0);
    if frac_len <= 12
        && expr::parse_scalar_literal(&raw).is_ok()
        && expr::decimal_to_smt_real(&raw).is_ok()
    {
        return Ok(raw);
    }

    // High-precision float: round conservatively toward old_bound so the tightened
    // bound remains both satisfied by `val` and strictly tighter than `old_bound`.
    for decimals in [9u32, 12u32] {
        let scale = 10_f64.powi(decimals as i32);
        let rounded = match op {
            CmpOp::Ge | CmpOp::Gt => (val * scale).floor() / scale,
            CmpOp::Le | CmpOp::Lt => (val * scale).ceil() / scale,
            _ => val,
        };
        let strictly_better = match op {
            CmpOp::Ge | CmpOp::Gt => rounded > old_bound,
            CmpOp::Le | CmpOp::Lt => rounded < old_bound,
            _ => false,
        };
        if !strictly_better {
            continue;
        }
        let formatted = trim_decimal_zeros(format!("{rounded:.prec$}", prec = decimals as usize));
        if expr::parse_scalar_literal(&formatted).is_ok()
            && expr::decimal_to_smt_real(&formatted).is_ok()
        {
            return Ok(formatted);
        }
    }

    Err(format!(
        "cannot represent ratcheted value {val} as exact decimal"
    ))
}

fn json_measurements_to_vals(m: Option<&Json>) -> BTreeMap<String, Val> {
    let mut vals = BTreeMap::new();
    let Some(Json::Obj(obj)) = m else {
        return vals;
    };
    for (k, v) in obj {
        match v {
            Json::Num(n) => {
                vals.insert(k.clone(), Val::Num(*n));
            }
            Json::Bool(b) => {
                vals.insert(k.clone(), Val::Bool(*b));
            }
            Json::Str(s) => {
                vals.insert(k.clone(), Val::Str(s.clone()));
            }
            _ => {}
        }
    }
    vals
}

pub fn run(
    base_path: &Path,
    out_path: &Path,
    next_name: Option<&str>,
    root: Option<&Path>,
    artifacts: Option<&Path>,
    force: bool,
) -> Result<RatchetReport, String> {
    if out_path.exists() && !force {
        return Err(format!(
            "output file already exists: {} (pass --force to overwrite)",
            out_path.display()
        ));
    }

    let canon_base = fs::canonicalize(base_path)
        .map_err(|e| format!("cannot read contract {}: {e}", base_path.display()))?;

    if out_path.exists() {
        if let Ok(canon_out) = fs::canonicalize(out_path) {
            if canon_out == canon_base {
                return Err("output path cannot be the same as base contract".into());
            }
        }
    }

    // 1. Evaluate base contract live (fail closed if static proof or workspace fails)
    let eval_root = root.unwrap_or_else(|| Path::new("."));
    let base_contract = Contract::load(&canon_base)?;
    let _ = base_contract.prove_static(None)?;
    let live = base_contract.evaluate_workspace(eval_root, artifacts)?;

    // 2. Determine child contract name
    let derived_name = match next_name {
        Some(n) => n.to_string(),
        None => derive_next_name(&base_contract.name),
    };

    // 3. Ensure output parent exists and compute relative `extends` path
    let out_dir_raw = out_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(out_dir_raw).map_err(|e| {
        format!(
            "cannot create output directory {}: {e}",
            out_dir_raw.display()
        )
    })?;
    let canon_out_dir = fs::canonicalize(out_dir_raw).map_err(|e| {
        format!(
            "cannot resolve output directory {}: {e}",
            out_dir_raw.display()
        )
    })?;
    if let Some(fname) = out_path.file_name() {
        if canon_out_dir.join(fname) == canon_base {
            return Err("output path cannot be the same as base contract".into());
        }
    }

    let rel_base = relative_path(&canon_out_dir, &canon_base);
    let rel_base_str = rel_base.to_string_lossy().to_string();
    if rel_base_str.is_empty() || rel_base_str.contains(char::is_whitespace) {
        return Err(format!(
            "invalid relative extends path {rel_base_str:?} (must be non-empty without whitespace)"
        ));
    }

    // 4. Tighten numeric ratchets where live measurement strictly beat old threshold
    let mut tightened = Vec::new();
    let mut unchanged = Vec::new();
    let mut body_lines = Vec::new();

    for (key, spec) in &base_contract.checks {
        if spec.kind != "ratchet" {
            continue;
        }
        let vals = json_measurements_to_vals(live.measurements.get(key));
        let tightened_expr: Option<(String, f64)> = match &spec.expr {
            Expr::Cmp(op, lhs, rhs) => {
                let parsed_cmp: Option<(CmpOp, &Expr, f64)> = match (lhs.as_ref(), rhs.as_ref()) {
                    (_, Expr::Lit(Scalar::Num(bound, _))) => Some((*op, lhs.as_ref(), *bound)),
                    (Expr::Lit(Scalar::Num(bound, _)), _) => {
                        Some((flip_cmp(*op), rhs.as_ref(), *bound))
                    }
                    _ => None,
                };
                if let Some((op, lhs_expr, old_bound)) = parsed_cmp {
                    match expr::eval(lhs_expr, &vals)? {
                        Val::Num(live_val) if live_val.is_finite() => {
                            let next = match op {
                                CmpOp::Ge | CmpOp::Gt if live_val > old_bound => {
                                    Some((CmpOp::Ge, live_val))
                                }
                                CmpOp::Le | CmpOp::Lt if live_val < old_bound => {
                                    Some((CmpOp::Le, live_val))
                                }
                                _ => None,
                            };
                            if let Some((new_op, new_bound)) = next {
                                let new_bound_str =
                                    format_num_for_law(new_bound, new_op, old_bound)?;
                                let lhs_str = format_expr(lhs_expr);
                                Some((
                                    format!("{lhs_str} {} {new_bound_str}", cmp_op_str(new_op)),
                                    live_val,
                                ))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            }
            // Conjunctive anti-vacuity + downward simplification ratchet:
            // e.g. `universe_size(u) >= 1 and universe_size(u) <= 16` ->
            // preserves `universe_size(u) >= 1` while tightening `<= 16` downward to `<= 12`!
            Expr::And(items) => {
                let mut rebuilt = Vec::with_capacity(items.len());
                let mut any_tightened = false;
                let mut tightened_live = 0.0_f64;
                for item in items {
                    if let Expr::Cmp(op, lhs, rhs) = item {
                        let parsed = match (lhs.as_ref(), rhs.as_ref()) {
                            (_, Expr::Lit(Scalar::Num(bound, _))) => {
                                Some((*op, lhs.as_ref(), *bound))
                            }
                            (Expr::Lit(Scalar::Num(bound, _)), _) => {
                                Some((flip_cmp(*op), rhs.as_ref(), *bound))
                            }
                            _ => None,
                        };
                        if let Some((cmp_op, lhs_expr, old_bound)) = parsed {
                            if matches!(cmp_op, CmpOp::Le | CmpOp::Lt) {
                                if let Val::Num(live_val) = expr::eval(lhs_expr, &vals)? {
                                    if live_val.is_finite() && live_val < old_bound {
                                        let new_bound_str =
                                            format_num_for_law(live_val, CmpOp::Le, old_bound)?;
                                        rebuilt.push(format!(
                                            "{} <= {new_bound_str}",
                                            format_expr(lhs_expr)
                                        ));
                                        any_tightened = true;
                                        tightened_live = live_val;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                    rebuilt.push(format_expr(item));
                }
                if any_tightened {
                    Some((rebuilt.join(" and "), tightened_live))
                } else {
                    None
                }
            }
            _ => None,
        };

        let Some((new_expr_str, live_val)) = tightened_expr else {
            unchanged.push(key.clone());
            continue;
        };

        let reject_map = base_contract
            .rejects
            .get(key)
            .ok_or_else(|| format!("base contract missing reject for ratchet {key}"))?;
        let reject_items: Vec<String> = reject_map
            .iter()
            .map(|(field, scalar)| format!("{field} = {}", format_scalar(scalar)))
            .collect();

        body_lines.push(format!("ratchet {key} = {new_expr_str}"));
        body_lines.push(format!("reject {key}: {}", reject_items.join(", ")));
        body_lines.push(String::new());

        tightened.push(TightenedRule {
            key: key.clone(),
            old_expr: spec.expr_src.clone(),
            new_expr: new_expr_str,
            live_value: live_val,
        });
    }

    // 4b. Auto-tighten `complete` max_gaps and max_waivers when live run strictly beats parent bounds
    for (key, cspec) in &base_contract.completes {
        let Some(res) = live.completeness_results.get(key) else {
            unchanged.push(key.clone());
            continue;
        };
        let tighten_gaps = res.gap_count < cspec.max_gaps;
        let tighten_waivers = res.waived_count < cspec.max_waivers;
        if !tighten_gaps && !tighten_waivers {
            unchanged.push(key.clone());
            continue;
        }
        body_lines.push(format!("complete {key} on {}", cspec.universe));
        let mut old_parts = Vec::new();
        let mut new_parts = Vec::new();
        if tighten_waivers {
            body_lines.push(format!("    max_waivers {}", res.waived_count));
            old_parts.push(format!("max_waivers {}", cspec.max_waivers));
            new_parts.push(format!("max_waivers {}", res.waived_count));
        }
        if tighten_gaps {
            body_lines.push(format!("    max_gaps {}", res.gap_count));
            old_parts.push(format!("max_gaps {}", cspec.max_gaps));
            new_parts.push(format!("max_gaps {}", res.gap_count));
        }
        body_lines.push(String::new());
        tightened.push(TightenedRule {
            key: format!("complete:{key}"),
            old_expr: old_parts.join(", "),
            new_expr: new_parts.join(", "),
            live_value: res.covered_ratio(),
        });
    }

    // 4c. Auto-tighten `race` max_unfenced / max_unpaired downward when live run beats parent bounds
    for (key, rspec) in &base_contract.races {
        let Some(res) = live.race_results.get(key) else {
            unchanged.push(key.clone());
            continue;
        };
        let tighten_unfenced = rspec
            .max_unfenced
            .is_some_and(|bound| res.unfenced_count < bound);
        let tighten_unpaired = rspec
            .max_unpaired
            .is_some_and(|bound| res.unpaired_count < bound);
        if !tighten_unfenced && !tighten_unpaired {
            unchanged.push(key.clone());
            continue;
        }
        body_lines.push(format!("race {key} on {} {{", rspec.universe));
        let mut old_parts = Vec::new();
        let mut new_parts = Vec::new();
        if tighten_unfenced {
            let old_u = rspec.max_unfenced.unwrap();
            body_lines.push(format!("  max_unfenced <= {}", res.unfenced_count));
            old_parts.push(format!("max_unfenced <= {old_u}"));
            new_parts.push(format!("max_unfenced <= {}", res.unfenced_count));
        }
        if tighten_unpaired {
            let old_p = rspec.max_unpaired.unwrap();
            body_lines.push(format!("  max_unpaired <= {}", res.unpaired_count));
            old_parts.push(format!("max_unpaired <= {old_p}"));
            new_parts.push(format!("max_unpaired <= {}", res.unpaired_count));
        }
        body_lines.push("}".to_string());
        body_lines.push(String::new());
        tightened.push(TightenedRule {
            key: format!("race:{key}"),
            old_expr: old_parts.join(", "),
            new_expr: new_parts.join(", "),
            live_value: res.unfenced_count as f64,
        });
    }

    // 4d. Auto-tighten `singularity` `max_count` downward when the codebase shrinks (`M < N`),
    // preserving inherited anti-stuffing `max_lines` and `max_exports` via `extends`.
    for (key, sspec) in &base_contract.singularities {
        let Some(res) = live.singularity_results.get(key) else {
            unchanged.push(key.clone());
            continue;
        };
        if res.count >= sspec.max_count {
            unchanged.push(key.clone());
            continue;
        }
        body_lines.push(format!("singularity {key} on {}", sspec.universe));
        body_lines.push(format!("    max_count {}", res.count));
        body_lines.push(String::new());
        tightened.push(TightenedRule {
            key: format!("singularity:{key}"),
            old_expr: format!("max_count {}", sspec.max_count),
            new_expr: format!("max_count {}", res.count),
            live_value: res.count as f64,
        });
    }

    let mut content = format!("law {derived_name}\nabi contract\nextends {rel_base_str}\n\n");
    if body_lines.is_empty() {
        content.push_str("# All ratchets already at live bounds; no overrides emitted.\n");
    } else {
        content.push_str(&body_lines.join("\n"));
    }

    // 5. Self-verify in a sibling temp file against `--against <base.law>` before touching `out_path`
    let tmp_name = format!(".ratchet_tmp_{}.law", std::process::id());
    let tmp_path = canon_out_dir.join(tmp_name);
    fs::write(&tmp_path, content.as_bytes()).map_err(|e| {
        format!(
            "cannot write temporary contract {}: {e}",
            tmp_path.display()
        )
    })?;

    let verify_res = contract::verify(
        &tmp_path,
        Some(eval_root),
        artifacts,
        Some(&canon_base),
        false,
    );
    if let Err(e) = verify_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("self-verification against base failed: {e}"));
    }

    if let Err(e) = fs::rename(&tmp_path, out_path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "cannot write ratcheted contract {}: {e}",
            out_path.display()
        ));
    }

    Ok(RatchetReport {
        base_name: base_contract.name,
        next_name: derived_name,
        out_path: out_path.to_path_buf(),
        tightened,
        unchanged,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn make_temp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("law_ratchet_{tag}_{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn derives_next_version_name() {
        assert_eq!(derive_next_name("PipelineV9"), "PipelineV10");
        assert_eq!(derive_next_name("WidgetV1"), "WidgetV2");
        assert_eq!(derive_next_name("Widget"), "WidgetV2");
        assert_eq!(derive_next_name("Spec2"), "Spec2V2");
    }

    #[test]
    fn tightens_bounds_and_self_verifies() {
        let tmp = make_temp_dir("tighten");
        let repo = tmp.join("repo");
        let arts = tmp.join("arts");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::create_dir_all(&arts).unwrap();
        fs::create_dir_all(&specs).unwrap();

        fs::write(repo.join("src/lib.rs"), "pub fn ok() -> i32 { 1 }\n").unwrap();
        fs::write(
            arts.join("receipt.json"),
            r#"{"leaf_count": 10, "uv_p95": 7.42, "exact_ok": 1, "flag": true}"#,
        )
        .unwrap();

        let base_law = specs.join("pipeline_v9.law");
        fs::write(
            &base_law,
            r#"law PipelineV9
abi contract

sources code = "src/**/*.rs"
json receipt = "@artifacts/receipt.json"

ratchet leaves = receipt.leaf_count >= 7
reject leaves: receipt.leaf_count = 3

ratchet uv = receipt.uv_p95 <= 10.0
reject uv: receipt.uv_p95 = 12.5

ratchet exact = receipt.exact_ok == 1
reject exact: receipt.exact_ok = 0

ratchet flag = receipt.flag == true
reject flag: receipt.flag = false
"#,
        )
        .unwrap();

        let next_law = specs.join("pipeline_v10.law");
        let report = run(&base_law, &next_law, None, Some(&repo), Some(&arts), false).unwrap();
        assert_eq!(report.base_name, "PipelineV9");
        assert_eq!(report.next_name, "PipelineV10");
        assert_eq!(report.tightened.len(), 2);
        assert_eq!(report.unchanged.len(), 2);

        let emitted = fs::read_to_string(&next_law).unwrap();
        assert!(emitted.contains("law PipelineV10"));
        assert!(emitted.contains("extends pipeline_v9.law"));
        assert!(emitted.contains("ratchet leaves = receipt.leaf_count >= 10"));
        assert!(emitted.contains("ratchet uv = receipt.uv_p95 <= 7.42"));
        assert!(!emitted.contains("ratchet exact"));
        assert!(!emitted.contains("ratchet flag"));

        // Refuses overwrite without --force
        let err = run(&base_law, &next_law, None, Some(&repo), Some(&arts), false).unwrap_err();
        assert!(err.contains("--force"));

        // Overwrite succeeds with --force
        let report2 = run(
            &base_law,
            &next_law,
            Some("CustomName"),
            Some(&repo),
            Some(&arts),
            true,
        )
        .unwrap();
        assert_eq!(report2.next_name, "CustomName");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn fails_closed_when_base_contract_fails() {
        let tmp = make_temp_dir("fail_closed");
        let repo = tmp.join("repo");
        let arts = tmp.join("arts");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::create_dir_all(&arts).unwrap();
        fs::create_dir_all(&specs).unwrap();

        fs::write(repo.join("src/lib.rs"), "pub fn ok() -> i32 { 1 }\n").unwrap();
        fs::write(arts.join("receipt.json"), r#"{"leaf_count": 4}"#).unwrap();

        let base_law = specs.join("base.law");
        fs::write(
            &base_law,
            r#"law BaseV1
abi contract

sources code = "src/**/*.rs"
json receipt = "@artifacts/receipt.json"

ratchet leaves = receipt.leaf_count >= 7
reject leaves: receipt.leaf_count = 3
"#,
        )
        .unwrap();

        let next_law = specs.join("next.law");
        let err = run(&base_law, &next_law, None, Some(&repo), Some(&arts), false).unwrap_err();
        assert!(err.contains("failed"));
        assert!(!next_law.exists());

        let _ = fs::remove_dir_all(&tmp);
    }
}
