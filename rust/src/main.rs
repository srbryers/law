mod arm64;
mod calls;
mod complete;
mod contract;
mod css_ui;
mod expr;
mod fast_smt;
mod fp;
mod grid;
mod init;
mod json;
mod lexer;
mod paths;
mod pattern;
mod png;
mod policy;
mod races;
mod ratchet;
mod sha256;
mod singularity;
mod trace;
mod universe;
mod v1;

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

use json::Json;

fn is_contract_abi(source: &str) -> bool {
    source.lines().any(|raw| {
        let line = raw.split('#').next().unwrap_or("").trim();
        line == "abi contract"
    })
}

fn is_fp_abi(source: &str) -> bool {
    source.lines().any(|raw| {
        let line = raw.split('#').next().unwrap_or("").trim();
        line.starts_with("abi f64 ")
    })
}

fn is_schedule_abi(source: &str) -> bool {
    source.lines().any(|raw| {
        let line = raw.split('#').next().unwrap_or("").trim();
        line.starts_with("abi schedule ")
    })
}

fn is_decision_abi(source: &str) -> bool {
    source.lines().any(|raw| {
        let line = raw.split('#').next().unwrap_or("").trim();
        line.starts_with("abi decision ")
    })
}

fn is_calls_abi(source: &str) -> bool {
    source.lines().any(|raw| {
        let line = raw.split('#').next().unwrap_or("").trim();
        line.starts_with("abi calls ")
    })
}

fn is_scan_abi(source: &str) -> bool {
    source.lines().any(|raw| {
        let line = raw.split('#').next().unwrap_or("").trim();
        line.starts_with("abi scan ")
    })
}

fn usage() -> &'static str {
    "Usage:\n  law <file.law|dir> [--root <dir>] [--artifacts <dir>] [--against <base.law>] [--trace <json>] [--strict-trace] [--binary <bin>] [--json]\n  law --all [--root <dir>] [--artifacts <dir>] [--json]\n  law brief <contract.law|dir|--all> [--root <dir>] [--artifacts <dir>]\n  law init [dir] [--name <ContractName>] [--hooks] [--force]\n  law ratchet <base.law> --out <next.law> [--name <NextName>] [--root <dir>] [--artifacts <dir>] [--force]"
}

fn run_init(args: &[String]) -> ! {
    let mut dir: Option<PathBuf> = None;
    let mut name: Option<String> = None;
    let mut hooks = false;
    let mut force = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--name" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("Law failed: --name requires a value\n{}", usage());
                    process::exit(2);
                };
                name = Some(v.clone());
            }
            "--hooks" => {
                hooks = true;
            }
            "--force" => {
                force = true;
            }
            arg if arg.starts_with("--") => {
                eprintln!("Law failed: unknown flag {arg}\n{}", usage());
                process::exit(2);
            }
            arg => {
                if dir.is_some() {
                    eprintln!("Law failed: unexpected positional argument {arg}");
                    process::exit(2);
                }
                dir = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    let target = dir.unwrap_or_else(|| PathBuf::from("."));
    match init::run(&target, name.as_deref(), hooks, force) {
        Ok(res) => {
            println!(
                "Initialized {} ({} stack) -> {}",
                res.contract_name,
                res.stack.label(),
                res.contract_path.display()
            );
            for p in &res.created_files {
                if p != &res.contract_path {
                    println!("  created {}", p.display());
                }
            }
            for p in &res.skipped_files {
                println!(
                    "  skipped {} (exists; pass --force to overwrite)",
                    p.display()
                );
            }
            if res.ui_kit_detected {
                println!("  UI-Kit detected -> added Kit-First forbids + specs/ui_fit_trace.law");
            }
            if hooks {
                println!("Hook & pre-build wiring:");
                println!("  git hooks: git config core.hooksPath .githooks");
                println!("  pre-build: {}", init::prebuild_wiring(res.stack));
            }
            println!(
                "Next: law {} --root {}",
                res.contract_path.display(),
                target.display()
            );
            process::exit(0);
        }
        Err(e) => {
            eprintln!("Law failed: {e}");
            process::exit(1);
        }
    }
}

fn run_ratchet_cli(args: &[String]) {
    let mut base_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut next_name: Option<String> = None;
    let mut root: Option<PathBuf> = None;
    let mut artifacts: Option<PathBuf> = None;
    let mut force = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("Law failed: --out requires a path\n{}", usage());
                    process::exit(2);
                };
                out_path = Some(PathBuf::from(v));
            }
            "--name" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("Law failed: --name requires a value\n{}", usage());
                    process::exit(2);
                };
                next_name = Some(v.clone());
            }
            "--root" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("Law failed: --root requires a directory\n{}", usage());
                    process::exit(2);
                };
                root = Some(PathBuf::from(v));
            }
            "--artifacts" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("Law failed: --artifacts requires a directory\n{}", usage());
                    process::exit(2);
                };
                artifacts = Some(PathBuf::from(v));
            }
            "--force" => {
                force = true;
            }
            arg if arg.starts_with("--") => {
                eprintln!("Law failed: unknown flag {arg}\n{}", usage());
                process::exit(2);
            }
            arg => {
                if base_path.is_some() {
                    eprintln!("Law failed: unexpected positional argument {arg}");
                    process::exit(2);
                }
                base_path = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    let Some(base) = base_path else {
        eprintln!("Law failed: missing <base.law>\n{}", usage());
        process::exit(2);
    };
    let Some(out) = out_path else {
        eprintln!("Law failed: missing --out <next.law>\n{}", usage());
        process::exit(2);
    };

    match ratchet::run(
        &base,
        &out,
        next_name.as_deref(),
        root.as_deref(),
        artifacts.as_deref(),
        force,
    ) {
        Ok(report) => {
            println!(
                "{} -> {} ({} tightened, {} unchanged) · wrote {} · verified against {}",
                report.base_name,
                report.next_name,
                report.tightened.len(),
                report.unchanged.len(),
                report.out_path.display(),
                base.display()
            );
            for rule in &report.tightened {
                println!(
                    "  ratchet {}: {} -> {} (live {})",
                    rule.key, rule.old_expr, rule.new_expr, rule.live_value
                );
            }
        }
        Err(e) => {
            eprintln!("Law failed: {e}");
            process::exit(1);
        }
    }
}

fn main() {
    let raw_args: Vec<String> = env::args().skip(1).collect();
    if raw_args.is_empty() || raw_args.iter().any(|a| a == "-h" || a == "--help") {
        eprintln!("{}", usage());
        process::exit(if raw_args.is_empty() { 2 } else { 0 });
    }

    if raw_args.first().map(String::as_str) == Some("init") {
        run_init(&raw_args[1..]);
    }

    if raw_args.first().map(String::as_str) == Some("ratchet") {
        run_ratchet_cli(&raw_args[1..]);
        return;
    }

    let brief_mode = raw_args.first().map(String::as_str) == Some("brief");
    let parse_args: &[String] = if brief_mode {
        &raw_args[1..]
    } else {
        &raw_args[..]
    };

    let mut law_path: Option<PathBuf> = None;
    let mut all_mode = false;
    let mut root: Option<PathBuf> = None;
    let mut artifacts: Option<PathBuf> = None;
    let mut against: Option<PathBuf> = None;
    let mut trace: Option<PathBuf> = None;
    let mut strict_trace = false;
    let mut binary: Option<PathBuf> = None;
    let mut as_json = false;

    let mut i = 0;
    while i < parse_args.len() {
        match parse_args[i].as_str() {
            "--all" => {
                all_mode = true;
            }
            "--root" => {
                i += 1;
                root = parse_args.get(i).map(PathBuf::from);
            }
            "--artifacts" => {
                i += 1;
                artifacts = parse_args.get(i).map(PathBuf::from);
            }
            "--against" => {
                i += 1;
                against = parse_args.get(i).map(PathBuf::from);
            }
            "--trace" => {
                i += 1;
                trace = parse_args.get(i).map(PathBuf::from);
            }
            "--strict-trace" => {
                strict_trace = true;
            }
            "--binary" => {
                i += 1;
                binary = parse_args.get(i).map(PathBuf::from);
            }
            "--json" => {
                as_json = true;
            }
            arg if arg.starts_with("--") => {
                eprintln!("Law failed: unknown flag {arg}\n{}", usage());
                process::exit(2);
            }
            arg => {
                if law_path.is_some() {
                    eprintln!("Law failed: unexpected positional argument {arg}");
                    process::exit(2);
                }
                law_path = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    if all_mode && law_path.is_some() {
        eprintln!(
            "Law failed: --all cannot be combined with a positional path\n{}",
            usage()
        );
        process::exit(2);
    }

    let resolved_path = law_path
        .as_deref()
        .map(|p| resolve_input_path(p, root.as_deref()));

    if !all_mode && resolved_path.is_none() {
        eprintln!("Law failed: missing <file.law|dir> or --all\n{}", usage());
        process::exit(2);
    }

    let is_dir_mode = all_mode || resolved_path.as_deref().is_some_and(Path::is_dir);

    if brief_mode {
        if is_dir_mode {
            let files =
                match discover_law_files(resolved_path.as_deref(), root.as_deref(), all_mode) {
                    Ok(f) => f,
                    Err(e) => {
                        eprintln!("Law failed: {e}");
                        process::exit(1);
                    }
                };
            let mut printed = 0usize;
            for f in &files {
                let Ok(src) = fs::read_to_string(f) else {
                    continue;
                };
                if !is_contract_abi(&src) {
                    continue;
                }
                match contract::format_brief(f, root.as_deref(), artifacts.as_deref()) {
                    Ok(sheet) => {
                        if printed > 0 {
                            println!();
                        }
                        print!("{sheet}");
                        printed += 1;
                    }
                    Err(e) => {
                        eprintln!("Law failed: {}: {e}", f.display());
                        process::exit(1);
                    }
                }
            }
            if printed == 0 {
                eprintln!("Law failed: no `abi contract` files found for brief");
                process::exit(1);
            }
            return;
        }
        let path = resolved_path.unwrap();
        match contract::format_brief(&path, root.as_deref(), artifacts.as_deref()) {
            Ok(sheet) => {
                print!("{sheet}");
                return;
            }
            Err(e) => {
                eprintln!("Law failed: {e}");
                process::exit(1);
            }
        }
    }

    if is_dir_mode {
        if against.is_some() {
            eprintln!("Law failed: --against cannot be used with directory mode or --all");
            process::exit(2);
        }
        let files = match discover_law_files(resolved_path.as_deref(), root.as_deref(), all_mode) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("Law failed: {e}");
                process::exit(1);
            }
        };
        let batch = run_batch(
            &files,
            root.as_deref(),
            artifacts.as_deref(),
            trace.as_deref(),
            strict_trace,
            binary.as_deref(),
            as_json,
        );
        if as_json {
            let mut root_obj = BTreeMap::new();
            root_obj.insert("mode".into(), Json::Str("batch".into()));
            root_obj.insert("total".into(), Json::Int(batch.total as i128));
            root_obj.insert("passed".into(), Json::Int(batch.passed as i128));
            root_obj.insert("failed".into(), Json::Int(batch.failed as i128));
            root_obj.insert("results".into(), Json::Arr(batch.json_items));
            println!("{}", Json::Obj(root_obj).to_json_string());
        } else if batch.failed == 0 {
            println!(
                "Batch complete · {}/{} contracts passed",
                batch.passed, batch.total
            );
        } else {
            eprintln!(
                "Law failed: {}/{} contracts failed ({} passed)",
                batch.failed, batch.total, batch.passed
            );
        }
        if batch.failed > 0 {
            process::exit(1);
        }
        return;
    }

    let path = resolved_path.unwrap();
    match verify_single_file(
        &path,
        root.as_deref(),
        artifacts.as_deref(),
        against.as_deref(),
        trace.as_deref(),
        strict_trace,
        binary.as_deref(),
        as_json,
        false,
    ) {
        Ok(outcome) => {
            if as_json {
                println!("{}", outcome.result.to_json_string());
            } else {
                for line in &outcome.lines {
                    println!("{line}");
                }
            }
        }
        Err(err) => {
            if as_json {
                if let Some(j) = err.json {
                    println!("{}", j.to_json_string());
                }
            }
            eprintln!("Law failed: {}", err.message);
            process::exit(1);
        }
    }
}

struct SingleOutcome {
    result: Json,
    lines: Vec<String>,
}

struct SingleErr {
    message: String,
    json: Option<Json>,
}

impl From<String> for SingleErr {
    fn from(message: String) -> Self {
        Self {
            message,
            json: None,
        }
    }
}

struct BatchOutcome {
    total: usize,
    passed: usize,
    failed: usize,
    json_items: Vec<Json>,
}

fn resolve_input_path(path: &Path, root: Option<&Path>) -> PathBuf {
    if path.is_relative() {
        if let Some(r) = root {
            let cand = r.join(path);
            if cand.exists() {
                return cand;
            }
        }
    }
    path.to_path_buf()
}

fn collect_law_files_recursive(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("cannot read directory {}: {e}", dir.display()))?;
    for ent in entries.flatten() {
        let p = ent.path();
        if p.is_dir() {
            let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if !name.starts_with('.') && name != "node_modules" && name != "target" {
                collect_law_files_recursive(&p, out)?;
            }
        } else if p.is_file()
            && p.extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("law"))
        {
            out.push(p);
        }
    }
    Ok(())
}

fn discover_law_files(
    target: Option<&Path>,
    root: Option<&Path>,
    all_mode: bool,
) -> Result<Vec<PathBuf>, String> {
    let mut found = Vec::new();
    if all_mode {
        let base = root.unwrap_or_else(|| Path::new("."));
        let specs_dir = base.join("specs");
        if specs_dir.is_dir() {
            collect_law_files_recursive(&specs_dir, &mut found)?;
        }
        if found.is_empty() {
            let fallback = base.join("contract.law");
            if fallback.is_file() {
                found.push(fallback);
            } else if let Ok(entries) = fs::read_dir(base) {
                for ent in entries.flatten() {
                    let p = ent.path();
                    if p.is_file()
                        && p.extension()
                            .and_then(|e| e.to_str())
                            .is_some_and(|e| e.eq_ignore_ascii_case("law"))
                    {
                        found.push(p);
                    }
                }
            }
        }
        found.sort();
        if found.is_empty() {
            return Err(format!(
                "no *.law contracts found under {} (checked specs/ and contract.law)",
                base.display()
            ));
        }
        return Ok(found);
    }

    let dir = target.ok_or_else(|| "missing target directory".to_string())?;
    collect_law_files_recursive(dir, &mut found)?;
    found.sort();
    if found.is_empty() {
        return Err(format!("no *.law contracts found in {}", dir.display()));
    }
    Ok(found)
}

#[allow(clippy::too_many_arguments)]
fn verify_single_file(
    path: &Path,
    root: Option<&Path>,
    artifacts: Option<&Path>,
    against: Option<&Path>,
    trace: Option<&Path>,
    strict_trace: bool,
    binary: Option<&Path>,
    as_json: bool,
    in_batch: bool,
) -> Result<SingleOutcome, SingleErr> {
    let source = fs::read_to_string(path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;

    // 1. Native Rust Law v2 (`abi contract`)
    if is_contract_abi(&source) {
        if binary.is_some() {
            return Err(
                "abi contract uses --root/--artifacts/--against/--trace, not --binary"
                    .to_string()
                    .into(),
            );
        }
        match contract::verify_detailed(
            path,
            contract::VerifyOptions {
                root,
                artifacts,
                against,
                trace,
                strict_trace,
                need_digests: as_json,
            },
        ) {
            Ok(result) => {
                let lines = if as_json {
                    Vec::new()
                } else {
                    vec![format_contract_summary(&result)]
                };
                return Ok(SingleOutcome { result, lines });
            }
            Err(e) => {
                return Err(SingleErr {
                    json: Some(e.to_json()),
                    message: e.message,
                });
            }
        }
    }

    if !in_batch && (root.is_some() || artifacts.is_some() || against.is_some()) {
        return Err("--root/--artifacts/--against require `abi contract`"
            .to_string()
            .into());
    }

    // 2. Native Rust machine-code proofs (100% standalone, zero Python!)
    type MachineVerifier = fn(&Path, &Path, &Path) -> Result<Json, String>;
    let machine_fn: Option<MachineVerifier> = if is_fp_abi(&source) {
        Some(fp::verify)
    } else if is_schedule_abi(&source) {
        Some(grid::verify)
    } else if is_decision_abi(&source) {
        Some(policy::verify)
    } else if is_calls_abi(&source) {
        Some(calls::verify)
    } else if is_scan_abi(&source) {
        Some(paths::verify)
    } else {
        None
    };

    let result = if let Some(verify_fn) = machine_fn {
        let (Some(tp), Some(bp)) = (trace, binary) else {
            return Err("machine proof requires --trace and --binary"
                .to_string()
                .into());
        };
        verify_fn(path, tp, bp)?
    } else {
        v1::verify(path, trace, binary)?
    };
    let lines = if as_json {
        Vec::new()
    } else {
        format_v1_or_machine(&result)
    };
    Ok(SingleOutcome { result, lines })
}

fn run_batch(
    files: &[PathBuf],
    root: Option<&Path>,
    artifacts: Option<&Path>,
    trace: Option<&Path>,
    strict_trace: bool,
    binary: Option<&Path>,
    as_json: bool,
) -> BatchOutcome {
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut json_items = Vec::new();

    for path in files {
        match verify_single_file(
            path,
            root,
            artifacts,
            None,
            trace,
            strict_trace,
            binary,
            as_json,
            true,
        ) {
            Ok(outcome) => {
                passed += 1;
                if as_json {
                    let mut item = BTreeMap::new();
                    item.insert("path".into(), Json::Str(path.display().to_string()));
                    item.insert("ok".into(), Json::Bool(true));
                    item.insert("result".into(), outcome.result);
                    json_items.push(Json::Obj(item));
                } else {
                    for line in &outcome.lines {
                        println!("{line}");
                    }
                }
            }
            Err(e) => {
                failed += 1;
                if as_json {
                    let mut item = BTreeMap::new();
                    item.insert("path".into(), Json::Str(path.display().to_string()));
                    item.insert("ok".into(), Json::Bool(false));
                    item.insert("error".into(), Json::Str(e.message));
                    if let Some(detail) = e.json {
                        item.insert("detail".into(), detail);
                    }
                    json_items.push(Json::Obj(item));
                } else {
                    eprintln!("FAIL {}: {}", path.display(), e.message);
                }
            }
        }
    }

    BatchOutcome {
        total: files.len(),
        passed,
        failed,
        json_items,
    }
}

fn format_contract_summary(result: &Json) -> String {
    let obj = result.as_obj().unwrap();
    let name = obj.get("law").and_then(Json::as_str).unwrap_or("?");
    let n_obs = obj
        .get("obligations")
        .and_then(Json::as_arr)
        .map(|a| a.len())
        .unwrap_or(0);
    let impl_state = obj
        .get("implementation")
        .and_then(Json::as_str)
        .unwrap_or("?");
    let mut extra = String::new();
    if let Some(oracles) = obj.get("oracles").and_then(Json::as_obj) {
        if !oracles.is_empty() {
            let mut parts = Vec::new();
            for (k, v) in oracles {
                if let Some(vo) = v.as_obj() {
                    let spotted = match vo.get("spotted_count") {
                        Some(Json::Num(n)) => format!("{}", *n as i64),
                        _ => "?".into(),
                    };
                    let fams = vo
                        .get("distinct_ok_families")
                        .and_then(Json::as_arr)
                        .map(|a| a.len())
                        .unwrap_or(0);
                    parts.push(format!("{k}:{spotted}/{fams} spotted"));
                }
            }
            extra = format!(" · oracles {}", parts.join(", "));
        }
    }
    if let Some(comp) = obj.get("completeness").and_then(Json::as_obj) {
        if !comp.is_empty() {
            let mut cparts = Vec::new();
            for (k, v) in comp {
                if let Some(vo) = v.as_obj() {
                    let cov = match vo.get("covered_count") {
                        Some(Json::Num(n)) => *n as usize,
                        _ => 0,
                    };
                    let tot = match vo.get("universe_size") {
                        Some(Json::Num(n)) => *n as usize,
                        _ => 0,
                    };
                    let gaps = match vo.get("gap_count") {
                        Some(Json::Num(n)) => *n as usize,
                        _ => 0,
                    };
                    cparts.push(format!("{k}:{cov}/{tot} covered ({gaps} gaps)"));
                }
            }
            extra.push_str(&format!(" · completeness {}", cparts.join(", ")));
        }
    }
    if let Some(races_obj) = obj.get("races").and_then(Json::as_obj) {
        if !races_obj.is_empty() {
            let mut rparts = Vec::new();
            for (k, v) in races_obj {
                if let Some(vo) = v.as_obj() {
                    let sites = match vo.get("total_sites") {
                        Some(Json::Num(n)) => *n as usize,
                        _ => 0,
                    };
                    let unf = match vo.get("unfenced_count") {
                        Some(Json::Num(n)) => *n as usize,
                        _ => 0,
                    };
                    rparts.push(format!("{k}:{sites} sites ({unf} unfenced)"));
                }
            }
            extra.push_str(&format!(" · races {}", rparts.join(", ")));
        }
    }
    if let Some(sings_obj) = obj.get("singularities").and_then(Json::as_obj) {
        if !sings_obj.is_empty() {
            let mut sparts = Vec::new();
            for (k, v) in sings_obj {
                if let Some(vo) = v.as_obj() {
                    let cnt = match vo.get("count") {
                        Some(Json::Num(n)) => *n as usize,
                        _ => 0,
                    };
                    let cap = match vo.get("max_count") {
                        Some(Json::Num(n)) => *n as usize,
                        _ => 0,
                    };
                    sparts.push(format!("{k}:{cnt}/{cap}"));
                }
            }
            extra.push_str(&format!(" · singularities {}", sparts.join(", ")));
        }
    }
    if let Some(traces_obj) = obj.get("traces").and_then(Json::as_obj) {
        if !traces_obj.is_empty() {
            let mut tparts = Vec::new();
            for (k, v) in traces_obj {
                if let Some(vo) = v.as_obj() {
                    let st = vo.get("status").and_then(Json::as_str).unwrap_or("?");
                    tparts.push(format!("{k}:{st}"));
                }
            }
            extra.push_str(&format!(" · traces {}", tparts.join(", ")));
        }
    }
    format!(
        "{name} (v2 native) · {n_obs} obligations passed · implementation {impl_state}{extra}"
    )
}

fn format_v1_or_machine(result: &Json) -> Vec<String> {
    let mut lines = Vec::new();
    let obj = result.as_obj().unwrap();
    if let Some(m) = obj.get("machine").and_then(Json::as_obj) {
        let sym = m.get("symbol").and_then(Json::as_str).unwrap_or("?");
        let ins = match m.get("instructions") {
            Some(Json::Int(n)) => *n as i64,
            Some(Json::Num(n)) => *n as i64,
            _ => 0,
        };
        let paths = match m.get("paths") {
            Some(Json::Int(n)) => *n as i64,
            Some(Json::Num(n)) => *n as i64,
            _ => 0,
        };
        let img = m.get("image").and_then(Json::as_str).unwrap_or("?");
        lines.push(format!("{sym} · {ins} instructions · {paths} paths · {img}"));
    }
    let name = obj.get("law").and_then(Json::as_str).unwrap_or("?");
    let n_obs = obj
        .get("obligations")
        .and_then(Json::as_arr)
        .map(|a| a.len())
        .unwrap_or(0);
    let impl_state = obj
        .get("implementation")
        .and_then(Json::as_str)
        .unwrap_or("?");
    let rows = match obj.get("rows") {
        Some(Json::Int(n)) => *n as i64,
        Some(Json::Num(n)) => *n as i64,
        _ => 0,
    };
    lines.push(format!(
        "{name} (v1 native) · {n_obs} obligations passed · implementation {impl_state} ({rows} rows)"
    ));
    lines
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn temp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("law_main_{tag}_{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn directory_mode_discovers_sorted_and_runs_all() {
        let dir = temp_dir("dir_mode");
        let specs = dir.join("specs");
        let src = dir.join("src");
        fs::create_dir_all(&specs).unwrap();
        fs::create_dir_all(&src).unwrap();
        fs::write(src.join("ok.rs"), "pub fn ok() -> i32 { 1 }\n").unwrap();

        let z_law = specs.join("z_second.law");
        let a_law = specs.join("a_first.law");
        fs::write(
            &z_law,
            "law ZSecond\nabi contract\nsources code = \"src/**/*.rs\"\nforbid text no_bad = \"BAD_MARKER\" in code\n",
        )
        .unwrap();
        fs::write(
            &a_law,
            "law AFirst\nabi contract\nsources code = \"src/**/*.rs\"\nmeasure has_code = count(code) >= 1\nreject has_code: count(code) = 0\n",
        )
        .unwrap();
        fs::write(specs.join("ignore.txt"), "not a law file\n").unwrap();

        let discovered = discover_law_files(Some(&specs), Some(&dir), false).unwrap();
        assert_eq!(discovered, vec![a_law.clone(), z_law.clone()]);

        let pass = run_batch(&discovered, Some(&dir), None, None, false, None, false);
        assert_eq!(pass.total, 2);
        assert_eq!(pass.passed, 2);
        assert_eq!(pass.failed, 0);

        // Introduce violation in z_second.law; batch must still run both and report 1 failure
        fs::write(src.join("ok.rs"), "pub fn ok() { /* BAD_MARKER */ }\n").unwrap();
        let fail = run_batch(&discovered, Some(&dir), None, None, false, None, true);
        assert_eq!(fail.total, 2);
        assert_eq!(fail.passed, 1);
        assert_eq!(fail.failed, 1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn all_mode_prefers_specs_and_falls_back_to_contract_law() {
        let dir = temp_dir("all_mode");
        assert!(discover_law_files(None, Some(&dir), true).is_err());

        let fallback = dir.join("contract.law");
        fs::write(&fallback, "law Fallback\nabi contract\n").unwrap();
        let got = discover_law_files(None, Some(&dir), true).unwrap();
        assert_eq!(got, vec![fallback]);

        let specs = dir.join("specs");
        fs::create_dir_all(&specs).unwrap();
        let b_law = specs.join("b.law");
        let a_law = specs.join("a.law");
        fs::write(&b_law, "law B\nabi contract\n").unwrap();
        fs::write(&a_law, "law A\nabi contract\n").unwrap();
        let got_specs = discover_law_files(None, Some(&dir), true).unwrap();
        assert_eq!(got_specs, vec![a_law, b_law]);

        // Relative path prefers --root even when a same-named directory exists in cwd
        let rel = resolve_input_path(Path::new("specs"), Some(&dir));
        assert_eq!(rel, dir.join("specs"));
        let rel_file = resolve_input_path(Path::new("specs/a.law"), Some(&dir));
        assert_eq!(rel_file, dir.join("specs/a.law"));

        let _ = fs::remove_dir_all(&dir);
    }
}
