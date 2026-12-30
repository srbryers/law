mod arm64;
mod calls;
mod complete;
mod contract;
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
    "Usage:\n  law <file.law> [--root <dir>] [--artifacts <dir>] [--against <base.law>] [--trace <json>] [--strict-trace] [--binary <bin>] [--json]\n  law brief <contract.law> [--root <dir>] [--artifacts <dir>]\n  law init [dir] [--name <ContractName>] [--hooks] [--force]\n  law ratchet <base.law> --out <next.law> [--name <NextName>] [--root <dir>] [--artifacts <dir>] [--force]"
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

    let Some(path) = law_path else {
        eprintln!("Law failed: missing <file.law>\n{}", usage());
        process::exit(2);
    };

    if brief_mode {
        match contract::format_brief(Path::new(&path), root.as_deref(), artifacts.as_deref()) {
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

    let source = match fs::read_to_string(&path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("Law failed: cannot read {}: {e}", path.display());
            process::exit(1);
        }
    };

    // 1. Native Rust Law v2 (`abi contract`)
    if is_contract_abi(&source) {
        if binary.is_some() {
            eprintln!(
                "Law failed: abi contract uses --root/--artifacts/--against/--trace, not --binary"
            );
            process::exit(1);
        }
        match contract::verify_detailed(
            Path::new(&path),
            contract::VerifyOptions {
                root: root.as_deref(),
                artifacts: artifacts.as_deref(),
                against: against.as_deref(),
                trace: trace.as_deref(),
                strict_trace,
                need_digests: as_json,
            },
        ) {
            Ok(result) => {
                if as_json {
                    println!("{}", result.to_json_string());
                } else {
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
                    println!(
                        "{name} (v2 native) · {n_obs} obligations passed · implementation {impl_state}{extra}"
                    );
                }
            }
            Err(e) => {
                if as_json {
                    println!("{}", e.to_json().to_json_string());
                }
                eprintln!("Law failed: {}", e.message);
                process::exit(1);
            }
        }
        return;
    }

    if root.is_some() || artifacts.is_some() || against.is_some() {
        eprintln!("Law failed: --root/--artifacts/--against require `abi contract`");
        process::exit(1);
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

    let res = if let Some(verify_fn) = machine_fn {
        let (Some(tp), Some(bp)) = (trace.as_deref(), binary.as_deref()) else {
            eprintln!("Law failed: machine proof requires --trace and --binary");
            process::exit(1);
        };
        verify_fn(Path::new(&path), tp, bp)
    } else {
        v1::verify(Path::new(&path), trace.as_deref(), binary.as_deref())
    };
    match res {
        Ok(result) => print_v1_or_machine(&result, as_json),
        Err(e) => {
            eprintln!("Law failed: {e}");
            process::exit(1);
        }
    }
}

fn print_v1_or_machine(result: &Json, as_json: bool) {
    if as_json {
        println!("{}", result.to_json_string());
        return;
    }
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
        println!("{sym} · {ins} instructions · {paths} paths · {img}");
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
    println!(
        "{name} (v1 native) · {n_obs} obligations passed · implementation {impl_state} ({rows} rows)"
    );
}
