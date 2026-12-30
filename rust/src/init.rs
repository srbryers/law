//! `law init` — stack auto-detection and Law v2 contract + hook scaffolding.

use std::fs;
use std::path::{Path, PathBuf};

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(project stack classification tag)
pub enum Stack {
    Rust,
    NodeTs,
    Python,
    Swift,
    Generic,
}

impl Stack {
    pub fn label(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::NodeTs => "node",
            Self::Python => "python",
            Self::Swift => "swift",
            Self::Generic => "generic",
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct InitResult {
    pub stack: Stack,
    pub contract_name: String,
    pub contract_path: PathBuf,
    pub created_files: Vec<PathBuf>,
    pub skipped_files: Vec<PathBuf>,
}

fn is_valid_contract_name(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !matches!(
            s,
            "and" | "or" | "not" | "if" | "else" | "True" | "False" | "true" | "false" | "in"
        )
}

fn derive_contract_name(dir: &Path) -> String {
    let resolved = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    let raw = resolved
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("Project");

    let mut out = String::new();
    for seg in raw.split(|c: char| !c.is_ascii_alphanumeric()) {
        if seg.is_empty() {
            continue;
        }
        let mut chars = seg.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            for rest in chars {
                out.push(rest);
            }
        }
    }
    if out.is_empty() {
        return "ProjectContract".to_string();
    }
    if !out.chars().next().is_some_and(|c| c.is_ascii_alphabetic()) {
        out = format!("App{out}");
    }
    if !is_valid_contract_name(&out) {
        out.push_str("Contract");
    }
    out
}

fn has_files_with_ext(base: &Path, sub: &str, exts: &[&str], recursive: bool) -> bool {
    let dir = if sub.is_empty() {
        base.to_path_buf()
    } else {
        base.join(sub)
    };
    if !dir.is_dir() {
        return false;
    }
    let Ok(entries) = fs::read_dir(&dir) else {
        return false;
    };
    for ent in entries.flatten() {
        let p = ent.path();
        if p.is_dir() {
            if recursive {
                let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
                if !name.starts_with('.')
                    && name != "node_modules"
                    && name != "target"
                    && has_files_with_ext(&p, "", exts, true)
                {
                    return true;
                }
            }
        } else if p.is_file() {
            if let Some(ext) = p.extension().and_then(|s| s.to_str()) {
                if exts.iter().any(|e| ext.eq_ignore_ascii_case(e)) {
                    return true;
                }
            }
        }
    }
    false
}

fn has_any_file(base: &Path, sub: &str, recursive: bool) -> bool {
    let dir = if sub.is_empty() {
        base.to_path_buf()
    } else {
        base.join(sub)
    };
    if !dir.is_dir() {
        return false;
    }
    let Ok(entries) = fs::read_dir(&dir) else {
        return false;
    };
    for ent in entries.flatten() {
        let p = ent.path();
        if p.is_dir() {
            if recursive {
                let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
                if !name.starts_with('.')
                    && name != "node_modules"
                    && name != "target"
                    && has_any_file(&p, "", true)
                {
                    return true;
                }
            }
        } else if p.is_file() {
            return true;
        }
    }
    false
}

fn first_dir_with_suffix(dir: &Path, suffix: &str) -> Option<String> {
    let Ok(entries) = fs::read_dir(dir) else {
        return None;
    };
    let mut matches = Vec::new();
    for ent in entries.flatten() {
        let p = ent.path();
        if p.is_dir() {
            if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
                if name.ends_with(suffix) {
                    matches.push(name.to_string());
                }
            }
        }
    }
    matches.sort_unstable();
    matches.into_iter().next()
}

pub fn detect_stack(dir: &Path) -> Stack {
    if dir.join("Cargo.toml").is_file() {
        return Stack::Rust;
    }
    if dir.join("package.json").is_file() {
        return Stack::NodeTs;
    }
    if dir.join("pyproject.toml").is_file()
        || dir.join("requirements.txt").is_file()
        || has_files_with_ext(dir, "", &["py"], false)
    {
        return Stack::Python;
    }
    if dir.join("Package.swift").is_file() || first_dir_with_suffix(dir, ".xcodeproj").is_some() {
        return Stack::Swift;
    }
    Stack::Generic
}

fn build_rust_contract(dir: &Path, name: &str) -> String {
    let src_glob = if has_files_with_ext(dir, "src", &["rs"], true) {
        Some("\"src/**/*.rs\"")
    } else if has_files_with_ext(dir, "rust/src", &["rs"], true) {
        Some("\"rust/src/**/*.rs\"")
    } else if has_files_with_ext(dir, "", &["rs"], false) {
        Some("\"*.rs\"")
    } else {
        None
    };

    let mut out = format!("law {name}\nabi contract\n\n");
    if let Some(glob) = src_glob {
        out.push_str(&format!("sources rust_src   = {glob}\n"));
        out.push_str("sources cargo_toml = \"Cargo.toml\"\n\n");
        out.push_str("# Comment- and string-safe AST bans + text markers\n");
        out.push_str("forbid code_symbol no_unsafe_code  = \"unsafe\" in rust_src\n");
        out.push_str(
            "forbid call        no_stub_calls   = \"todo!\" | \"unimplemented!\" in rust_src\n",
        );
        out.push_str(
            "forbid text        no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in rust_src\n\n",
        );
        out.push_str("# Baseline structural invariant with mandatory anti-vacuity reject\n");
        out.push_str("measure has_sources = count(rust_src) >= 1\n");
        out.push_str("reject has_sources: count(rust_src) = 0\n");
    } else {
        out.push_str("sources cargo_toml = \"Cargo.toml\"\n\n");
        out.push_str(
            "forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in cargo_toml\n\n",
        );
        out.push_str("measure has_sources = count(cargo_toml) >= 1\n");
        out.push_str("reject has_sources: count(cargo_toml) = 0\n");
    }
    out
}

fn build_node_contract(dir: &Path, name: &str) -> String {
    let mut globs = Vec::new();
    for folder in ["src", "app", "lib"] {
        for ext in ["ts", "tsx", "js", "jsx", "mjs", "mts"] {
            if has_files_with_ext(dir, folder, &[ext], true) {
                globs.push(format!("\"{folder}/**/*.{ext}\""));
            }
        }
        if !globs.is_empty() {
            break;
        }
    }
    if globs.is_empty() {
        for ext in ["ts", "tsx", "js", "jsx", "mjs", "mts"] {
            if has_files_with_ext(dir, "", &[ext], false) {
                globs.push(format!("\"*.{ext}\""));
            }
        }
    }

    let mut out = format!("law {name}\nabi contract\n\n");
    if !globs.is_empty() {
        out.push_str(&format!("sources app_src      = {}\n", globs.join(" | ")));
        out.push_str("sources pkg_manifest = \"package.json\"\n\n");
        out.push_str("# Comment- and string-safe AST bans + text markers\n");
        out.push_str("forbid code_symbol no_debugger     = \"debugger\" in app_src\n");
        out.push_str("forbid call        no_eval_calls   = \"eval\" in app_src\n");
        out.push_str(
            "forbid text        no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in app_src\n\n",
        );
        out.push_str("# Baseline structural invariant with mandatory anti-vacuity reject\n");
        out.push_str("measure has_sources = count(app_src) >= 1\n");
        out.push_str("reject has_sources: count(app_src) = 0\n");
    } else {
        out.push_str("sources pkg_manifest = \"package.json\"\n\n");
        out.push_str(
            "forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in pkg_manifest\n\n",
        );
        out.push_str("measure has_sources = count(pkg_manifest) >= 1\n");
        out.push_str("reject has_sources: count(pkg_manifest) = 0\n");
    }
    out
}

fn build_python_contract(dir: &Path, name: &str) -> String {
    let src_glob = if has_files_with_ext(dir, "src", &["py"], true) {
        Some("\"src/**/*.py\"")
    } else if has_files_with_ext(dir, "app", &["py"], true) {
        Some("\"app/**/*.py\"")
    } else if has_files_with_ext(dir, "", &["py"], false) {
        Some("\"*.py\"")
    } else if has_files_with_ext(dir, "tests", &["py"], true) {
        Some("\"tests/**/*.py\"")
    } else {
        None
    };

    let mut out = format!("law {name}\nabi contract\n\n");
    if let Some(glob) = src_glob {
        out.push_str(&format!("sources py_src = {glob}\n\n"));
        out.push_str("# Comment- and string-safe AST bans + text markers\n");
        out.push_str("forbid call no_exec_eval    = \"eval\" | \"exec\" in py_src\n");
        out.push_str("forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in py_src\n\n");
        out.push_str("# Baseline structural invariant with mandatory anti-vacuity reject\n");
        out.push_str("measure has_sources = count(py_src) >= 1\n");
        out.push_str("reject has_sources: count(py_src) = 0\n");
    } else {
        let manifest = if dir.join("pyproject.toml").is_file() {
            "\"pyproject.toml\""
        } else {
            "\"requirements.txt\""
        };
        out.push_str(&format!("sources py_manifest = {manifest}\n\n"));
        out.push_str(
            "forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in py_manifest\n\n",
        );
        out.push_str("measure has_sources = count(py_manifest) >= 1\n");
        out.push_str("reject has_sources: count(py_manifest) = 0\n");
    }
    out
}

fn build_swift_contract(dir: &Path, name: &str) -> String {
    let src_glob = if has_files_with_ext(dir, "Sources", &["swift"], true) {
        Some("\"Sources/**/*.swift\"".to_string())
    } else if has_files_with_ext(dir, "", &["swift"], false) {
        Some("\"*.swift\"".to_string())
    } else {
        None
    };

    let mut out = format!("law {name}\nabi contract\n\n");
    if let Some(glob) = src_glob {
        out.push_str(&format!("sources swift_src = {glob}\n\n"));
        out.push_str("forbid text no_force_try    = \"try!\" in swift_src\n");
        out.push_str(
            "forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in swift_src\n\n",
        );
        out.push_str("measure has_sources = count(swift_src) >= 1\n");
        out.push_str("reject has_sources: count(swift_src) = 0\n");
    } else if dir.join("Package.swift").is_file() {
        out.push_str("sources swift_manifest = \"Package.swift\"\n\n");
        out.push_str(
            "forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in swift_manifest\n\n",
        );
        out.push_str("measure has_sources = count(swift_manifest) >= 1\n");
        out.push_str("reject has_sources: count(swift_manifest) = 0\n");
    } else if let Some(proj) = first_dir_with_suffix(dir, ".xcodeproj") {
        out.push_str(&format!(
            "sources xcode_proj = \"{proj}/project.pbxproj\"\n\n"
        ));
        out.push_str(
            "forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in xcode_proj\n\n",
        );
        out.push_str("measure has_sources = count(xcode_proj) >= 1\n");
        out.push_str("reject has_sources: count(xcode_proj) = 0\n");
    } else {
        out.push_str("sources swift_src = \"contract.law\"\n\n");
        out.push_str(
            "forbid code_symbol no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in swift_src\n\n",
        );
        out.push_str("measure has_sources = count(swift_src) >= 1\n");
        out.push_str("reject has_sources: count(swift_src) = 0\n");
    }
    out
}

fn find_non_contract_root_file(dir: &Path) -> Option<String> {
    let Ok(entries) = fs::read_dir(dir) else {
        return None;
    };
    let mut files = Vec::new();
    for ent in entries.flatten() {
        let p = ent.path();
        if p.is_file() {
            if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
                if !name.starts_with('.') && name != "contract.law" {
                    files.push(name.to_string());
                }
            }
        }
    }
    files.sort_unstable();
    files.into_iter().next()
}

fn build_generic_contract(dir: &Path, name: &str) -> String {
    let mut out = format!("law {name}\nabi contract\n\n");
    if has_any_file(dir, "src", true) {
        out.push_str("sources project_src = \"src/**/*\"\n\n");
        out.push_str(
            "forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in project_src\n\n",
        );
        out.push_str("measure has_sources = count(project_src) >= 1\n");
        out.push_str("reject has_sources: count(project_src) = 0\n");
    } else if let Some(file) = find_non_contract_root_file(dir) {
        out.push_str(&format!("sources project_src = \"{file}\"\n\n"));
        out.push_str(
            "forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in project_src\n\n",
        );
        out.push_str("measure has_sources = count(project_src) >= 1\n");
        out.push_str("reject has_sources: count(project_src) = 0\n");
    } else {
        // Empty directory: point at contract.law itself with AST-safe code_symbol forbid
        // so string literals inside contract.law do not self-match.
        out.push_str("sources project_src = \"contract.law\"\n\n");
        out.push_str(
            "forbid code_symbol no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in project_src\n\n",
        );
        out.push_str("measure has_sources = count(project_src) >= 1\n");
        out.push_str("reject has_sources: count(project_src) = 0\n");
    }
    out
}

fn build_contract(dir: &Path, stack: Stack, name: &str) -> String {
    match stack {
        Stack::Rust => build_rust_contract(dir, name),
        Stack::NodeTs => build_node_contract(dir, name),
        Stack::Python => build_python_contract(dir, name),
        Stack::Swift => build_swift_contract(dir, name),
        Stack::Generic => build_generic_contract(dir, name),
    }
}

fn build_session_hook() -> &'static str {
    r#"#!/usr/bin/env bash
# Universal Law v2 SessionStart hook (injects locked constraints before the agent's first edit).
set -euo pipefail

ROOT="${LAW_ROOT:-$(git rev-parse --show-toplevel 2>/dev/null || pwd)}"
CONTRACT="${LAW_CONTRACT:-$ROOT/contract.law}"

if [[ ! -f "$CONTRACT" ]]; then
  exit 0
fi

LAW_BIN=""
for cand in \
  "$(command -v law 2>/dev/null || true)" \
  "$HOME/bin/law" \
  "/opt/homebrew/bin/law"; do
  if [[ -n "$cand" && -x "$cand" ]]; then
    LAW_BIN="$cand"
    break
  fi
done
if [[ -z "$LAW_BIN" ]]; then
  exit 0
fi

exec "$LAW_BIN" brief "$CONTRACT" --root "$ROOT"
"#
}

fn build_stop_hook() -> &'static str {
    r#"#!/usr/bin/env bash
# Universal Law v2 Stop hook (blocks finishing when any contract obligation fails).
set -euo pipefail

ROOT="${LAW_ROOT:-$(git rev-parse --show-toplevel 2>/dev/null || pwd)}"
CONTRACT="${LAW_CONTRACT:-$ROOT/contract.law}"

if [[ ! -f "$CONTRACT" ]]; then
  echo "[law-stop-hook] contract not found: $CONTRACT" >&2
  exit 2
fi

LAW_BIN=""
for cand in \
  "$(command -v law 2>/dev/null || true)" \
  "$HOME/bin/law" \
  "/opt/homebrew/bin/law"; do
  if [[ -n "$cand" && -x "$cand" ]]; then
    LAW_BIN="$cand"
    break
  fi
done
if [[ -z "$LAW_BIN" ]]; then
  echo "[law-stop-hook] native law binary not found." >&2
  exit 2
fi

if ! "$LAW_BIN" "$CONTRACT" --root "$ROOT"; then
  echo "[law-stop-hook] BLOCKED: contract check failed. Fix the defect and re-run before finishing." >&2
  exit 2
fi
"#
}

fn build_claude_settings() -> &'static str {
    r#"{
  "hooks": {
    "SessionStart": [
      {
        "hooks": [
          {
            "type": "command",
            "command": ".law/session-hook.sh"
          }
        ]
      }
    ],
    "Stop": [
      {
        "hooks": [
          {
            "type": "command",
            "command": ".law/stop-hook.sh"
          }
        ]
      }
    ]
  }
}
"#
}

fn write_text_file(
    path: &Path,
    content: &str,
    force: bool,
    executable: bool,
) -> Result<bool, String> {
    if path.exists() && !force {
        return Ok(false);
    }
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("cannot create directory {}: {e}", parent.display()))?;
    }
    fs::write(path, content).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    if executable {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = fs::metadata(path)
                .map_err(|e| format!("cannot stat {}: {e}", path.display()))?
                .permissions();
            perms.set_mode(0o755);
            fs::set_permissions(path, perms)
                .map_err(|e| format!("cannot chmod {}: {e}", path.display()))?;
        }
    }
    Ok(true)
}

pub fn run(dir: &Path, name: Option<&str>, hooks: bool, force: bool) -> Result<InitResult, String> {
    if !dir.exists() {
        return Err(format!(
            "target directory does not exist: {}",
            dir.display()
        ));
    }
    if !dir.is_dir() {
        return Err(format!("target path is not a directory: {}", dir.display()));
    }

    let contract_name = match name {
        Some(n) => {
            if !is_valid_contract_name(n) {
                return Err(format!(
                    "invalid contract name {n:?} (must start with ASCII letter, use alphanumeric/_ only)"
                ));
            }
            n.to_string()
        }
        None => derive_contract_name(dir),
    };

    let contract_path = dir.join("contract.law");
    if contract_path.exists() && !force {
        return Err(format!(
            "{} already exists (pass --force to overwrite)",
            contract_path.display()
        ));
    }

    let stack = detect_stack(dir);
    let contract_body = build_contract(dir, stack, &contract_name);

    let mut created_files = Vec::new();
    let mut skipped_files = Vec::new();

    write_text_file(&contract_path, &contract_body, force, false)?;
    created_files.push(contract_path.clone());

    if hooks {
        let session_hook = dir.join(".law/session-hook.sh");
        let stop_hook = dir.join(".law/stop-hook.sh");
        let claude_settings = dir.join(".claude/settings.json");

        for (path, body, exec) in [
            (&session_hook, build_session_hook(), true),
            (&stop_hook, build_stop_hook(), true),
            (&claude_settings, build_claude_settings(), false),
        ] {
            if write_text_file(path, body, force, exec)? {
                created_files.push(path.clone());
            } else {
                skipped_files.push(path.clone());
            }
        }
    }

    Ok(InitResult {
        stack,
        contract_name,
        contract_path,
        created_files,
        skipped_files,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contract;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn temp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("law_init_{tag}_{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn initializes_and_verifies_all_stacks() {
        // 1. Rust
        let rust_dir = temp_dir("rust");
        fs::write(rust_dir.join("Cargo.toml"), "[package]\nname = \"demo\"\n").unwrap();
        fs::create_dir_all(rust_dir.join("src")).unwrap();
        fs::write(
            rust_dir.join("src/lib.rs"),
            "pub fn add(a: i32, b: i32) -> i32 { a + b }\n",
        )
        .unwrap();
        let res = run(&rust_dir, None, false, false).unwrap();
        assert_eq!(res.stack, Stack::Rust);
        contract::verify(&res.contract_path, Some(&rust_dir), None, None, false).unwrap();
        let _ = fs::remove_dir_all(&rust_dir);

        // 2. Node/TS
        let node_dir = temp_dir("node");
        fs::write(node_dir.join("package.json"), "{\"name\":\"demo\"}\n").unwrap();
        fs::create_dir_all(node_dir.join("src")).unwrap();
        fs::write(node_dir.join("src/index.ts"), "export const x = 1;\n").unwrap();
        let res = run(&node_dir, Some("NodeDemo"), false, false).unwrap();
        assert_eq!(res.stack, Stack::NodeTs);
        assert_eq!(res.contract_name, "NodeDemo");
        contract::verify(&res.contract_path, Some(&node_dir), None, None, false).unwrap();
        let _ = fs::remove_dir_all(&node_dir);

        // 3. Python
        let py_dir = temp_dir("py");
        fs::write(
            py_dir.join("pyproject.toml"),
            "[project]\nname = \"demo\"\n",
        )
        .unwrap();
        fs::write(py_dir.join("main.py"), "def greet():\n    return 'hi'\n").unwrap();
        let res = run(&py_dir, None, false, false).unwrap();
        assert_eq!(res.stack, Stack::Python);
        contract::verify(&res.contract_path, Some(&py_dir), None, None, false).unwrap();
        let _ = fs::remove_dir_all(&py_dir);

        // 4. Swift
        let swift_dir = temp_dir("swift");
        fs::write(
            swift_dir.join("Package.swift"),
            "// swift-tools-version:5.9\n",
        )
        .unwrap();
        fs::create_dir_all(swift_dir.join("Sources")).unwrap();
        fs::write(swift_dir.join("Sources/App.swift"), "let x = 1\n").unwrap();
        let res = run(&swift_dir, None, false, false).unwrap();
        assert_eq!(res.stack, Stack::Swift);
        contract::verify(&res.contract_path, Some(&swift_dir), None, None, false).unwrap();
        let _ = fs::remove_dir_all(&swift_dir);

        // 5. Generic (empty dir)
        let gen_dir = temp_dir("generic");
        let res = run(&gen_dir, None, true, false).unwrap();
        assert_eq!(res.stack, Stack::Generic);
        assert!(gen_dir.join(".law/session-hook.sh").is_file());
        assert!(gen_dir.join(".law/stop-hook.sh").is_file());
        assert!(gen_dir.join(".claude/settings.json").is_file());
        contract::verify(&res.contract_path, Some(&gen_dir), None, None, false).unwrap();
        let _ = fs::remove_dir_all(&gen_dir);
    }

    #[test]
    fn refuses_overwrite_without_force_and_allows_with_force() {
        let dir = temp_dir("force");
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"demo\"\n").unwrap();
        run(&dir, Some("FirstContract"), false, false).unwrap();

        let err = run(&dir, Some("SecondContract"), false, false).unwrap_err();
        assert!(err.contains("--force"));

        let res = run(&dir, Some("SecondContract"), false, true).unwrap();
        assert_eq!(res.contract_name, "SecondContract");
        let content = fs::read_to_string(&res.contract_path).unwrap();
        assert!(content.starts_with("law SecondContract\n"));
        let _ = fs::remove_dir_all(&dir);
    }
}
