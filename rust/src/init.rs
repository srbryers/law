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
    pub ui_kit_detected: bool,
    pub created_files: Vec<PathBuf>,
    pub skipped_files: Vec<PathBuf>,
}

pub fn prebuild_wiring(stack: Stack) -> &'static str {
    match stack {
        Stack::NodeTs => "package.json -> \"scripts\": { \"law\": \"law --all --root .\", \"prebuild\": \"npm run law\" }",
        Stack::Rust => "Makefile / CI -> law --all --root . && cargo build --release",
        Stack::Python => "CI / pre-build -> law --all --root . && pytest",
        Stack::Swift => "Xcode Run Script Build Phase -> /opt/homebrew/bin/law --all --root \"$SRCROOT\"",
        Stack::Generic => "Pre-build step -> law --all --root .",
    }
}

pub fn detect_ui_kit(dir: &Path) -> bool {
    let Ok(pkg) = fs::read_to_string(dir.join("package.json")) else {
        return false;
    };
    pkg.contains("@srbryers/kit-web")
        || pkg.contains("kit-rn")
        || pkg.contains("kit-swiftui")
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

fn collect_node_globs(dir: &Path) -> (Vec<String>, Vec<String>) {
    let mut globs = Vec::new();
    let mut css_globs = Vec::new();
    for folder in ["src", "app", "lib"] {
        for ext in ["ts", "tsx", "js", "jsx", "mjs", "mts"] {
            if has_files_with_ext(dir, folder, &[ext], true) {
                globs.push(format!("\"{folder}/**/*.{ext}\""));
            }
        }
        if has_files_with_ext(dir, folder, &["css"], true) {
            css_globs.push(format!("\"{folder}/**/*.css\""));
        }
        if !globs.is_empty() || !css_globs.is_empty() {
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
    if css_globs.is_empty() && has_files_with_ext(dir, "", &["css"], false) {
        css_globs.push("\"*.css\"".to_string());
    }
    (globs, css_globs)
}

fn build_node_contract(dir: &Path, name: &str) -> String {
    let (globs, css_globs) = collect_node_globs(dir);
    let ui_kit = detect_ui_kit(dir);

    let mut out = format!("law {name}\nabi contract\n\n");
    let has_code = !globs.is_empty();
    if has_code {
        out.push_str(&format!("sources app_src      = {}\n", globs.join(" | ")));
    }
    if ui_kit && !css_globs.is_empty() {
        out.push_str(&format!("sources app_css      = {}\n", css_globs.join(" | ")));
    }
    out.push_str("sources pkg_manifest = \"package.json\"\n\n");
    let (src_tgt, style_tgt) = if has_code {
        out.push_str("# Comment- and string-safe AST bans + text markers\n");
        out.push_str("forbid code_symbol no_debugger     = \"debugger\" in app_src\n");
        out.push_str("forbid call        no_eval_calls   = \"eval\" in app_src\n");
        out.push_str(
            "forbid text        no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in app_src\n\n",
        );
        ("app_src", if css_globs.is_empty() { "app_src" } else { "app_css" })
    } else {
        out.push_str(
            "forbid text no_todo_markers = \"FIXME_SKIP\" | \"XXX_HACK\" in pkg_manifest\n\n",
        );
        ("pkg_manifest", if css_globs.is_empty() { "pkg_manifest" } else { "app_css" })
    };
    if ui_kit {
        out.push_str("# Kit-First UI-Kit enforcement (auto-detected @srbryers/kit-* in package.json)\n");
        for (rule, pat, tgt) in [
            ("no_raw_button_in_ui  ", "<button", src_tgt),
            ("no_raw_select_in_ui  ", "<select", src_tgt),
            ("no_left_accent_stripe", "border-left", style_tgt),
            ("no_important_override", "!important", style_tgt),
            ("no_untokened_blur    ", "backdrop-filter", style_tgt),
        ] {
            out.push_str(&format!("forbid text {rule} = \"{pat}\" in {tgt}\n"));
        }
        out.push('\n');
    }
    out.push_str("# Baseline structural invariant with mandatory anti-vacuity reject\n");
    out.push_str(&format!("measure has_sources = count({src_tgt}) >= 1\n"));
    out.push_str(&format!("reject has_sources: count({src_tgt}) = 0\n"));
    out
}

fn build_ui_fit_trace_contract(dir: &Path, name: &str) -> String {
    let (mut globs, css_globs) = collect_node_globs(dir);
    globs.extend(css_globs);
    let ui_sources = if globs.is_empty() {
        "\"package.json\"".to_string()
    } else {
        globs.join(" | ")
    };
    format!(
        "law {name}UiFitTrace\nabi contract\n\n\
# Rendered Browser UI-Fit Enforcement Template\n\
# Bridges static Law with live Chromium + WebKit @srbryers/kit-fit DOM audits.\n\
# Fails closed if UI code was edited after the last browser verification run.\n\n\
sources ui_src = {ui_sources}\n\n\
json ui_fit_receipt = \"@artifacts/ui_fit_trace.json\" fresh_after ui_src\n\n\
ratchet zero_dom_violations = ui_fit_receipt.total_violations == 0\n\
reject zero_dom_violations: ui_fit_receipt.total_violations = 1\n\n\
ratchet zero_console_errors = ui_fit_receipt.total_errors == 0\n\
reject zero_console_errors: ui_fit_receipt.total_errors = 1\n\n\
ratchet dual_engine_checked = ui_fit_receipt.engines_checked >= 2\n\
reject dual_engine_checked: ui_fit_receipt.engines_checked = 1\n"
    )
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

fn build_hook_script(
    title: &str,
    tag: &str,
    miss_exit: u8,
    fail_exit: u8,
    brief: bool,
    fail_msg: &str,
) -> String {
    let miss_action = if miss_exit == 0 {
        "exit 0".to_string()
    } else {
        format!(
            "echo \"[{tag}] contract not found (checked specs/*.law and contract.law under $ROOT)\" >&2\n  exit {miss_exit}"
        )
    };
    let bin_miss_action = if brief {
        "exit 0".to_string()
    } else {
        format!("echo \"[{tag}] native law binary not found.\" >&2\n  exit {fail_exit}")
    };
    let run_block = if brief {
        "ARGS=(brief \"$TARGET\" --root \"$ROOT\")\n\
if [[ -n \"$ARTIFACTS\" && -d \"$ARTIFACTS\" ]]; then ARGS+=(--artifacts \"$ARTIFACTS\"); fi\n\
exec \"$LAW_BIN\" \"${ARGS[@]}\"\n"
            .to_string()
    } else {
        format!(
            "ARGS=(\"$TARGET\" --root \"$ROOT\")\n\
if [[ -n \"$ARTIFACTS\" && -d \"$ARTIFACTS\" ]]; then ARGS+=(--artifacts \"$ARTIFACTS\"); fi\n\
if ! \"$LAW_BIN\" \"${{ARGS[@]}}\"; then\n  echo \"[{tag}] BLOCKED: {fail_msg}\" >&2\n  exit {fail_exit}\nfi\n"
        )
    };
    format!(
        "#!/usr/bin/env bash\n# {title}\nset -euo pipefail\n\n\
ROOT=\"${{LAW_ROOT:-$(git rev-parse --show-toplevel 2>/dev/null || pwd)}}\"\n\
ARTIFACTS=\"${{LAW_ARTIFACTS:-}}\"\n\
TARGET=\"${{LAW_CONTRACT:-}}\"\n\
if [[ -z \"$TARGET\" ]]; then\n  \
if compgen -G \"$ROOT/specs/*.law\" >/dev/null 2>&1; then TARGET=\"$ROOT/specs\"\n  \
elif [[ -f \"$ROOT/contract.law\" ]]; then TARGET=\"$ROOT/contract.law\"\n  fi\nfi\n\
if [[ -z \"$TARGET\" || ! -e \"$TARGET\" ]]; then\n  {miss_action}\nfi\n\n\
LAW_BIN=\"${{LAW_BIN:-}}\"\n\
if [[ -z \"$LAW_BIN\" || ! -x \"$LAW_BIN\" ]]; then\n  LAW_BIN=\"\"\n  \
for cand in \"$(command -v law 2>/dev/null || true)\" \"/opt/homebrew/bin/law\" \"$HOME/bin/law\" \"$HOME/.cache/universal-laws-target/release/law\"; do\n    \
if [[ -n \"$cand\" && -x \"$cand\" ]]; then LAW_BIN=\"$cand\"; break; fi\n  done\nfi\n\
if [[ -z \"$LAW_BIN\" ]]; then\n  {bin_miss_action}\nfi\n\n{run_block}"
    )
}

fn build_session_hook() -> String {
    build_hook_script(
        "Universal Law v2 SessionStart hook (injects locked constraints before first edit).",
        "law-session-hook",
        0,
        0,
        true,
        "",
    )
}

fn build_post_edit_hook() -> String {
    build_hook_script(
        "Universal Law v2 PostToolUse (Edit|Write) hook (fast static guard after each edit).",
        "law-post-edit-hook",
        0,
        2,
        false,
        "edit violated a locked Law contract. Fix immediately.",
    )
}

fn build_stop_hook() -> String {
    build_hook_script(
        "Universal Law v2 Stop hook (blocks finishing when any contract obligation fails).",
        "law-stop-hook",
        2,
        2,
        false,
        "contract check failed. Fix the defect and re-run before finishing.",
    )
}

fn build_pre_commit_hook() -> String {
    build_hook_script(
        "Universal Law v2 Git pre-commit hook (blocks commits violating specs/*.law or contract.law).",
        "law-pre-commit",
        0,
        1,
        false,
        "contract check failed. Fix before committing.",
    )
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
    "PostToolUse": [
      {
        "matcher": "Edit|Write",
        "hooks": [
          {
            "type": "command",
            "command": ".law/post-edit-hook.sh"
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
    let ui_kit_detected = stack == Stack::NodeTs && detect_ui_kit(dir);
    let contract_body = build_contract(dir, stack, &contract_name);

    let mut created_files = Vec::new();
    let mut skipped_files = Vec::new();

    write_text_file(&contract_path, &contract_body, force, false)?;
    created_files.push(contract_path.clone());

    if ui_kit_detected {
        let ui_fit_path = dir.join("specs/ui_fit_trace.law");
        let ui_fit_body = build_ui_fit_trace_contract(dir, &contract_name);
        if write_text_file(&ui_fit_path, &ui_fit_body, force, false)? {
            created_files.push(ui_fit_path);
        } else {
            skipped_files.push(ui_fit_path);
        }
    }

    if hooks {
        let session_hook = dir.join(".law/session-hook.sh");
        let post_edit_hook = dir.join(".law/post-edit-hook.sh");
        let stop_hook = dir.join(".law/stop-hook.sh");
        let claude_settings = dir.join(".claude/settings.json");
        let pre_commit_hook = dir.join(".githooks/pre-commit");

        let session_body = build_session_hook();
        let post_edit_body = build_post_edit_hook();
        let stop_body = build_stop_hook();
        let pre_commit_body = build_pre_commit_hook();

        for (path, body, exec) in [
            (&session_hook, session_body.as_str(), true),
            (&post_edit_hook, post_edit_body.as_str(), true),
            (&stop_hook, stop_body.as_str(), true),
            (&claude_settings, build_claude_settings(), false),
            (&pre_commit_hook, pre_commit_body.as_str(), true),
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
        ui_kit_detected,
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

        // 5. Generic (empty dir) with hooks
        let gen_dir = temp_dir("generic");
        let res = run(&gen_dir, None, true, false).unwrap();
        assert_eq!(res.stack, Stack::Generic);
        assert!(!res.ui_kit_detected);
        assert!(gen_dir.join(".law/session-hook.sh").is_file());
        assert!(gen_dir.join(".law/post-edit-hook.sh").is_file());
        assert!(gen_dir.join(".law/stop-hook.sh").is_file());
        assert!(gen_dir.join(".claude/settings.json").is_file());
        assert!(gen_dir.join(".githooks/pre-commit").is_file());
        let settings = fs::read_to_string(gen_dir.join(".claude/settings.json")).unwrap();
        assert!(settings.contains("\"PostToolUse\""));
        assert!(settings.contains("\"Edit|Write\""));
        assert!(settings.contains(".law/post-edit-hook.sh"));
        for hook_rel in [
            ".law/session-hook.sh",
            ".law/post-edit-hook.sh",
            ".law/stop-hook.sh",
            ".githooks/pre-commit",
        ] {
            let body = fs::read_to_string(gen_dir.join(hook_rel)).unwrap();
            assert!(body.contains("specs/*.law"), "{hook_rel} missing specs/*.law scan");
            assert!(body.contains("contract.law"), "{hook_rel} missing contract.law fallback");
            assert!(body.contains("/opt/homebrew/bin/law"), "{hook_rel} missing homebrew path");
            assert!(body.contains("command -v law"), "{hook_rel} missing command -v law");
        }
        contract::verify(&res.contract_path, Some(&gen_dir), None, None, false).unwrap();
        let _ = fs::remove_dir_all(&gen_dir);
    }

    #[test]
    fn node_ui_kit_init_emits_kit_first_forbids_and_ui_fit_trace() {
        for (tag, dep) in [
            ("kit_web", "@srbryers/kit-web"),
            ("kit_rn", "@srbryers/kit-rn"),
            ("kit_swiftui", "@srbryers/kit-swiftui"),
        ] {
            let dir = temp_dir(tag);
            fs::write(
                dir.join("package.json"),
                format!("{{\"name\":\"demo\",\"dependencies\":{{\"{dep}\":\"^1.0.0\"}}}}\n"),
            )
            .unwrap();
            fs::create_dir_all(dir.join("src")).unwrap();
            fs::write(
                dir.join("src/App.tsx"),
                "export function App() { return <KitButton>Go</KitButton>; }\n",
            )
            .unwrap();
            fs::write(dir.join("src/App.css"), ".panel { border: 1px solid #333; }\n").unwrap();

            let res = run(&dir, Some("UiDemo"), true, false).unwrap();
            assert_eq!(res.stack, Stack::NodeTs);
            assert!(res.ui_kit_detected, "{dep} should be detected as UI-Kit");

            let body = fs::read_to_string(&res.contract_path).unwrap();
            for pat in [
                "\"<button\"",
                "\"<select\"",
                "\"border-left\"",
                "\"!important\"",
                "\"backdrop-filter\"",
            ] {
                assert!(body.contains(pat), "missing Kit-First forbid {pat} for {dep}");
            }
            // Static contract passes immediately on clean UI-Kit repo
            contract::verify(&res.contract_path, Some(&dir), None, None, false).unwrap();

            // ui_fit_trace.law template is generated with fresh_after and verifies against a fresh receipt
            let ui_fit = dir.join("specs/ui_fit_trace.law");
            assert!(ui_fit.is_file(), "specs/ui_fit_trace.law not created for {dep}");
            let ui_fit_body = fs::read_to_string(&ui_fit).unwrap();
            assert!(ui_fit_body.contains("fresh_after ui_src"));
            assert!(ui_fit_body.contains("@artifacts/ui_fit_trace.json"));

            let arts = dir.join("artifacts");
            fs::create_dir_all(&arts).unwrap();
            fs::write(
                arts.join("ui_fit_trace.json"),
                "{\"total_violations\":0,\"total_errors\":0,\"engines_checked\":2}\n",
            )
            .unwrap();
            contract::verify(&ui_fit, Some(&dir), Some(&arts), None, false).unwrap();

            // Violation in raw HTML button must be caught by generated contract
            fs::write(
                dir.join("src/App.tsx"),
                "export function App() { return <button>Bad</button>; }\n",
            )
            .unwrap();
            assert!(contract::verify(&res.contract_path, Some(&dir), None, None, false).is_err());

            let _ = fs::remove_dir_all(&dir);
        }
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
