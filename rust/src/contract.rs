//! Native Law v2 (`abi contract`) verifier.
//! Enforces Z3-proved monotonic ratchets (`extends` & `--against`),
//! linear-time anti-cheat source bans (`forbid`), cryptographic freshness
//! lineage (`fresh_after`), live `reject` anti-vacuity mutations, and
//! cross-family blind `oracle` checks.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{Read, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant, SystemTime};

use crate::complete::{self, CompleteEvalResult, CompleteSpec, SpecTokens, Tier};
use crate::expr::{self, CmpOp, Expr, Kind, Scalar, Val};
use crate::fast_smt;
use crate::json::{self, Json};
use crate::lexer::{self, LangStyle, LexKind};
use crate::pattern::Pattern;
use crate::png::RgbImage;
use crate::races::{self, RaceAllowEntry, RaceEvalResult, RaceSpec, TimingBound, TimingRhs};
use crate::sha256::sha256_hex;
use crate::singularity::{self, SingularityEvalResult, SingularitySpec};
use crate::trace::{self, TraceAgg, TraceAssertion, TraceEvalResult, TraceSpec};
use crate::universe::{self, EntityMetrics, ExtractedUniverse, ExtractorKind};

const MAX_CONTRACT_BYTES: usize = 65_536;
const MAX_INHERITANCE_DEPTH: usize = 16;

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(static pattern matching mode selector)
pub enum ForbidMode {
    Text,
    IText,
    Symbol,
    Quoted,
    CodeSymbol,
    Call,
    StringLit,
}

impl ForbidMode {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "text" => Some(Self::Text),
            "itext" => Some(Self::IText),
            "symbol" => Some(Self::Symbol),
            "quoted" => Some(Self::Quoted),
            "code_symbol" => Some(Self::CodeSymbol),
            "call" => Some(Self::Call),
            "string_lit" => Some(Self::StringLit),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Text => "text",
            Self::IText => "itext",
            Self::Symbol => "symbol",
            Self::Quoted => "quoted",
            Self::CodeSymbol => "code_symbol",
            Self::Call => "call",
            Self::StringLit => "string_lit",
        }
    }

    fn is_lexed(self) -> bool {
        matches!(self, Self::CodeSymbol | Self::Call | Self::StringLit)
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct ArtifactSpec {
    pub path: String,
    pub fresh_after: Vec<String>,
    /// Optional cryptographic content-hash bindings `(dep_name, json_field_path)` on `json` receipts.
    /// Verifies that `json.<field>` equals Law's freshly computed SHA-256 digest of `dep_name`.
    pub digest_of: Vec<(String, String)>,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct OracleSpec {
    pub path: String,
    pub fresh_after: Vec<String>,
    pub min_families: usize,
    pub max_spotted: Option<i64>,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct ForbidSpec {
    pub mode: ForbidMode,
    pub patterns: Vec<String>,
    pub target: String,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct CheckSpec {
    pub kind: String, // "measure" | "ratchet"
    pub expr_src: String,
    pub expr: Expr,
    pub vars: BTreeMap<String, Kind>,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct UniverseSpec {
    pub kind: ExtractorKind,
    pub sources: Vec<String>,
    pub pattern: Option<String>,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct Contract {
    pub name: String,
    pub own_digest: String,
    pub parent: Option<Box<Contract>>,
    pub sources: BTreeMap<String, Vec<String>>,
    pub jsons: crate::json::SmallMap<String, ArtifactSpec>,
    pub files: crate::json::SmallMap<String, ArtifactSpec>,
    pub images: crate::json::SmallMap<String, ArtifactSpec>,
    pub oracles: crate::json::SmallMap<String, OracleSpec>,
    pub universes: crate::json::SmallMap<String, UniverseSpec>,
    pub completes: crate::json::SmallMap<String, CompleteSpec>,
    pub races: crate::json::SmallMap<String, RaceSpec>,
    pub singularities: crate::json::SmallMap<String, SingularitySpec>,
    pub traces: crate::json::SmallMap<String, TraceSpec>,
    pub forbids: crate::json::SmallMap<String, ForbidSpec>,
    pub checks: crate::json::SmallMap<String, CheckSpec>,
    pub rejects: BTreeMap<String, BTreeMap<String, Scalar>>,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct VerifyError {
    pub message: String,
    pub diagnostics: Option<Json>,
}

impl VerifyError {
    pub fn plain(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            diagnostics: None,
        }
    }

    pub fn with_diagnostics(message: impl Into<String>, diagnostics: Json) -> Self {
        Self {
            message: message.into(),
            diagnostics: Some(diagnostics),
        }
    }

    pub fn to_json(&self) -> Json {
        let mut obj = BTreeMap::new();
        obj.insert("ok".into(), Json::Bool(false));
        obj.insert("error".into(), Json::Str(self.message.clone()));
        if let Some(diag) = &self.diagnostics {
            obj.insert("diagnostics".into(), diag.clone());
        }
        Json::Obj(obj)
    }
}

impl From<String> for VerifyError {
    fn from(message: String) -> Self {
        Self::plain(message)
    }
}

#[derive(Clone, Copy, Default)]
pub struct VerifyOptions<'a> {
    pub root: Option<&'a Path>,
    pub artifacts: Option<&'a Path>,
    pub against: Option<&'a Path>,
    pub trace: Option<&'a Path>,
    pub strict_trace: bool,
    pub need_digests: bool,
}

fn is_valid_name(s: &str) -> bool {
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

fn strip_comment(line: &str) -> String {
    let mut in_quote = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_quote {
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_quote = !in_quote;
        } else if ch == '#' && !in_quote {
            return line[..idx].trim().to_string();
        }
    }
    line.trim().to_string()
}

fn parse_quoted_union(raw: &str) -> Result<Vec<String>, String> {
    let b = raw.as_bytes();
    let mut pos = 0;
    let mut parts = Vec::new();
    while pos < b.len() {
        while pos < b.len() && b[pos].is_ascii_whitespace() {
            pos += 1;
        }
        if pos >= b.len() || b[pos] != b'"' {
            return Err(format!("expected quoted string in {raw:?}"));
        }
        pos += 1;
        let mut s = String::new();
        let mut closed = false;
        while pos < b.len() {
            if b[pos] == b'\\' {
                pos += 1;
                if pos >= b.len() {
                    return Err("unterminated escape".into());
                }
                s.push(match b[pos] {
                    b'n' => '\n',
                    b't' => '\t',
                    b'"' => '"',
                    b'\\' => '\\',
                    other => other as char,
                });
                pos += 1;
            } else if b[pos] == b'"' {
                pos += 1;
                closed = true;
                break;
            } else {
                let rest = std::str::from_utf8(&b[pos..]).map_err(|_| "invalid UTF-8")?;
                let ch = rest.chars().next().unwrap();
                s.push(ch);
                pos += ch.len_utf8();
            }
        }
        if !closed {
            return Err(format!("unterminated string in {raw:?}"));
        }
        if s.is_empty() {
            return Err("empty pattern or path not allowed".into());
        }
        parts.push(s);
        while pos < b.len() && b[pos].is_ascii_whitespace() {
            pos += 1;
        }
        if pos < b.len() {
            if b[pos] != b'|' {
                return Err(format!("expected '|' separator in {raw:?}"));
            }
            pos += 1;
            if pos >= b.len() {
                return Err("trailing '|'".into());
            }
        }
    }
    if parts.is_empty() {
        return Err("expected at least one quoted string".into());
    }
    Ok(parts)
}

fn parse_single_quoted_prefix(raw: &str) -> Result<(String, &str), String> {
    let trimmed = raw.trim_start();
    let b = trimmed.as_bytes();
    if b.first() != Some(&b'"') {
        return Err(format!("expected quoted path in {raw:?}"));
    }
    let mut pos = 1;
    let mut s = String::new();
    while pos < b.len() {
        if b[pos] == b'\\' && pos + 1 < b.len() {
            pos += 1;
            match b[pos] {
                b'n' => s.push('\n'),
                b't' => s.push('\t'),
                b'"' => s.push('"'),
                b'\\' => s.push('\\'),
                other => {
                    s.push('\\');
                    s.push(other as char);
                }
            }
            pos += 1;
        } else if b[pos] == b'"' {
            if s.is_empty() {
                return Err("empty path not allowed".into());
            }
            return Ok((s, trimmed[pos + 1..].trim()));
        } else {
            let rest = std::str::from_utf8(&b[pos..]).map_err(|_| "invalid UTF-8")?;
            let ch = rest.chars().next().unwrap();
            s.push(ch);
            pos += ch.len_utf8();
        }
    }
    Err(format!("unterminated quoted path in {raw:?}"))
}

fn is_subset(parent: &[String], child: &[String]) -> bool {
    let cset = crate::json::bset(child.iter().map(String::as_str));
    parent.iter().all(|p| cset.contains(p.as_str()))
}

fn missing_items(parent: &[String], child: &[String]) -> Vec<String> {
    let cset = crate::json::bset(child.iter().map(String::as_str));
    parent
        .iter()
        .filter(|p| !cset.contains(p.as_str()))
        .cloned()
        .collect()
}

impl Contract {
    pub fn load(path: &Path) -> Result<Self, String> {
        let canon = fs::canonicalize(path)
            .map_err(|e| format!("cannot read contract {}: {e}", path.display()))?;
        let raw = fs::read_to_string(&canon)
            .map_err(|e| format!("cannot read contract {}: {e}", canon.display()))?;
        let mut seen = BTreeSet::new();
        seen.insert(canon.clone());
        Self::parse(
            &raw,
            canon.parent().unwrap_or_else(|| Path::new(".")),
            &seen,
            0,
        )
    }

    fn parse(
        source: &str,
        base_dir: &Path,
        seen: &BTreeSet<PathBuf>,
        depth: usize,
    ) -> Result<Self, String> {
        if depth > MAX_INHERITANCE_DEPTH {
            return Err("extends chain too deep".into());
        }
        if source.len() > MAX_CONTRACT_BYTES {
            return Err("contract too large".into());
        }
        let own_digest = sha256_hex(source.as_bytes());

        let mut name: Option<String> = None;
        let mut saw_abi = false;
        let mut parent: Option<Box<Contract>> = None;
        let mut sources: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut jsons: crate::json::SmallMap<String, ArtifactSpec> = crate::json::SmallMap::new();
        let mut files: crate::json::SmallMap<String, ArtifactSpec> = crate::json::SmallMap::new();
        let mut images: crate::json::SmallMap<String, ArtifactSpec> = crate::json::SmallMap::new();
        let mut oracles: crate::json::SmallMap<String, OracleSpec> = crate::json::SmallMap::new();
        let mut universes: crate::json::SmallMap<String, UniverseSpec> =
            crate::json::SmallMap::new();
        let mut completes: crate::json::SmallMap<String, CompleteSpec> =
            crate::json::SmallMap::new();
        let mut races: crate::json::SmallMap<String, RaceSpec> = crate::json::SmallMap::new();
        let mut singularities: crate::json::SmallMap<String, SingularitySpec> =
            crate::json::SmallMap::new();
        let mut traces: crate::json::SmallMap<String, TraceSpec> = crate::json::SmallMap::new();
        let mut forbids: crate::json::SmallMap<String, ForbidSpec> = crate::json::SmallMap::new();
        let mut checks: crate::json::SmallMap<String, CheckSpec> = crate::json::SmallMap::new();
        let mut rejects: BTreeMap<String, BTreeMap<String, Scalar>> = BTreeMap::new();

        let mut raw_checks: Vec<(usize, String, String, String)> = Vec::new();
        let mut raw_rejects: Vec<(usize, String, String)> = Vec::new();
        let mut saw_decl = false;
        let mut active_complete: Option<PendingComplete> = None;
        let mut active_race: Option<PendingRace> = None;
        let mut active_singularity: Option<PendingSingularity> = None;
        let mut active_trace: Option<PendingTrace> = None;

        for (idx, raw_line) in source.lines().enumerate() {
            let lineno = idx + 1;
            let s = strip_comment(raw_line);
            if s.is_empty() {
                continue;
            }
            let step = (|| -> Result<(), String> {
                if let Some(pr) = active_race.as_mut() {
                    if s == "}" {
                        let pending = active_race.take().unwrap();
                        let pline = pending.lineno;
                        finalize_race(pending, &parent, &mut races)
                            .map_err(|e| format!("(race at line {pline}) {e}"))?;
                        return Ok(());
                    }
                    if let Some(before_close) = s.strip_suffix('}') {
                        let trimmed = before_close.trim();
                        if !trimmed.is_empty() {
                            apply_race_clause(pr, trimmed)?;
                        }
                        let pending = active_race.take().unwrap();
                        let pline = pending.lineno;
                        finalize_race(pending, &parent, &mut races)
                            .map_err(|e| format!("(race at line {pline}) {e}"))?;
                        return Ok(());
                    }
                    apply_race_clause(pr, &s)?;
                    return Ok(());
                }
                if let Some(ps) = active_singularity.as_mut() {
                    if ps.braced {
                        if s == "}" {
                            let pending = active_singularity.take().unwrap();
                            let pline = pending.lineno;
                            finalize_singularity(pending, &parent, &mut singularities)
                                .map_err(|e| format!("(singularity at line {pline}) {e}"))?;
                            return Ok(());
                        }
                        if let Some(before_close) = s.strip_suffix('}') {
                            let trimmed = before_close.trim();
                            if !trimmed.is_empty() {
                                apply_singularity_clause(ps, trimmed)?;
                            }
                            let pending = active_singularity.take().unwrap();
                            let pline = pending.lineno;
                            finalize_singularity(pending, &parent, &mut singularities)
                                .map_err(|e| format!("(singularity at line {pline}) {e}"))?;
                            return Ok(());
                        }
                        apply_singularity_clause(ps, &s)?;
                        return Ok(());
                    } else if is_singularity_clause_line(&s) {
                        apply_singularity_clause(ps, &s)?;
                        return Ok(());
                    } else {
                        let pending = active_singularity.take().unwrap();
                        let pline = pending.lineno;
                        finalize_singularity(pending, &parent, &mut singularities)
                            .map_err(|e| format!("(singularity at line {pline}) {e}"))?;
                    }
                }
                if let Some(pt) = active_trace.as_mut() {
                    if pt.braced {
                        if s == "}" {
                            let pending = active_trace.take().unwrap();
                            let pline = pending.lineno;
                            finalize_trace(pending, &parent, &mut traces)
                                .map_err(|e| format!("(trace at line {pline}) {e}"))?;
                            return Ok(());
                        }
                        if let Some(before_close) = s.strip_suffix('}') {
                            let trimmed = before_close.trim();
                            if !trimmed.is_empty() {
                                apply_trace_clause(pt, trimmed)?;
                            }
                            let pending = active_trace.take().unwrap();
                            let pline = pending.lineno;
                            finalize_trace(pending, &parent, &mut traces)
                                .map_err(|e| format!("(trace at line {pline}) {e}"))?;
                            return Ok(());
                        }
                        apply_trace_clause(pt, &s)?;
                        return Ok(());
                    } else if is_trace_clause_line(&s) {
                        apply_trace_clause(pt, &s)?;
                        return Ok(());
                    } else {
                        let pending = active_trace.take().unwrap();
                        let pline = pending.lineno;
                        finalize_trace(pending, &parent, &mut traces)
                            .map_err(|e| format!("(trace at line {pline}) {e}"))?;
                    }
                }
                if let Some(pc) = active_complete.as_mut() {
                    if is_complete_clause_line(&s) {
                        apply_complete_clause(pc, &s)?;
                        return Ok(());
                    }
                }
                if let Some(pending) = active_complete.take() {
                    let pline = pending.lineno;
                    finalize_complete(pending, &parent, &mut completes)
                        .map_err(|e| format!("(complete at line {pline}) {e}"))?;
                }

                if name.is_none() {
                    let rest = s
                        .strip_prefix("law ")
                        .map(str::trim)
                        .ok_or_else(|| "expected `law <Name>` header".to_string())?;
                    if !is_valid_name(rest) {
                        return Err(format!("invalid law name {rest:?}"));
                    }
                    name = Some(rest.to_string());
                    return Ok(());
                }
                if !saw_abi {
                    if s != "abi contract" {
                        return Err("expected `abi contract` after law header".into());
                    }
                    saw_abi = true;
                    return Ok(());
                }
                if let Some(rest) = s.strip_prefix("extends ") {
                    if parent.is_some() {
                        return Err("duplicate extends".into());
                    }
                    if saw_decl {
                        return Err("extends must precede declarations".into());
                    }
                    let rel = rest.trim();
                    if rel.is_empty() || rel.contains(char::is_whitespace) {
                        return Err("invalid extends path".into());
                    }
                    let pfile = fs::canonicalize(base_dir.join(rel)).map_err(|_| {
                        format!(
                            "parent contract not found: {}",
                            base_dir.join(rel).display()
                        )
                    })?;
                    if seen.contains(&pfile) {
                        return Err(format!("cyclic extends: {}", pfile.display()));
                    }
                    let psrc = fs::read_to_string(&pfile)
                        .map_err(|e| format!("cannot read parent {}: {e}", pfile.display()))?;
                    let mut next_seen = seen.clone();
                    next_seen.insert(pfile.clone());
                    let p = Contract::parse(
                        &psrc,
                        pfile.parent().unwrap_or_else(|| Path::new(".")),
                        &next_seen,
                        depth + 1,
                    )?;
                    sources = p.sources.clone();
                    jsons = p.jsons.clone();
                    files = p.files.clone();
                    images = p.images.clone();
                    oracles = p.oracles.clone();
                    universes = p.universes.clone();
                    completes = p.completes.clone();
                    races = p.races.clone();
                    singularities = p.singularities.clone();
                    traces = p.traces.clone();
                    forbids = p.forbids.clone();
                    checks = p.checks.clone();
                    rejects = p.rejects.clone();
                    parent = Some(Box::new(p));
                    return Ok(());
                }

                saw_decl = true;

                if let Some(rest) = s.strip_prefix("sources ") {
                    let (lhs, rhs) = rest
                        .split_once('=')
                        .ok_or_else(|| "expected `sources <name> = \"...\"`".to_string())?;
                    let key = lhs.trim();
                    if !is_valid_name(key) {
                        return Err(format!("invalid sources name {key:?}"));
                    }
                    let globs = parse_quoted_union(rhs.trim())?;
                    if let Some(p) = &parent {
                        if let Some(pglobs) = p.sources.get(key) {
                            if !is_subset(pglobs, &globs) {
                                return Err(format!(
                                    "child cannot drop inherited source globs {:?} on {}",
                                    missing_items(pglobs, &globs),
                                    key
                                ));
                            }
                        }
                    }
                    sources.insert(key.to_string(), globs);
                    return Ok(());
                }

                if let Some((art_kind, rest)) = s
                    .strip_prefix("json ")
                    .map(|r| ("json", r))
                    .or_else(|| s.strip_prefix("files ").map(|r| ("files", r)))
                    .or_else(|| s.strip_prefix("image ").map(|r| ("image", r)))
                {
                    let (lhs, rhs) = rest
                        .split_once('=')
                        .ok_or_else(|| "expected `<kind> <name> = \"...\"`".to_string())?;
                    let key = lhs.trim();
                    if !is_valid_name(key) {
                        return Err(format!("invalid artifact name {key:?}"));
                    }
                    let (path_str, tail) = parse_single_quoted_prefix(rhs)?;
                    let mut deps: Vec<String> = Vec::new();
                    let mut digest_bindings: Vec<(String, String)> = Vec::new();
                    let mut rem = tail.trim();
                    while !rem.is_empty() {
                        if let Some(after) = rem.strip_prefix("fresh_after ") {
                            let (seg, next_rem) = match after.find(" digest_of ") {
                                Some(pos) => (&after[..pos], after[pos + 1..].trim()),
                                None => (after, ""),
                            };
                            let d: Vec<String> = seg
                                .split(',')
                                .map(str::trim)
                                .filter(|x| !x.is_empty())
                                .map(String::from)
                                .collect();
                            if d.is_empty() {
                                return Err("empty fresh_after list".into());
                            }
                            deps.extend(d);
                            rem = next_rem;
                        } else if let Some(after) = rem.strip_prefix("digest_of ") {
                            if art_kind != "json" {
                                return Err(format!(
                                    "digest_of is only supported on json artifacts (not {art_kind})"
                                ));
                            }
                            let (seg, next_rem) = match after.find(" fresh_after ") {
                                Some(pos) => (&after[..pos], after[pos + 1..].trim()),
                                None => (after, ""),
                            };
                            for item in seg.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                                let (dep, field) = if let Some((d, f_raw)) = item.split_once(" at ")
                                {
                                    let (f, extra) = parse_single_quoted_prefix(f_raw.trim())?;
                                    if !extra.trim().is_empty() {
                                        return Err(format!(
                                            "unexpected trailing tokens after digest_of field: {extra:?}"
                                        ));
                                    }
                                    (d.trim().to_string(), f)
                                } else {
                                    (item.to_string(), "source_sha256".to_string())
                                };
                                if !is_valid_name(&dep) {
                                    return Err(format!("invalid digest_of target {dep:?}"));
                                }
                                digest_bindings.push((dep, field));
                            }
                            if digest_bindings.is_empty() {
                                return Err("empty digest_of list".into());
                            }
                            rem = next_rem;
                        } else {
                            return Err(format!("unexpected trailing clause {rem:?}"));
                        }
                    }
                    if let Some(p) = &parent {
                        let ptable = match art_kind {
                            "json" => &p.jsons,
                            "files" => &p.files,
                            "image" => &p.images,
                            _ => unreachable!(),
                        };
                        if let Some(pspec) = ptable.get(key) {
                            if !is_subset(&pspec.fresh_after, &deps) {
                                return Err(format!(
                                    "child cannot drop inherited fresh_after dependencies {:?} on {}",
                                    missing_items(&pspec.fresh_after, &deps),
                                    key
                                ));
                            }
                            for binding in &pspec.digest_of {
                                if !digest_bindings.contains(binding) {
                                    return Err(format!(
                                        "child cannot drop inherited digest_of binding {} (at {:?}) on {}",
                                        binding.0, binding.1, key
                                    ));
                                }
                            }
                        }
                    }
                    let spec = ArtifactSpec {
                        path: path_str,
                        fresh_after: deps,
                        digest_of: digest_bindings,
                    };
                    match art_kind {
                        "json" => {
                            jsons.insert(key.to_string(), spec);
                        }
                        "files" => {
                            files.insert(key.to_string(), spec);
                        }
                        "image" => {
                            images.insert(key.to_string(), spec);
                        }
                        _ => unreachable!(),
                    }
                    return Ok(());
                }

                if let Some(rest) = s.strip_prefix("oracle ") {
                    let (lhs, rhs) = rest
                        .split_once('=')
                        .ok_or_else(|| "expected `oracle <name> = \"...\"`".to_string())?;
                    let key = lhs.trim();
                    if !is_valid_name(key) {
                        return Err(format!("invalid oracle name {key:?}"));
                    }
                    let (path_str, tail) = parse_single_quoted_prefix(rhs)?;
                    let mut deps = Vec::new();
                    let mut min_families: usize = 1;
                    let mut max_spotted: Option<i64> = None;
                    if !tail.is_empty() {
                        let toks: Vec<&str> = tail.split_whitespace().collect();
                        let mut i = 0;
                        while i < toks.len() {
                            match toks[i] {
                                "fresh_after" => {
                                    i += 1;
                                    let mut parts = Vec::new();
                                    while i < toks.len()
                                        && toks[i] != "min_families"
                                        && toks[i] != "max_spotted"
                                    {
                                        parts.push(toks[i]);
                                        i += 1;
                                    }
                                    deps = parts
                                        .join(" ")
                                        .split(',')
                                        .map(str::trim)
                                        .filter(|x| !x.is_empty())
                                        .map(String::from)
                                        .collect();
                                    if deps.is_empty() {
                                        return Err("empty fresh_after list".into());
                                    }
                                }
                                "min_families" => {
                                    i += 1;
                                    let v = toks.get(i).ok_or_else(|| {
                                        "expected integer after min_families".to_string()
                                    })?;
                                    min_families = v
                                        .parse::<usize>()
                                        .map_err(|_| "min_families expects integer".to_string())?;
                                    if min_families < 1 {
                                        return Err("min_families must be >= 1".into());
                                    }
                                    i += 1;
                                }
                                "max_spotted" => {
                                    i += 1;
                                    let v = toks.get(i).ok_or_else(|| {
                                        "expected integer after max_spotted".to_string()
                                    })?;
                                    let n = v.parse::<i64>().map_err(|_| {
                                        "max_spotted expects non-negative integer".to_string()
                                    })?;
                                    if n < 0 {
                                        return Err("max_spotted must be >= 0".into());
                                    }
                                    max_spotted = Some(n);
                                    i += 1;
                                }
                                other => return Err(format!("unexpected oracle option {other:?}")),
                            }
                        }
                    }
                    if let Some(p) = &parent {
                        if let Some(po) = p.oracles.get(key) {
                            if !is_subset(&po.fresh_after, &deps) {
                                return Err(format!(
                                    "child cannot drop fresh_after on oracle {key}"
                                ));
                            }
                            if min_families < po.min_families {
                                return Err(format!(
                                    "child cannot lower min_families on oracle {key} ({min_families} < {})",
                                    po.min_families
                                ));
                            }
                            if let Some(pmax) = po.max_spotted {
                                match max_spotted {
                                    Some(cmax) if cmax <= pmax => {}
                                    _ => {
                                        return Err(format!(
                                            "child cannot weaken max_spotted on oracle {key}"
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    oracles.insert(
                        key.to_string(),
                        OracleSpec {
                            path: path_str,
                            fresh_after: deps,
                            min_families,
                            max_spotted,
                        },
                    );
                    return Ok(());
                }

                if let Some(rest) = s.strip_prefix("universe ") {
                    let (lhs, rhs) = rest.split_once('=').ok_or_else(|| {
                        "expected `universe <name> = extract <kind> from <sources>`".to_string()
                    })?;
                    let key = lhs.trim();
                    if !is_valid_name(key) {
                        return Err(format!("invalid universe name {key:?}"));
                    }
                    let after_extract = rhs.trim().strip_prefix("extract ").ok_or_else(|| {
                        "universe requires `extract <kind> from <sources>`".to_string()
                    })?;
                    let (kind_raw, from_raw) =
                        after_extract.split_once(" from ").ok_or_else(|| {
                            "universe requires `extract <kind> from <sources>`".to_string()
                        })?;
                    let kind = ExtractorKind::parse(kind_raw.trim()).ok_or_else(|| {
                        format!(
                            "unknown universe extractor {:?} (expected files, exported_symbols, pattern_matches, rust_state_machines, ts_state_machines, swift_state_machines, sql_status_machines, async_races, bridge_pairs, css_cascade_clobbers, css_blanket_important, or css_inflated_mobile_icons)",
                            kind_raw.trim()
                        )
                    })?;
                    let (sources_raw, pattern) = if let Some((s_part, m_part)) =
                        from_raw.split_once(" matching ")
                    {
                        let (pat_str, rem) = parse_single_quoted_prefix(m_part)?;
                        if !rem.is_empty() {
                            return Err(format!(
                                "unexpected trailing tokens after matching pattern in universe {key}: {rem:?}"
                            ));
                        }
                        if !matches!(
                            kind,
                            ExtractorKind::ExportedSymbols | ExtractorKind::PatternMatches
                        ) {
                            return Err(format!(
                                "universe {key}: `matching` is only supported for exported_symbols and pattern_matches"
                            ));
                        }
                        Pattern::compile(&pat_str).map_err(|e| {
                            format!("universe {key}: invalid matching regex {pat_str:?}: {e}")
                        })?;
                        (s_part, Some(pat_str))
                    } else {
                        if kind == ExtractorKind::PatternMatches {
                            return Err(format!(
                                "universe {key} (pattern_matches): requires `matching \"<pattern>\"`"
                            ));
                        }
                        (from_raw, None)
                    };
                    let src_names: Vec<String> = sources_raw
                        .split('|')
                        .map(str::trim)
                        .filter(|x| !x.is_empty())
                        .map(String::from)
                        .collect();
                    if src_names.is_empty() {
                        return Err("universe requires at least one source set after 'from'".into());
                    }
                    for sn in &src_names {
                        if !is_valid_name(sn) {
                            return Err(format!(
                                "invalid source set name {sn:?} in universe {key}"
                            ));
                        }
                    }
                    if let Some(p) = &parent {
                        if let Some(pu) = p.universes.get(key) {
                            if pu.kind != kind {
                                return Err(format!(
                                    "child cannot change extractor kind of inherited universe {key} ({} -> {})",
                                    pu.kind.as_str(),
                                    kind.as_str()
                                ));
                            }
                            if pu.pattern != pattern {
                                return Err(format!(
                                    "child cannot change matching pattern of inherited universe {key} ({:?} -> {:?})",
                                    pu.pattern, pattern
                                ));
                            }
                            if !is_subset(&pu.sources, &src_names) {
                                return Err(format!(
                                    "child cannot drop inherited source sets {:?} on universe {key}",
                                    missing_items(&pu.sources, &src_names)
                                ));
                            }
                        }
                    }
                    universes.insert(
                        key.to_string(),
                        UniverseSpec {
                            kind,
                            sources: src_names,
                            pattern,
                        },
                    );
                    return Ok(());
                }

                if let Some(rest) = s.strip_prefix("singularity ") {
                    let ((key, uni), inline_tail, braced, closed) = split_singularity_header(rest)?;
                    let base_override = singularities.get(&key).cloned();
                    let mut pending =
                        PendingSingularity::new(lineno, key, uni, braced, base_override)?;
                    if !inline_tail.is_empty() {
                        for stmt in inline_tail.split(';') {
                            let st = stmt.trim();
                            if !st.is_empty() {
                                apply_singularity_clause(&mut pending, st)?;
                            }
                        }
                    }
                    if closed {
                        finalize_singularity(pending, &parent, &mut singularities)?;
                    } else {
                        active_singularity = Some(pending);
                    }
                    return Ok(());
                }

                if let Some(rest) = s.strip_prefix("trace ") {
                    let (key, inline_tail, braced, closed) = split_trace_header(rest)?;
                    let base_override = traces.get(&key).cloned();
                    let mut pending = PendingTrace::new(lineno, key, braced, base_override);
                    if !inline_tail.is_empty() {
                        for stmt in inline_tail.split(';') {
                            let st = stmt.trim();
                            if !st.is_empty() {
                                apply_trace_clause(&mut pending, st)?;
                            }
                        }
                    }
                    if closed {
                        finalize_trace(pending, &parent, &mut traces)?;
                    } else {
                        active_trace = Some(pending);
                    }
                    return Ok(());
                }

                if let Some(rest) = s.strip_prefix("complete ") {
                    let (head, inline_tail) = split_complete_header(rest)?;
                    let (key, uni) = head;
                    let base_override = completes.get(&key).cloned();
                    let mut pending = PendingComplete::new(lineno, key, uni, base_override)?;
                    if !inline_tail.is_empty() {
                        apply_complete_clause(&mut pending, inline_tail)?;
                    }
                    active_complete = Some(pending);
                    return Ok(());
                }

                if let Some(rest) = s.strip_prefix("race ") {
                    let ((key, uni), inline_body, closed) = split_race_header(rest)?;
                    let base_override = races.get(&key).cloned();
                    let mut pending = PendingRace::new(lineno, key, uni, base_override)?;
                    if !inline_body.is_empty() {
                        for stmt in inline_body.split(';') {
                            let st = stmt.trim();
                            if !st.is_empty() {
                                apply_race_clause(&mut pending, st)?;
                            }
                        }
                    }
                    if closed {
                        finalize_race(pending, &parent, &mut races)?;
                    } else {
                        active_race = Some(pending);
                    }
                    return Ok(());
                }

                if let Some(rest) = s.strip_prefix("forbid ") {
                    let (mode_str, after_mode) = rest
                        .split_once(char::is_whitespace)
                        .ok_or_else(|| "invalid forbid declaration".to_string())?;
                    let mode = ForbidMode::parse(mode_str.trim())
                        .ok_or_else(|| format!("unknown forbid mode {mode_str:?}"))?;
                    let (lhs, rhs) = after_mode.trim_start().split_once('=').ok_or_else(|| {
                        "expected `forbid <mode> <name> = \"...\" in <sources>`".to_string()
                    })?;
                    let key = lhs.trim();
                    if !is_valid_name(key) {
                        return Err(format!("invalid forbid name {key:?}"));
                    }
                    let (pat_raw, target_raw) = rhs
                        .rsplit_once(" in ")
                        .ok_or_else(|| "forbid requires `in <source_set>`".to_string())?;
                    let target = target_raw.trim();
                    if !is_valid_name(target) {
                        return Err(format!("invalid forbid target {target:?}"));
                    }
                    let patterns = parse_quoted_union(pat_raw.trim())?;
                    if let Some(p) = &parent {
                        if let Some(pf) = p.forbids.get(key) {
                            if pf.mode != mode || pf.target != target {
                                return Err(format!(
                                    "cannot change mode/target of inherited forbid {key}"
                                ));
                            }
                            if !is_subset(&pf.patterns, &patterns) {
                                return Err(format!(
                                    "child cannot drop forbidden patterns {:?} from {key}",
                                    missing_items(&pf.patterns, &patterns)
                                ));
                            }
                        }
                    }
                    forbids.insert(
                        key.to_string(),
                        ForbidSpec {
                            mode,
                            patterns,
                            target: target.to_string(),
                        },
                    );
                    return Ok(());
                }

                if let Some(rest) = s
                    .strip_prefix("measure ")
                    .or_else(|| s.strip_prefix("ratchet "))
                {
                    let kind = if s.starts_with("measure ") {
                        "measure"
                    } else {
                        "ratchet"
                    };
                    let (lhs, rhs) = rest
                        .split_once('=')
                        .ok_or_else(|| format!("expected `{kind} <name> = <expr>`"))?;
                    let key = lhs.trim();
                    if !is_valid_name(key) {
                        return Err(format!("invalid check name {key:?}"));
                    }
                    raw_checks.push((
                        lineno,
                        kind.to_string(),
                        key.to_string(),
                        rhs.trim().to_string(),
                    ));
                    return Ok(());
                }

                if let Some(rest) = s.strip_prefix("reject ") {
                    let (lhs, rhs) = rest.split_once(':').ok_or_else(|| {
                        "expected `reject <name>: <field> = <literal>`".to_string()
                    })?;
                    let key = lhs.trim();
                    if !is_valid_name(key) {
                        return Err(format!("invalid reject target {key:?}"));
                    }
                    raw_rejects.push((lineno, key.to_string(), rhs.trim().to_string()));
                    return Ok(());
                }

                Err(format!("invalid statement: {s}"))
            })();
            if let Err(e) = step {
                return Err(format!("line {lineno}: {e}"));
            }
        }

        if let Some(pending) = active_race.take() {
            return Err(format!(
                "line {}: unterminated `race {}` block (missing closing '}}')",
                pending.lineno, pending.name
            ));
        }

        if let Some(pending) = active_complete.take() {
            let ln = pending.lineno;
            finalize_complete(pending, &parent, &mut completes)
                .map_err(|e| format!("line {ln}: {e}"))?;
        }

        if let Some(pending) = active_singularity.take() {
            if pending.braced {
                return Err(format!(
                    "line {}: unterminated `singularity {}` block (missing closing '}}')",
                    pending.lineno, pending.name
                ));
            }
            let ln = pending.lineno;
            finalize_singularity(pending, &parent, &mut singularities)
                .map_err(|e| format!("line {ln}: {e}"))?;
        }

        if let Some(pending) = active_trace.take() {
            if pending.braced {
                return Err(format!(
                    "line {}: unterminated `trace {}` block (missing closing '}}')",
                    pending.lineno, pending.name
                ));
            }
            let ln = pending.lineno;
            finalize_trace(pending, &parent, &mut traces).map_err(|e| format!("line {ln}: {e}"))?;
        }

        let name = name.ok_or_else(|| "missing `law <Name>` header".to_string())?;
        if !saw_abi {
            return Err("missing `abi contract` header".into());
        }

        let all_artifacts: BTreeSet<String> = sources
            .keys()
            .chain(jsons.keys())
            .chain(files.keys())
            .chain(images.keys())
            .chain(oracles.keys())
            .cloned()
            .collect();

        for (k, spec) in &jsons {
            for dep in &spec.fresh_after {
                if !all_artifacts.contains(dep) || dep == k {
                    return Err(format!("json {k}: unknown fresh_after target {dep:?}"));
                }
            }
            for (dep, _) in &spec.digest_of {
                if !all_artifacts.contains(dep) || dep == k {
                    return Err(format!("json {k}: unknown digest_of target {dep:?}"));
                }
            }
        }
        for (k, spec) in &files {
            for dep in &spec.fresh_after {
                if !all_artifacts.contains(dep) || dep == k {
                    return Err(format!("files {k}: unknown fresh_after target {dep:?}"));
                }
            }
        }
        for (k, spec) in &images {
            for dep in &spec.fresh_after {
                if !all_artifacts.contains(dep) || dep == k {
                    return Err(format!("image {k}: unknown fresh_after target {dep:?}"));
                }
            }
        }
        for (k, spec) in &oracles {
            for dep in &spec.fresh_after {
                if !all_artifacts.contains(dep) || dep == k {
                    return Err(format!("oracle {k}: unknown fresh_after target {dep:?}"));
                }
            }
        }
        for (k, spec) in &forbids {
            if !sources.contains_key(&spec.target) {
                return Err(format!("forbid {k}: unknown source set {:?}", spec.target));
            }
        }
        for (k, uspec) in &universes {
            for sn in &uspec.sources {
                if !sources.contains_key(sn) {
                    return Err(format!("universe {k}: unknown source set {sn:?}"));
                }
            }
        }
        let mut universe_to_complete: BTreeMap<String, String> = BTreeMap::new();
        for (k, cspec) in &completes {
            if !universes.contains_key(&cspec.universe) {
                return Err(format!(
                    "complete {k}: unknown universe {:?}",
                    cspec.universe
                ));
            }
            if !jsons.contains_key(&cspec.registry) {
                return Err(format!(
                    "complete {k}: unknown json registry {:?}",
                    cspec.registry
                ));
            }
            if let Some(sp) = &cspec.specs {
                if !sources.contains_key(sp) {
                    return Err(format!("complete {k}: unknown specs source set {sp:?}"));
                }
            }
            if let Some(rc) = &cspec.receipt {
                if !jsons.contains_key(rc) {
                    return Err(format!("complete {k}: unknown receipt json {rc:?}"));
                }
            }
            if let Some(bl) = &cspec.baseline {
                if !jsons.contains_key(bl) {
                    return Err(format!("complete {k}: unknown baseline json {bl:?}"));
                }
            }
            if cspec.min_tier >= Tier::SpecCodeBound && cspec.specs.is_none() {
                return Err(format!(
                    "complete {k}: min_tier {} requires `specs <sources_name>`",
                    cspec.min_tier.as_str()
                ));
            }
            if cspec.min_tier >= Tier::InductiveProved && cspec.receipt.is_none() {
                return Err(format!(
                    "complete {k}: min_tier {} requires `receipt <json_name>`",
                    cspec.min_tier.as_str()
                ));
            }
            if let Some(prev) = universe_to_complete.insert(cspec.universe.clone(), k.clone()) {
                return Err(format!(
                    "duplicate complete rules {prev:?} and {k:?} targeting the same universe {:?}",
                    cspec.universe
                ));
            }
        }

        for (k, rspec) in &races {
            let Some(uspec) = universes.get(&rspec.universe) else {
                return Err(format!("race {k}: unknown universe {:?}", rspec.universe));
            };
            if !matches!(
                uspec.kind,
                ExtractorKind::AsyncRaces | ExtractorKind::BridgePairs
            ) {
                return Err(format!(
                    "race {k}: universe {:?} uses extractor {}, expected async_races or bridge_pairs",
                    rspec.universe,
                    uspec.kind.as_str()
                ));
            }
            if let Some(tb) = &rspec.js_fallback_ms {
                if let TimingRhs::JsonField(field) = &tb.rhs {
                    let root_name = field.split('.').next().unwrap_or("");
                    if !jsons.contains_key(root_name) {
                        return Err(format!(
                            "race {k}: unknown json artifact {root_name:?} in js_fallback_ms ({field})"
                        ));
                    }
                }
            }
        }

        for (k, sspec) in &singularities {
            if !universes.contains_key(&sspec.universe) {
                return Err(format!(
                    "singularity {k}: unknown universe {:?}",
                    sspec.universe
                ));
            }
        }

        let json_names = crate::json::bset(jsons.keys().cloned());
        let count_names = crate::json::bset(sources.keys().chain(files.keys()).cloned());
        let image_names = crate::json::bset(images.keys().cloned());
        let universe_names = crate::json::bset(universes.keys().cloned());

        for (lineno, kind, key, rhs) in raw_checks {
            let (expr, vars) = expr::parse_and_typecheck(
                &rhs,
                &json_names,
                &count_names,
                &image_names,
                &universe_names,
            )
            .map_err(|e| format!("line {lineno}: {e}"))?;
            // Ensure completeness partition probes target a universe that has a `complete` rule
            for var in vars.keys() {
                if let Some(u_name) = complete_probe_universe(var) {
                    if !universe_to_complete.contains_key(u_name) {
                        return Err(format!(
                            "line {lineno}: probe {var} requires a `complete <name> on {u_name}` declaration"
                        ));
                    }
                }
            }
            checks.insert(
                key,
                CheckSpec {
                    kind,
                    expr_src: rhs,
                    expr,
                    vars,
                },
            );
        }

        for (lineno, key, rhs) in raw_rejects {
            let chk = checks
                .get(&key)
                .ok_or_else(|| format!("line {lineno}: reject references unknown check {key:?}"))?;
            let mut muts = BTreeMap::new();
            for item in split_reject_items(&rhs)? {
                let (field_raw, val_raw) = item
                    .split_once('=')
                    .ok_or_else(|| format!("line {lineno}: invalid reject mutation {item:?}"))?;
                // Normalize spaces inside probe calls like `pixel_rmse(a, b)` -> `pixel_rmse(a,b)`
                let field = normalize_reject_field(field_raw.trim());
                let expected_kind = chk.vars.get(&field).ok_or_else(|| {
                    format!(
                        "line {lineno}: reject field {field:?} is not referenced in check {key:?}"
                    )
                })?;
                let val = expr::parse_scalar_literal(val_raw.trim())
                    .map_err(|e| format!("line {lineno}: {e}"))?;
                if val.kind() != *expected_kind {
                    return Err(format!(
                        "line {lineno}: {field}: expected {}, got {}",
                        expected_kind.name(),
                        val.kind().name()
                    ));
                }
                muts.insert(field, val);
            }
            if muts.is_empty() {
                return Err(format!("line {lineno}: empty reject mutation"));
            }
            rejects.insert(key, muts);
        }

        if checks.is_empty()
            && forbids.is_empty()
            && oracles.is_empty()
            && completes.is_empty()
            && races.is_empty()
            && singularities.is_empty()
            && traces.is_empty()
        {
            return Err(
                "contract must declare at least one forbid, measure, ratchet, oracle, complete, race, singularity, or trace"
                    .into(),
            );
        }

        let missing_rejects: Vec<&String> = checks
            .keys()
            .filter(|k| !rejects.contains_key(*k))
            .collect();
        if !missing_rejects.is_empty() {
            return Err(format!(
                "one reject control per measure/ratchet required; missing: {:?}",
                missing_rejects
            ));
        }

        Ok(Contract {
            name,
            own_digest,
            parent,
            sources,
            jsons,
            files,
            images,
            oracles,
            universes,
            completes,
            races,
            singularities,
            traces,
            forbids,
            checks,
            rejects,
        })
    }

    pub fn chain_digests(&self) -> Vec<(String, String)> {
        let mut chain = match &self.parent {
            Some(p) => p.chain_digests(),
            None => Vec::new(),
        };
        chain.push((self.name.clone(), self.own_digest.clone()));
        chain
    }

    pub fn prove_static(
        &self,
        baseline: Option<&Contract>,
    ) -> Result<(Vec<String>, String), String> {
        let mut obligations = Vec::new();

        // 1. Self-falsify every forbid matcher (and verify comment-safety on lexed modes)
        for (key, spec) in &self.forbids {
            for pat in &spec.patterns {
                let sample = synthetic_violation(spec.mode, pat);
                if spec.mode.is_lexed() {
                    if forbid_matches_lexed(spec.mode, pat, &sample, LangStyle::RustSwift).is_none()
                    {
                        return Err(format!("forbid {key}: self-test failed for {pat:?}"));
                    }
                    let comment_only = format!("// {sample}\n");
                    if forbid_matches_lexed(spec.mode, pat, &comment_only, LangStyle::RustSwift)
                        .is_some()
                    {
                        return Err(format!(
                            "forbid {key}: comment-isolation self-test failed for {pat:?}"
                        ));
                    }
                } else if !forbid_matches_line(spec.mode, pat, &sample) {
                    return Err(format!("forbid {key}: self-test failed for {pat:?}"));
                }
            }
            obligations.push(format!("forbid_self_test {key}"));
        }

        // 1b. Automatic static anti-vacuity self-tests for every `complete` rule (Axiom A4)
        for (key, cspec) in &self.completes {
            complete::run_static_self_test(key, cspec)?;
            obligations.push(format!("complete_self_test {key}"));
        }

        // 1c. Exact-rational SMT bound checks + automatic anti-vacuity self-tests for every `race` rule (Axiom A4)
        for (key, rspec) in &self.races {
            races::prove_race_static_smt(key, rspec)?;
            obligations.push(format!("race_smt {key}"));
            races::run_static_self_test(key, rspec)?;
            obligations.push(format!("race_self_test {key}"));
        }

        // 1d. Exact-rational SMT bound checks + anti-stuffing self-tests for every `singularity` rule
        for (key, sspec) in &self.singularities {
            singularity::prove_singularity_static_smt(key, sspec)?;
            obligations.push(format!("singularity_smt {key}"));
            singularity::run_static_self_test(key, sspec)?;
            obligations.push(format!("singularity_self_test {key}"));
        }

        // 1e. Exact-rational SMT satisfiability checks for every `trace` rule
        for (key, tspec) in &self.traces {
            trace::prove_trace_static_smt(key, tspec)?;
            obligations.push(format!("trace_smt {key}"));
        }

        // 2. Collect Z3 jobs only when the exact-rational fast prover cannot certify them
        type Z3Job = (String, BTreeMap<String, Kind>, Vec<String>, &'static str);
        let mut jobs: Vec<Z3Job> = Vec::new();
        for (key, spec) in &self.checks {
            match fast_smt::prove_satisfiable(&spec.expr, &spec.vars) {
                Some(true) => obligations.push(format!("satisfiable {key}")),
                Some(false) => {
                    return Err(format!("satisfiable {key}: expected sat, got unsat"));
                }
                None => {
                    let env = make_env(&spec.vars);
                    let pred = expr::to_smt(&spec.expr, &env)?;
                    jobs.push((
                        format!("satisfiable {key}"),
                        spec.vars.clone(),
                        vec![pred],
                        "sat",
                    ));
                }
            }

            match fast_smt::prove_reject_sat(&spec.expr, &spec.vars, &self.rejects[key]) {
                Some(true) => obligations.push(format!("reject_static {key}")),
                Some(false) => {
                    return Err(format!("reject_static {key}: expected sat, got unsat"));
                }
                None => {
                    let env = make_env(&spec.vars);
                    let pred = expr::to_smt(&spec.expr, &env)?;
                    let mut mut_terms = Vec::new();
                    for (field, val) in &self.rejects[key] {
                        mut_terms.push(format!("(= {} {})", env[field], val.to_smt()?));
                    }
                    mut_terms.push(crate::json::s1("not", &pred));
                    jobs.push((
                        format!("reject_static {key}"),
                        spec.vars.clone(),
                        mut_terms,
                        "sat",
                    ));
                }
            }
        }

        // 3. Monotonicity against parent (`extends`) and optional `--against` baseline
        let mut targets: Vec<(String, &Contract)> = Vec::new();
        if let Some(p) = &self.parent {
            targets.push((format!("extends:{}", p.name), p.as_ref()));
        }
        if let Some(b) = baseline {
            targets.push((format!("against:{}", b.name), b));
        }

        for (tag, prev) in targets {
            for (skey, pglobs) in &prev.sources {
                let cglobs = self
                    .sources
                    .get(skey)
                    .ok_or_else(|| format!("{tag}: dropped sources {skey:?}"))?;
                if !is_subset(pglobs, cglobs) {
                    return Err(format!(
                        "{tag}: narrowed sources {skey:?} (dropped {:?})",
                        missing_items(pglobs, cglobs)
                    ));
                }
            }
            for (fkey, pforb) in &prev.forbids {
                let cforb = self
                    .forbids
                    .get(fkey)
                    .ok_or_else(|| format!("{tag}: dropped forbid {fkey:?}"))?;
                if cforb.mode != pforb.mode || cforb.target != pforb.target {
                    return Err(format!("{tag}: changed mode/target of forbid {fkey:?}"));
                }
                if !is_subset(&pforb.patterns, &cforb.patterns) {
                    return Err(format!("{tag}: weakened forbid {fkey:?}"));
                }
                obligations.push(format!("preserve_forbid {fkey} ({tag})"));
            }
            for (ukey, pu) in &prev.universes {
                let cu = self
                    .universes
                    .get(ukey)
                    .ok_or_else(|| format!("{tag}: dropped universe {ukey:?}"))?;
                if cu.kind != pu.kind {
                    return Err(format!(
                        "{tag}: changed extractor kind of universe {ukey:?} ({} -> {})",
                        pu.kind.as_str(),
                        cu.kind.as_str()
                    ));
                }
                if cu.pattern != pu.pattern {
                    return Err(format!(
                        "{tag}: changed matching pattern of universe {ukey:?} ({:?} -> {:?})",
                        pu.pattern, cu.pattern
                    ));
                }
                if !is_subset(&pu.sources, &cu.sources) {
                    return Err(format!(
                        "{tag}: narrowed universe {ukey:?} (dropped {:?})",
                        missing_items(&pu.sources, &cu.sources)
                    ));
                }
                obligations.push(format!("preserve_universe {ukey} ({tag})"));
            }
            for (ckey, pc) in &prev.completes {
                let cc = self
                    .completes
                    .get(ckey)
                    .ok_or_else(|| format!("{tag}: dropped complete {ckey:?}"))?;
                complete::check_complete_monotonicity(ckey, pc, cc, &tag)?;
                obligations.push(format!("monotonic_complete {ckey} ({tag})"));
            }
            for (rkey, pr) in &prev.races {
                let cr = self
                    .races
                    .get(rkey)
                    .ok_or_else(|| format!("{tag}: dropped race {rkey:?}"))?;
                races::check_race_monotonicity(rkey, pr, cr, &tag)?;
                obligations.push(format!("monotonic_race {rkey} ({tag})"));
            }
            for (skey, ps) in &prev.singularities {
                let cs = self
                    .singularities
                    .get(skey)
                    .ok_or_else(|| format!("{tag}: dropped singularity {skey:?}"))?;
                singularity::check_singularity_monotonicity(skey, ps, cs, &tag)?;
                obligations.push(format!("monotonic_singularity {skey} ({tag})"));
            }
            for (tkey, pt) in &prev.traces {
                let ct = self
                    .traces
                    .get(tkey)
                    .ok_or_else(|| format!("{tag}: dropped trace {tkey:?}"))?;
                trace::check_trace_monotonicity(tkey, pt, ct, &tag)?;
                obligations.push(format!("monotonic_trace {tkey} ({tag})"));
            }
            for (akey, pspec) in &prev.jsons {
                let cspec = self
                    .jsons
                    .get(akey)
                    .ok_or_else(|| format!("{tag}: dropped json {akey:?}"))?;
                if !is_subset(&pspec.fresh_after, &cspec.fresh_after) {
                    return Err(format!("{tag}: dropped fresh_after on json {akey:?}"));
                }
                for binding in &pspec.digest_of {
                    if !cspec.digest_of.contains(binding) {
                        return Err(format!(
                            "{tag}: dropped digest_of {} (at {:?}) on json {akey:?}",
                            binding.0, binding.1
                        ));
                    }
                }
            }
            for (akey, pspec) in &prev.files {
                let cspec = self
                    .files
                    .get(akey)
                    .ok_or_else(|| format!("{tag}: dropped files {akey:?}"))?;
                if !is_subset(&pspec.fresh_after, &cspec.fresh_after) {
                    return Err(format!("{tag}: dropped fresh_after on files {akey:?}"));
                }
            }
            for (akey, pspec) in &prev.images {
                let cspec = self
                    .images
                    .get(akey)
                    .ok_or_else(|| format!("{tag}: dropped image {akey:?}"))?;
                if !is_subset(&pspec.fresh_after, &cspec.fresh_after) {
                    return Err(format!("{tag}: dropped fresh_after on image {akey:?}"));
                }
            }
            for (akey, pspec) in &prev.oracles {
                let cspec = self
                    .oracles
                    .get(akey)
                    .ok_or_else(|| format!("{tag}: dropped oracle {akey:?}"))?;
                if !is_subset(&pspec.fresh_after, &cspec.fresh_after) {
                    return Err(format!("{tag}: dropped fresh_after on oracle {akey:?}"));
                }
                if cspec.min_families < pspec.min_families {
                    return Err(format!("{tag}: lowered min_families on oracle {akey:?}"));
                }
                if let Some(pmax) = pspec.max_spotted {
                    match cspec.max_spotted {
                        Some(cmax) if cmax <= pmax => {}
                        _ => return Err(format!("{tag}: weakened max_spotted on oracle {akey:?}")),
                    }
                }
            }
            for (ckey, pchk) in &prev.checks {
                let cchk = self
                    .checks
                    .get(ckey)
                    .ok_or_else(|| format!("{tag}: dropped check {ckey:?}"))?;
                let mut merged = pchk.vars.clone();
                for (v, k) in &cchk.vars {
                    if let Some(pk) = merged.get(v) {
                        if pk != k {
                            return Err(format!("{tag}: type mismatch on {v} in {ckey}"));
                        }
                    }
                    merged.insert(v.clone(), *k);
                }
                let env = make_env(&merged);
                match fast_smt::check_monotonic(&cchk.expr, &pchk.expr, &merged, &env) {
                    fast_smt::MonotonicCheck::Proved => {
                        obligations.push(format!("monotonic {ckey} ({tag})"));
                    }
                    fast_smt::MonotonicCheck::Counterexample(detail) => {
                        return Err(format!(
                            "monotonic {ckey} ({tag}): expected unsat, got {detail}"
                        ));
                    }
                    fast_smt::MonotonicCheck::Unknown => {
                        let p_smt = expr::to_smt(&pchk.expr, &env)?;
                        let c_smt = expr::to_smt(&cchk.expr, &env)?;
                        jobs.push((
                            format!("monotonic {ckey} ({tag})"),
                            merged,
                            vec![c_smt, crate::json::s1("not", &p_smt)],
                            "unsat",
                        ));
                    }
                }
            }
        }

        // Only invoke Z3 when at least one complex/multi-variable/failing obligation requires it
        let solver_ver = if jobs.is_empty() {
            "law-exact-rational-v1".to_string()
        } else {
            let mut batch = String::from("(set-option :timeout 3000)\n(get-info :version)\n");
            for (_, vars, terms, _) in &jobs {
                let env = make_env(vars);
                batch.push_str("(push)\n");
                for (v, k) in vars {
                    batch.push_str(&format!("(declare-const {} {})\n", env[v], k.smt_sort()));
                }
                for t in terms {
                    batch.push_str(&format!("(assert {t})\n"));
                }
                batch.push_str("(check-sat)\n(pop)\n");
            }
            let all_lines = run_z3(&batch)?;
            let raw_ver = all_lines
                .first()
                .ok_or_else(|| "missing z3 version line".to_string())?;
            let ver = parse_z3_info_version(raw_ver);
            let answers = &all_lines[1..];
            if answers.len() != jobs.len() {
                return Err(format!(
                    "incomplete solver response ({} != {})",
                    answers.len(),
                    jobs.len()
                ));
            }
            for ((label, vars, terms, expected), raw_status) in jobs.into_iter().zip(answers.iter())
            {
                let status = raw_status.trim();
                if status != expected {
                    let mut detail = status.to_string();
                    if status == "sat" && !vars.is_empty() {
                        let env = make_env(&vars);
                        let mut w = String::from("(set-option :timeout 3000)\n");
                        for (v, k) in &vars {
                            w.push_str(&format!("(declare-const {} {})\n", env[v], k.smt_sort()));
                        }
                        for t in &terms {
                            w.push_str(&format!("(assert {t})\n"));
                        }
                        let vals: Vec<&str> = env.values().map(String::as_str).collect();
                        w.push_str(&format!("(check-sat)\n(get-value ({}))\n", vals.join(" ")));
                        if let Ok(lines) = run_z3(&w) {
                            detail = lines.join(" ");
                        }
                    }
                    return Err(format!("{label}: expected {expected}, got {detail}"));
                }
                obligations.push(label);
            }
            ver
        };

        Ok((obligations, solver_ver))
    }

    pub fn evaluate_workspace(
        &self,
        root: &Path,
        artifacts: Option<&Path>,
    ) -> Result<LiveReport, String> {
        self.evaluate_workspace_detailed(root, artifacts, None, None, false)
            .map_err(|e| e.message)
    }

    pub fn evaluate_workspace_with_baseline(
        &self,
        root: &Path,
        artifacts: Option<&Path>,
        baseline_contract: Option<&Contract>,
    ) -> Result<LiveReport, String> {
        self.evaluate_workspace_detailed(root, artifacts, baseline_contract, None, false)
            .map_err(|e| e.message)
    }

    pub fn evaluate_workspace_detailed(
        &self,
        root: &Path,
        artifacts: Option<&Path>,
        baseline_contract: Option<&Contract>,
        trace_path: Option<&Path>,
        strict_trace: bool,
    ) -> Result<LiveReport, VerifyError> {
        let canon_root = fs::canonicalize(root)
            .map_err(|e| format!("cannot resolve --root {}: {e}", root.display()))?;
        let mut obligations = Vec::new();
        let mut source_files: BTreeMap<String, Vec<PathBuf>> = BTreeMap::new();
        let mut source_bytes: BTreeMap<PathBuf, Vec<u8>> = BTreeMap::new();
        let mut file_sets: BTreeMap<String, Vec<PathBuf>> = BTreeMap::new();
        let mut json_paths: BTreeMap<String, PathBuf> = BTreeMap::new();
        let mut json_docs: BTreeMap<String, Json> = BTreeMap::new();
        let mut image_paths: BTreeMap<String, PathBuf> = BTreeMap::new();
        let mut loaded_images: BTreeMap<String, RgbImage> = BTreeMap::new();
        let mut oracle_paths: BTreeMap<String, PathBuf> = BTreeMap::new();
        let mut oracle_docs: BTreeMap<String, Json> = BTreeMap::new();
        let mut artifact_digests: BTreeMap<String, Json> = BTreeMap::new();

        for (name, globs) in &self.sources {
            let mut matched = BTreeSet::new();
            for g in globs {
                for p in expand_glob(g, root, artifacts)? {
                    matched.insert(p);
                }
            }
            if matched.is_empty() {
                return Err(format!("sources {name}: matched 0 files ({globs:?})").into());
            }
            let list: Vec<PathBuf> = matched.into_iter().collect();
            let digest = digest_file_set_cached(&list, &mut source_bytes)?;
            let mut entry = BTreeMap::new();
            entry.insert("count".into(), Json::Num(list.len() as f64));
            entry.insert("sha256".into(), Json::Str(digest));
            artifact_digests.insert(format!("sources:{name}"), Json::Obj(entry));
            source_files.insert(name.clone(), list);
        }

        for (name, spec) in &self.files {
            let list = expand_glob(&spec.path, root, artifacts)?;
            if list.is_empty() {
                return Err(format!("files {name}: matched 0 files ({})", spec.path).into());
            }
            let digest = digest_file_set(&list)?;
            let mut entry = BTreeMap::new();
            entry.insert("count".into(), Json::Num(list.len() as f64));
            entry.insert("sha256".into(), Json::Str(digest));
            artifact_digests.insert(format!("files:{name}"), Json::Obj(entry));
            file_sets.insert(name.clone(), list);
        }

        for (name, spec) in &self.jsons {
            let p = resolve_single_file(&spec.path, root, artifacts)?;
            let bytes = fs::read(&p).map_err(|e| format!("cannot read {}: {e}", p.display()))?;
            let text = std::str::from_utf8(&bytes)
                .map_err(|_| format!("invalid UTF-8 in {}", p.display()))?;
            let doc = json::parse_strict(text)?;
            let mut entry = BTreeMap::new();
            entry.insert("path".into(), Json::Str(p.display().to_string()));
            entry.insert("sha256".into(), Json::Str(sha256_hex(&bytes)));
            artifact_digests.insert(format!("json:{name}"), Json::Obj(entry));
            json_paths.insert(name.clone(), p);
            json_docs.insert(name.clone(), doc);
        }

        for (name, spec) in &self.images {
            let p = resolve_single_file(&spec.path, root, artifacts)?;
            let bytes = fs::read(&p).map_err(|e| format!("cannot read {}: {e}", p.display()))?;
            let img = RgbImage::load_png(&p)?;
            let mut entry = BTreeMap::new();
            entry.insert("path".into(), Json::Str(p.display().to_string()));
            entry.insert("sha256".into(), Json::Str(sha256_hex(&bytes)));
            entry.insert("width".into(), Json::Num(img.width as f64));
            entry.insert("height".into(), Json::Num(img.height as f64));
            artifact_digests.insert(format!("image:{name}"), Json::Obj(entry));
            image_paths.insert(name.clone(), p);
            loaded_images.insert(name.clone(), img);
        }

        for (name, spec) in &self.oracles {
            let p = resolve_single_file(&spec.path, root, artifacts)?;
            let bytes = fs::read(&p).map_err(|e| format!("cannot read {}: {e}", p.display()))?;
            let text = std::str::from_utf8(&bytes)
                .map_err(|_| format!("invalid UTF-8 in {}", p.display()))?;
            let doc = json::parse_strict(text)?;
            let mut entry = BTreeMap::new();
            entry.insert("path".into(), Json::Str(p.display().to_string()));
            entry.insert("sha256".into(), Json::Str(sha256_hex(&bytes)));
            artifact_digests.insert(format!("oracle:{name}"), Json::Obj(entry));
            oracle_paths.insert(name.clone(), p);
            oracle_docs.insert(name.clone(), doc);
        }

        let mtimes_of = |artifact_name: &str| -> Result<Vec<(PathBuf, SystemTime)>, String> {
            let paths: Vec<PathBuf> = if let Some(v) = source_files.get(artifact_name) {
                v.clone()
            } else if let Some(v) = file_sets.get(artifact_name) {
                v.clone()
            } else if let Some(p) = json_paths.get(artifact_name) {
                vec![p.clone()]
            } else if let Some(p) = image_paths.get(artifact_name) {
                vec![p.clone()]
            } else if let Some(p) = oracle_paths.get(artifact_name) {
                vec![p.clone()]
            } else {
                return Err(format!("unknown artifact {artifact_name:?}"));
            };
            let mut out = Vec::with_capacity(paths.len());
            for p in paths {
                let m = fs::metadata(&p)
                    .and_then(|md| md.modified())
                    .map_err(|e| format!("cannot stat {}: {e}", p.display()))?;
                out.push((p, m));
            }
            Ok(out)
        };

        // 2. Enforce freshness lineage
        let mut fresh_pairs: Vec<(&str, &[String])> = Vec::new();
        for (k, v) in &self.jsons {
            fresh_pairs.push((k, &v.fresh_after));
        }
        for (k, v) in &self.files {
            fresh_pairs.push((k, &v.fresh_after));
        }
        for (k, v) in &self.images {
            fresh_pairs.push((k, &v.fresh_after));
        }
        for (k, v) in &self.oracles {
            fresh_pairs.push((k, &v.fresh_after));
        }
        for (name, deps) in fresh_pairs {
            if deps.is_empty() {
                continue;
            }
            let out_m = mtimes_of(name)?;
            let (oldest_p, oldest_t) = out_m
                .iter()
                .min_by_key(|(_, t)| *t)
                .ok_or_else(|| format!("no files for {name}"))?;
            for dep in deps {
                let dep_m = mtimes_of(dep)?;
                let (newest_p, newest_t) = dep_m
                    .iter()
                    .max_by_key(|(_, t)| *t)
                    .ok_or_else(|| format!("no files for {dep}"))?;
                if let Ok(delta) = newest_t.duration_since(*oldest_t) {
                    if delta > Duration::from_millis(1) {
                        return Err(format!(
                            "stale artifact {name}: {} is {:.2}s newer than {}",
                            newest_p.display(),
                            delta.as_secs_f64(),
                            oldest_p.display()
                        )
                        .into());
                    }
                }
                obligations.push(format!("fresh {name} after {dep}"));
            }
        }

        // 2b. Enforce cryptographic SHA-256 content-hash bindings (`digest_of`)
        let digest_of_target = |dep: &str| -> Result<String, String> {
            for prefix in ["sources", "files", "json", "image", "oracle"] {
                let key = format!("{prefix}:{dep}");
                if let Some(Json::Obj(m)) = artifact_digests.get(&key) {
                    if let Some(Json::Str(s)) = m.get("sha256") {
                        return Ok(s.clone());
                    }
                }
            }
            Err(format!("unknown digest_of target {dep:?}"))
        };
        for (name, spec) in &self.jsons {
            if spec.digest_of.is_empty() {
                continue;
            }
            let doc = &json_docs[name];
            for (dep, field) in &spec.digest_of {
                let expected = digest_of_target(dep)?;
                let segs: Vec<&str> = field.split('.').collect();
                let full_path = format!("{name}.{field}");
                let val = lookup_json_path(doc, &segs, &full_path)?;
                let got = match val {
                    Json::Str(s) => s.as_str(),
                    _ => {
                        return Err(format!(
                            "stale digest on {name}: {full_path} must be a hex sha256 string"
                        )
                        .into());
                    }
                };
                if !got.eq_ignore_ascii_case(&expected) {
                    return Err(format!(
                        "stale digest on {name}: {dep} sha256 mismatch at {full_path} (receipt={got}, actual={expected})"
                    )
                    .into());
                }
                obligations.push(format!("digest {name} matches {dep}"));
            }
        }

        // 3. Enforce structural anti-shortcut source bans (single 4-thread parallel pass, zero tok_cache map)
        let mut unique_paths: Vec<&Path> = Vec::new();
        let mut need_lex: Vec<bool> = Vec::new();
        for spec in self.forbids.values() {
            for src_path in &source_files[&spec.target] {
                let p = src_path.as_path();
                if let Some(pos) = unique_paths.iter().position(|&x| x == p) {
                    if spec.mode.is_lexed() {
                        need_lex[pos] = true;
                    }
                } else {
                    unique_paths.push(p);
                    need_lex.push(spec.mode.is_lexed());
                }
            }
        }
        let check_one_file = |src_path: &Path, do_lex: bool| -> Result<(), String> {
            let bytes = source_bytes
                .get(src_path)
                .ok_or_else(|| format!("missing cached source {}", src_path.display()))?;
            let text = std::str::from_utf8(bytes)
                .map_err(|e| format!("cannot read UTF-8 source {}: {e}", src_path.display()))?;
            let toks = if do_lex {
                Some(lexer::lex_source(text, LangStyle::from_path(src_path)))
            } else {
                None
            };
            for (key, spec) in &self.forbids {
                if !source_files[&spec.target]
                    .iter()
                    .any(|p| p.as_path() == src_path)
                {
                    continue;
                }
                if spec.mode.is_lexed() {
                    let t = toks.as_ref().unwrap();
                    for pat in &spec.patterns {
                        if let Some(lineno) = forbid_matches_tokens(spec.mode, pat, t) {
                            return Err(format!(
                                "forbid {key} violated in {}:{} (matched {} {pat:?})",
                                src_path.display(),
                                lineno,
                                spec.mode.as_str()
                            ));
                        }
                    }
                } else {
                    for pat in &spec.patterns {
                        if matches!(spec.mode, ForbidMode::Text | ForbidMode::Symbol)
                            && !text.contains(pat.as_str())
                        {
                            continue;
                        }
                        for (idx, line) in text.lines().enumerate() {
                            if forbid_matches_line(spec.mode, pat, line) {
                                return Err(format!(
                                    "forbid {key} violated in {}:{} (matched {} {pat:?})",
                                    src_path.display(),
                                    idx + 1,
                                    spec.mode.as_str()
                                ));
                            }
                        }
                    }
                }
            }
            Ok(())
        };
        if unique_paths.len() >= 4 {
            let items: Vec<(&Path, bool)> = unique_paths
                .iter()
                .copied()
                .zip(need_lex.iter().copied())
                .collect();
            let n_threads = items.len().min(6);
            let items_ref = &items;
            let errs: Vec<Result<(), String>> = std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(n_threads);
                for tid in 0..n_threads {
                    handles.push(s.spawn(move || -> Result<(), String> {
                        for idx in (tid..items_ref.len()).step_by(n_threads) {
                            let (p, do_lex) = items_ref[idx];
                            check_one_file(p, do_lex)?;
                        }
                        Ok(())
                    }));
                }
                handles
                    .into_iter()
                    .map(|h| h.join().expect("forbid worker"))
                    .collect()
            });
            for res in errs {
                res?;
            }
        } else {
            for (&p, &do_lex) in unique_paths.iter().zip(need_lex.iter()) {
                check_one_file(p, do_lex)?;
            }
        }
        for key in self.forbids.keys() {
            obligations.push(format!("forbid {key}"));
        }

        // 3b. Extract deterministic closed-world universes & evaluate `complete` rules (Law v2.1)
        let mut extracted_universes: BTreeMap<String, ExtractedUniverse> = BTreeMap::new();
        for (uname, uspec) in &self.universes {
            let mut merged_files = BTreeSet::new();
            for sn in &uspec.sources {
                if let Some(list) = source_files.get(sn) {
                    for p in list {
                        merged_files.insert(p.clone());
                    }
                }
            }
            let file_list: Vec<PathBuf> = merged_files.into_iter().collect();
            let compiled_pat = match &uspec.pattern {
                Some(p) => Some(Pattern::compile(p)?),
                None => None,
            };
            let allow_empty = self.universe_allows_empty(uname);
            let extracted = universe::extract_universe_with_options(
                uname,
                uspec.kind,
                compiled_pat.as_ref(),
                allow_empty,
                &file_list,
                &source_bytes,
                &canon_root,
            )?;
            let mut u_meta = BTreeMap::new();
            u_meta.insert("extractor".into(), Json::Str(uspec.kind.as_str().into()));
            if let Some(p) = &uspec.pattern {
                u_meta.insert("matching".into(), Json::Str(p.clone()));
            }
            u_meta.insert("count".into(), Json::Num(extracted.entities.len() as f64));
            u_meta.insert("sha256".into(), Json::Str(extracted.digest.clone()));
            artifact_digests.insert(format!("universe:{uname}"), Json::Obj(u_meta));
            extracted_universes.insert(uname.clone(), extracted);
        }

        // If `--against <base.law>` was supplied and has `complete` rules referencing different
        // registry/receipt artifacts, evaluate its entity tiers once for live per-entity no-downgrade
        let baseline_live_tiers: BTreeMap<String, BTreeMap<String, Tier>> =
            if let Some(bc) = baseline_contract {
                if !bc.completes.is_empty() {
                    if let Ok(b_live) = bc.evaluate_workspace_with_baseline(root, artifacts, None) {
                        let mut map = BTreeMap::new();
                        for (cname, cres) in &b_live.completeness_results {
                            let mut tmap = BTreeMap::new();
                            for (cid, tstr) in &cres.entity_tiers {
                                if let Some(t) = Tier::parse_any(tstr) {
                                    tmap.insert(cid.clone(), t);
                                }
                            }
                            map.insert(cname.clone(), tmap);
                        }
                        map
                    } else {
                        BTreeMap::new()
                    }
                } else {
                    BTreeMap::new()
                }
            } else {
                BTreeMap::new()
            };

        let mut spec_token_cache: BTreeMap<String, BTreeMap<String, SpecTokens>> = BTreeMap::new();
        let mut completeness_json: BTreeMap<String, Json> = BTreeMap::new();
        let mut completeness_results: BTreeMap<String, CompleteEvalResult> = BTreeMap::new();
        let mut universe_complete_results: BTreeMap<String, CompleteEvalResult> = BTreeMap::new();

        for (cname, cspec) in &self.completes {
            let uni = extracted_universes.get(&cspec.universe).ok_or_else(|| {
                format!("complete {cname}: missing universe {:?}", cspec.universe)
            })?;
            let reg_doc = json_docs
                .get(&cspec.registry)
                .ok_or_else(|| format!("complete {cname}: missing json {:?}", cspec.registry))?;
            let parsed_reg = complete::parse_registry(reg_doc, &canon_root, uni.kind)?;

            if let Some(sp_name) = &cspec.specs {
                if !spec_token_cache.contains_key(sp_name) {
                    let sp_files = &source_files[sp_name];
                    let idx =
                        complete::build_spec_token_index(sp_files, &source_bytes, &canon_root)?;
                    spec_token_cache.insert(sp_name.clone(), idx);
                }
            }
            let spec_tokens_ref = cspec.specs.as_ref().and_then(|sp| spec_token_cache.get(sp));

            let parsed_receipts = match &cspec.receipt {
                Some(rc_name) => {
                    let rc_doc = json_docs
                        .get(rc_name)
                        .ok_or_else(|| format!("complete {cname}: missing receipt {rc_name:?}"))?;
                    Some(complete::parse_solver_receipt(rc_doc, &canon_root)?)
                }
                None => None,
            };

            let mut merged_baseline: Option<BTreeMap<String, Tier>> = None;
            if let Some(bl_name) = &cspec.baseline {
                let bl_doc = json_docs
                    .get(bl_name)
                    .ok_or_else(|| format!("complete {cname}: missing baseline {bl_name:?}"))?;
                merged_baseline = Some(complete::parse_baseline_tiers(bl_doc, cname)?);
            }
            if let Some(against_tiers) = baseline_live_tiers.get(cname) {
                let entry = merged_baseline.get_or_insert_with(BTreeMap::new);
                for (cid, &t) in against_tiers {
                    entry
                        .entry(cid.clone())
                        .and_modify(|prev| {
                            if t > *prev {
                                *prev = t;
                            }
                        })
                        .or_insert(t);
                }
            }

            let eval_res = complete::evaluate_complete(
                cname,
                cspec,
                uni,
                &parsed_reg,
                spec_tokens_ref,
                parsed_receipts.as_ref(),
                merged_baseline.as_ref(),
            )?;
            obligations.push(format!("complete {cname}"));

            // Live-drop anti-vacuity falsification (Axiom A4)
            complete::run_live_drop_falsification(
                cname,
                cspec,
                uni,
                &parsed_reg,
                spec_tokens_ref,
                parsed_receipts.as_ref(),
                merged_baseline.as_ref(),
                &eval_res,
            )?;
            obligations.push(format!("complete_reject_live {cname}"));

            completeness_json.insert(cname.clone(), eval_res.to_json());
            universe_complete_results.insert(cspec.universe.clone(), eval_res.clone());
            completeness_results.insert(cname.clone(), eval_res);
        }

        // 3c. Evaluate `race` rules + live synthetic-injection anti-vacuity falsifications (Law v2.2)
        let mut races_json: BTreeMap<String, Json> = BTreeMap::new();
        let mut race_results: BTreeMap<String, RaceEvalResult> = BTreeMap::new();
        for (rname, rspec) in &self.races {
            let uni = extracted_universes
                .get(&rspec.universe)
                .ok_or_else(|| format!("race {rname}: missing universe {:?}", rspec.universe))?;
            let eval_res = races::evaluate_race_rule(rname, rspec, uni, &json_docs)?;
            obligations.push(format!("race {rname}"));

            races::run_live_injection_falsification(rname, rspec, uni, &json_docs)?;
            obligations.push(format!("race_reject_live {rname}"));

            races_json.insert(rname.clone(), eval_res.to_json());
            race_results.insert(rname.clone(), eval_res);
        }

        // 3d. Evaluate `singularity` ceiling & anti-stuffing rules + live injection falsification (Law v2.3)
        let mut fallback_file_metrics: Option<BTreeMap<String, EntityMetrics>> = None;
        let mut singularities_json: BTreeMap<String, Json> = BTreeMap::new();
        let mut singularity_results: BTreeMap<String, SingularityEvalResult> = BTreeMap::new();
        for (sname, sspec) in &self.singularities {
            let uni = extracted_universes.get(&sspec.universe).ok_or_else(|| {
                format!("singularity {sname}: missing universe {:?}", sspec.universe)
            })?;
            let needs_fallback = uni.entities.values().any(|sig| sig.metrics.is_none());
            if needs_fallback && fallback_file_metrics.is_none() {
                let mut fmetrics = BTreeMap::new();
                for (path, bytes) in &source_bytes {
                    if let Ok(text) = std::str::from_utf8(bytes) {
                        let rel = universe::normalize_rel_path(path, &canon_root);
                        fmetrics.insert(rel, universe::compute_file_metrics(path, text));
                    }
                }
                fallback_file_metrics = Some(fmetrics);
            }
            let eval_res = singularity::evaluate_singularity(
                sname,
                sspec,
                uni,
                fallback_file_metrics.as_ref(),
            )
            .map_err(|viol| VerifyError::with_diagnostics(viol.message, viol.result.to_json()))?;
            obligations.push(format!("singularity {sname}"));

            singularity::run_live_injection_falsification(
                sname,
                sspec,
                uni,
                fallback_file_metrics.as_ref(),
            )?;
            obligations.push(format!("singularity_reject_live {sname}"));

            singularities_json.insert(sname.clone(), eval_res.to_json());
            singularity_results.insert(sname.clone(), eval_res);
        }

        // 3e. Evaluate runtime `--trace <json>` invariant rules (Law v2.3)
        let (traces_json, trace_obs, trace_art) = self.evaluate_traces(trace_path, strict_trace)?;
        obligations.extend(trace_obs);
        if let Some((k, v)) = trace_art {
            artifact_digests.insert(k, v);
        }

        // 4. Evaluate measures & ratchets + live reject anti-vacuity mutations
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        for (k, v) in &source_files {
            counts.insert(k.clone(), v.len());
        }
        for (k, v) in &file_sets {
            counts.insert(k.clone(), v.len());
        }

        // Precompute image and completeness probe values referenced across checks
        let mut probe_vals: BTreeMap<String, f64> = BTreeMap::new();
        for spec in self.checks.values() {
            for var in spec.vars.keys() {
                if probe_vals.contains_key(var) {
                    continue;
                }
                if let Some(v) = compute_image_probe(var, &loaded_images)? {
                    probe_vals.insert(var.clone(), v);
                } else if let Some(v) = compute_completeness_probe(
                    var,
                    &extracted_universes,
                    &universe_complete_results,
                )? {
                    probe_vals.insert(var.clone(), v);
                } else if let Some(v) = races::compute_race_probe(var, &extracted_universes)? {
                    probe_vals.insert(var.clone(), v);
                }
            }
        }

        let mut measurements: BTreeMap<String, Json> = BTreeMap::new();
        for (key, spec) in &self.checks {
            let vals = extract_values(&spec.vars, &json_docs, &counts, &probe_vals)?;
            let ok = match expr::eval(&spec.expr, &vals)? {
                Val::Bool(b) => b,
                _ => return Err(format!("check {key} did not evaluate to bool").into()),
            };
            if !ok {
                return Err(format!(
                    "{} {key} failed: {} with {:?}",
                    spec.kind, spec.expr_src, vals
                )
                .into());
            }
            let mut m_obj = BTreeMap::new();
            for (vk, vv) in &vals {
                m_obj.insert(
                    vk.clone(),
                    match vv {
                        Val::Num(n) => Json::Num(*n),
                        Val::Bool(b) => Json::Bool(*b),
                        Val::Str(s) => Json::Str(s.clone()),
                    },
                );
            }
            measurements.insert(key.clone(), Json::Obj(m_obj));
            obligations.push(format!("{} {key}", spec.kind));

            // Live anti-vacuity: mutating the REAL observed JSON / probe must break this check
            let mut mut_docs = json_docs.clone();
            let mut mut_counts = counts.clone();
            let mut mut_probes = probe_vals.clone();
            for (field, bad_val) in &self.rejects[key] {
                if let Some(target) = field
                    .strip_prefix("count(")
                    .and_then(|s| s.strip_suffix(')'))
                {
                    if let Scalar::Num(n, _) = bad_val {
                        mut_counts.insert(target.to_string(), (*n).max(0.0) as usize);
                    }
                } else if mut_probes.contains_key(field) {
                    if let Scalar::Num(n, _) = bad_val {
                        mut_probes.insert(field.clone(), *n);
                    }
                } else {
                    let mut segs = field.split('.');
                    let root_name = segs.next().unwrap();
                    let rest: Vec<&str> = segs.collect();
                    let doc = mut_docs
                        .get_mut(root_name)
                        .ok_or_else(|| format!("missing json {root_name}"))?;
                    set_json_path(doc, &rest, scalar_to_json(bad_val), field)?;
                }
            }
            let mut_vals = extract_values(&spec.vars, &mut_docs, &mut_counts, &mut_probes)?;
            let mut_ok = match expr::eval(&spec.expr, &mut_vals)? {
                Val::Bool(b) => b,
                _ => return Err(format!("reject_live {key} did not evaluate to bool").into()),
            };
            if mut_ok {
                return Err(format!(
                    "reject_live {key} failed: mutated receipt {:?} still passed {}",
                    mut_vals, spec.expr_src
                )
                .into());
            }
            obligations.push(format!("reject_live {key}"));
        }

        // 5. Cross-family blind oracle checks
        let mut oracle_summary: BTreeMap<String, Json> = BTreeMap::new();
        for (key, spec) in &self.oracles {
            let doc = &oracle_docs[key];
            let obj = doc
                .as_obj()
                .ok_or_else(|| format!("oracle {key}: expected JSON object"))?;
            let votes = obj
                .get("votes")
                .and_then(Json::as_arr)
                .ok_or_else(|| format!("oracle {key}: missing votes list"))?;
            let mut ok_families = BTreeSet::new();
            let mut tells = Vec::new();
            for v in votes {
                if let Some(vo) = v.as_obj() {
                    if vo.get("status").and_then(Json::as_str) == Some("ok") {
                        if let Some(fam) = vo.get("family").and_then(Json::as_str) {
                            if !fam.is_empty() {
                                ok_families.insert(fam.to_string());
                            }
                        }
                    }
                    if let Some(tell) = vo
                        .get("verdict")
                        .and_then(Json::as_obj)
                        .and_then(|vd| vd.get("number_one_cg_tell"))
                        .and_then(Json::as_str)
                    {
                        if !tell.is_empty() {
                            tells.push(Json::Str(tell.to_string()));
                        }
                    }
                }
            }
            let fam_list: Vec<String> = ok_families.into_iter().collect();
            if fam_list.len() < spec.min_families {
                return Err(format!(
                    "oracle {key}: only {} distinct ok families ({:?}), need >= {}",
                    fam_list.len(),
                    fam_list,
                    spec.min_families
                )
                .into());
            }
            let spotted = match obj.get("spotted_count") {
                Some(Json::Int(i)) => Some(*i as i64),
                Some(Json::Num(n)) if n.fract() == 0.0 => Some(*n as i64),
                _ => None,
            };
            if let Some(max_s) = spec.max_spotted {
                let s_val = spotted
                    .ok_or_else(|| format!("oracle {key}: missing integer spotted_count"))?;
                if s_val > max_s {
                    return Err(format!(
                        "oracle {key}: spotted_count {s_val} exceeds max_spotted {max_s}"
                    )
                    .into());
                }
            }
            let mut o_map = BTreeMap::new();
            o_map.insert(
                "distinct_ok_families".into(),
                Json::Arr(fam_list.into_iter().map(Json::Str).collect()),
            );
            o_map.insert(
                "spotted_count".into(),
                match spotted {
                    Some(n) => Json::Num(n as f64),
                    None => Json::Null,
                },
            );
            o_map.insert(
                "max_spotted".into(),
                match spec.max_spotted {
                    Some(n) => Json::Num(n as f64),
                    None => Json::Null,
                },
            );
            o_map.insert("top_tells".into(), Json::Arr(tells));
            oracle_summary.insert(key.clone(), Json::Obj(o_map));
            obligations.push(format!("oracle {key}"));
        }

        Ok(LiveReport {
            obligations,
            artifacts: artifact_digests,
            measurements,
            oracles: oracle_summary,
            completeness: completeness_json,
            completeness_results,
            races: races_json,
            race_results,
            singularities: singularities_json,
            singularity_results,
            traces: traces_json,
        })
    }

    fn universe_allows_empty(&self, uname: &str) -> bool {
        if self.completes.values().any(|c| c.universe == uname) {
            return false;
        }
        if self.races.values().any(|r| r.universe == uname) {
            return false;
        }
        if self
            .universes
            .get(uname)
            .is_some_and(|u| u.kind.is_defect_extractor())
        {
            return true;
        }
        let mut has_zero_singularity = false;
        for sspec in self.singularities.values() {
            if sspec.universe == uname {
                if sspec.max_count == 0 {
                    has_zero_singularity = true;
                } else {
                    return false;
                }
            }
        }
        has_zero_singularity
    }

    fn evaluate_traces(
        &self,
        trace_path: Option<&Path>,
        strict_trace: bool,
    ) -> Result<TraceBatchOutput, VerifyError> {
        let mut traces_json = BTreeMap::new();
        let mut obligations = Vec::new();
        if self.traces.is_empty() {
            return Ok((traces_json, obligations, None));
        }

        let Some(tp) = trace_path else {
            if strict_trace {
                let names: Vec<&str> = self.traces.keys().map(String::as_str).collect();
                return Err(VerifyError::plain(format!(
                    "trace rule(s) {:?} require --trace <json> (--strict-trace)",
                    names
                )));
            }
            for tname in self.traces.keys() {
                let skipped = TraceEvalResult::skipped(tname);
                traces_json.insert(tname.clone(), skipped.to_json());
            }
            return Ok((traces_json, obligations, None));
        };

        let bytes =
            fs::read(tp).map_err(|e| format!("cannot read --trace {}: {e}", tp.display()))?;
        let text = std::str::from_utf8(&bytes)
            .map_err(|_| format!("invalid UTF-8 in --trace {}", tp.display()))?;
        let doc = json::parse_strict(text)
            .map_err(|e| format!("invalid JSON in --trace {}: {e}", tp.display()))?;

        let mut art = BTreeMap::new();
        art.insert("path".into(), Json::Str(tp.display().to_string()));
        art.insert("sha256".into(), Json::Str(sha256_hex(&bytes)));

        for (tname, tspec) in &self.traces {
            let eval_res = trace::evaluate_trace_rule(tname, tspec, &doc)?;
            obligations.push(format!("trace {tname}"));
            traces_json.insert(tname.clone(), eval_res.to_json());
        }

        Ok((
            traces_json,
            obligations,
            Some(("trace:input".into(), Json::Obj(art))),
        ))
    }

    fn inspect_live_singularities(
        &self,
        root: &Path,
        artifacts: Option<&Path>,
    ) -> BTreeMap<String, SingularityEvalResult> {
        let mut out = BTreeMap::new();
        if self.singularities.is_empty() {
            return out;
        }
        let Ok(canon_root) = fs::canonicalize(root) else {
            return out;
        };
        let mut source_files: BTreeMap<String, Vec<PathBuf>> = BTreeMap::new();
        let mut source_bytes: BTreeMap<PathBuf, Vec<u8>> = BTreeMap::new();
        for (name, globs) in &self.sources {
            let mut matched = BTreeSet::new();
            for g in globs {
                if let Ok(paths) = expand_glob(g, root, artifacts) {
                    for p in paths {
                        matched.insert(p);
                    }
                }
            }
            let list: Vec<PathBuf> = matched.into_iter().collect();
            let _ = digest_file_set_cached(&list, &mut source_bytes);
            source_files.insert(name.clone(), list);
        }
        let mut extracted_universes: BTreeMap<String, ExtractedUniverse> = BTreeMap::new();
        for (uname, uspec) in &self.universes {
            let mut merged = BTreeSet::new();
            for sn in &uspec.sources {
                if let Some(list) = source_files.get(sn) {
                    for p in list {
                        merged.insert(p.clone());
                    }
                }
            }
            let file_list: Vec<PathBuf> = merged.into_iter().collect();
            let pat = uspec
                .pattern
                .as_deref()
                .and_then(|p| Pattern::compile(p).ok());
            if let Ok(uni) = universe::extract_universe_with_options(
                uname,
                uspec.kind,
                pat.as_ref(),
                true,
                &file_list,
                &source_bytes,
                &canon_root,
            ) {
                extracted_universes.insert(uname.clone(), uni);
            }
        }
        let mut fallback: Option<BTreeMap<String, EntityMetrics>> = None;
        for (sname, sspec) in &self.singularities {
            if let Some(uni) = extracted_universes.get(&sspec.universe) {
                if uni.entities.values().any(|s| s.metrics.is_none()) && fallback.is_none() {
                    let mut fm = BTreeMap::new();
                    for (path, bytes) in &source_bytes {
                        if let Ok(text) = std::str::from_utf8(bytes) {
                            let rel = universe::normalize_rel_path(path, &canon_root);
                            fm.insert(rel, universe::compute_file_metrics(path, text));
                        }
                    }
                    fallback = Some(fm);
                }
                let res = singularity::inspect_singularity(sname, sspec, uni, fallback.as_ref());
                out.insert(sname.clone(), res);
            }
        }
        out
    }
}

type TraceBatchOutput = (BTreeMap<String, Json>, Vec<String>, Option<(String, Json)>);

pub struct LiveReport {
    pub obligations: Vec<String>,
    pub artifacts: BTreeMap<String, Json>,
    pub measurements: BTreeMap<String, Json>,
    pub oracles: BTreeMap<String, Json>,
    pub completeness: BTreeMap<String, Json>,
    pub completeness_results: BTreeMap<String, CompleteEvalResult>,
    pub races: BTreeMap<String, Json>,
    pub race_results: BTreeMap<String, RaceEvalResult>,
    pub singularities: BTreeMap<String, Json>,
    pub singularity_results: BTreeMap<String, SingularityEvalResult>,
    pub traces: BTreeMap<String, Json>,
}

struct PendingComplete {
    lineno: usize,
    name: String,
    universe: String,
    registry: Option<String>,
    specs: Option<String>,
    receipt: Option<String>,
    baseline: Option<String>,
    min_tier: Option<Tier>,
    min_variant_coverage: Option<(f64, String)>,
    max_fan_in: Option<usize>,
    max_waivers: Option<usize>,
    max_gaps: Option<usize>,
    min_trace_rows: Option<usize>,
}

impl PendingComplete {
    fn new(
        lineno: usize,
        name: String,
        universe: String,
        inherited: Option<CompleteSpec>,
    ) -> Result<Self, String> {
        if let Some(prev) = inherited {
            if prev.universe != universe {
                return Err(format!(
                    "child cannot change universe of inherited complete {name} ({:?} -> {:?})",
                    prev.universe, universe
                ));
            }
            Ok(Self {
                lineno,
                name,
                universe,
                registry: Some(prev.registry),
                specs: prev.specs,
                receipt: prev.receipt,
                baseline: prev.baseline,
                min_tier: Some(prev.min_tier),
                min_variant_coverage: prev.min_variant_coverage,
                max_fan_in: prev.max_fan_in,
                max_waivers: Some(prev.max_waivers),
                max_gaps: Some(prev.max_gaps),
                min_trace_rows: Some(prev.min_trace_rows),
            })
        } else {
            Ok(Self {
                lineno,
                name,
                universe,
                registry: None,
                specs: None,
                receipt: None,
                baseline: None,
                min_tier: None,
                min_variant_coverage: None,
                max_fan_in: None,
                max_waivers: None,
                max_gaps: None,
                min_trace_rows: None,
            })
        }
    }
}

fn split_complete_header(rest: &str) -> Result<((String, String), &str), String> {
    let trimmed = rest.trim();
    let (key, after_key) = trimmed
        .split_once(char::is_whitespace)
        .ok_or_else(|| "expected `complete <name> on <universe>`".to_string())?;
    let key = key.trim();
    if !is_valid_name(key) {
        return Err(format!("invalid complete name {key:?}"));
    }
    let after_on = after_key
        .trim_start()
        .strip_prefix("on ")
        .ok_or_else(|| "expected `complete <name> on <universe>`".to_string())?
        .trim_start();
    let (uni, tail) = match after_on.split_once(char::is_whitespace) {
        Some((u, t)) => (u.trim(), t.trim()),
        None => (after_on.trim(), ""),
    };
    if !is_valid_name(uni) {
        return Err(format!("invalid universe name {uni:?} in complete {key}"));
    }
    Ok(((key.to_string(), uni.to_string()), tail))
}

fn is_complete_clause_line(s: &str) -> bool {
    s.starts_with("using ")
        || s.starts_with("specs ")
        || s.starts_with("receipt ")
        || s.starts_with("baseline ")
        || s.starts_with("min_tier ")
        || s.starts_with("require_variant_coverage")
        || s.starts_with("max_fan_in ")
        || s.starts_with("max_waivers ")
        || s.starts_with("max_gaps ")
        || s.starts_with("min_trace_rows ")
}

fn apply_complete_clause(p: &mut PendingComplete, raw: &str) -> Result<(), String> {
    let toks: Vec<&str> = raw.split_whitespace().collect();
    let mut i = 0usize;
    while i < toks.len() {
        match toks[i] {
            "using" => {
                let v = toks
                    .get(i + 1)
                    .ok_or_else(|| "expected json name after `using`".to_string())?;
                if !is_valid_name(v) {
                    return Err(format!("invalid registry name {v:?}"));
                }
                p.registry = Some((*v).to_string());
                i += 2;
            }
            "specs" => {
                let v = toks
                    .get(i + 1)
                    .ok_or_else(|| "expected sources name after `specs`".to_string())?;
                if !is_valid_name(v) {
                    return Err(format!("invalid specs source name {v:?}"));
                }
                p.specs = Some((*v).to_string());
                i += 2;
            }
            "receipt" => {
                let v = toks
                    .get(i + 1)
                    .ok_or_else(|| "expected json name after `receipt`".to_string())?;
                if !is_valid_name(v) {
                    return Err(format!("invalid receipt name {v:?}"));
                }
                p.receipt = Some((*v).to_string());
                i += 2;
            }
            "baseline" => {
                let v = toks
                    .get(i + 1)
                    .ok_or_else(|| "expected json name after `baseline`".to_string())?;
                if !is_valid_name(v) {
                    return Err(format!("invalid baseline name {v:?}"));
                }
                p.baseline = Some((*v).to_string());
                i += 2;
            }
            "min_tier" => {
                let v = toks
                    .get(i + 1)
                    .ok_or_else(|| "expected tier name after `min_tier`".to_string())?;
                let tier = Tier::parse_required(v).ok_or_else(|| {
                    format!(
                        "unknown min_tier {v:?} (expected empirical, spec_code_bound, inductive_proved, trace_refined, or machine_proved)"
                    )
                })?;
                p.min_tier = Some(tier);
                i += 2;
            }
            "require_variant_coverage" => {
                let op = toks.get(i + 1).ok_or_else(|| {
                    "expected `>= <ratio>` after `require_variant_coverage`".to_string()
                })?;
                let (val_raw, step) = if *op == ">=" {
                    let v = toks.get(i + 2).ok_or_else(|| {
                        "expected number after `require_variant_coverage >=`".to_string()
                    })?;
                    (*v, 3)
                } else if let Some(rest) = op.strip_prefix(">=") {
                    if rest.is_empty() {
                        return Err("expected number after `require_variant_coverage >=`".into());
                    }
                    (rest, 2)
                } else {
                    return Err(format!(
                        "require_variant_coverage expects `>= <ratio>`, got {op:?}"
                    ));
                };
                let scalar = expr::parse_scalar_literal(val_raw)?;
                match scalar {
                    Scalar::Num(v, raw_num) if (0.0..=1.0).contains(&v) => {
                        p.min_variant_coverage = Some((v, raw_num));
                    }
                    _ => {
                        return Err(format!(
                            "require_variant_coverage must be a number in [0.0, 1.0], got {val_raw:?}"
                        ));
                    }
                }
                i += step;
            }
            "max_fan_in" => {
                let v = toks
                    .get(i + 1)
                    .ok_or_else(|| "expected positive integer after `max_fan_in`".to_string())?;
                let n = v
                    .parse::<usize>()
                    .map_err(|_| format!("max_fan_in expects positive integer, got {v:?}"))?;
                if n == 0 {
                    return Err("max_fan_in must be >= 1".into());
                }
                p.max_fan_in = Some(n);
                i += 2;
            }
            "max_waivers" => {
                let v = toks
                    .get(i + 1)
                    .ok_or_else(|| "expected integer after `max_waivers`".to_string())?;
                let n = v
                    .parse::<usize>()
                    .map_err(|_| format!("max_waivers expects non-negative integer, got {v:?}"))?;
                p.max_waivers = Some(n);
                i += 2;
            }
            "max_gaps" => {
                let v = toks
                    .get(i + 1)
                    .ok_or_else(|| "expected integer after `max_gaps`".to_string())?;
                let n = v
                    .parse::<usize>()
                    .map_err(|_| format!("max_gaps expects non-negative integer, got {v:?}"))?;
                p.max_gaps = Some(n);
                i += 2;
            }
            "min_trace_rows" => {
                let v = toks.get(i + 1).ok_or_else(|| {
                    "expected positive integer after `min_trace_rows`".to_string()
                })?;
                let n = v
                    .parse::<usize>()
                    .map_err(|_| format!("min_trace_rows expects positive integer, got {v:?}"))?;
                if n == 0 {
                    return Err("min_trace_rows must be >= 1".into());
                }
                p.min_trace_rows = Some(n);
                i += 2;
            }
            other => {
                return Err(format!("unexpected complete clause {other:?}"));
            }
        }
    }
    Ok(())
}

fn finalize_complete(
    p: PendingComplete,
    parent: &Option<Box<Contract>>,
    completes: &mut crate::json::SmallMap<String, CompleteSpec>,
) -> Result<(), String> {
    let registry = p
        .registry
        .ok_or_else(|| format!("complete {} requires `using <registry_json>`", p.name))?;
    let default_tier = if p.receipt.is_some() {
        Tier::InductiveProved
    } else if p.specs.is_some() {
        Tier::SpecCodeBound
    } else {
        Tier::Empirical
    };
    let spec = CompleteSpec {
        universe: p.universe,
        registry,
        specs: p.specs,
        receipt: p.receipt,
        baseline: p.baseline,
        min_tier: p.min_tier.unwrap_or(default_tier),
        min_variant_coverage: p.min_variant_coverage,
        max_fan_in: p.max_fan_in,
        max_waivers: p.max_waivers.unwrap_or(0),
        max_gaps: p.max_gaps.unwrap_or(0),
        min_trace_rows: p.min_trace_rows.unwrap_or(1),
    };
    if let Some(par) = parent {
        if let Some(prev) = par.completes.get(&p.name) {
            complete::check_complete_monotonicity(
                &p.name,
                prev,
                &spec,
                &format!("extends:{}", par.name),
            )?;
        }
    }
    completes.insert(p.name, spec);
    Ok(())
}

struct PendingRace {
    lineno: usize,
    name: String,
    universe: String,
    min_fallback_ms: Option<(CmpOp, f64, String)>,
    js_fallback_ms: Option<TimingBound>,
    require_cancel_on: Vec<String>,
    require_monotonic_fence: bool,
    max_unfenced: Option<usize>,
    max_unpaired: Option<usize>,
    allows: Vec<RaceAllowEntry>,
}

impl PendingRace {
    fn new(
        lineno: usize,
        name: String,
        universe: String,
        inherited: Option<RaceSpec>,
    ) -> Result<Self, String> {
        if let Some(prev) = inherited {
            if prev.universe != universe {
                return Err(format!(
                    "child cannot change universe of inherited race {name} ({:?} -> {:?})",
                    prev.universe, universe
                ));
            }
            Ok(Self {
                lineno,
                name,
                universe,
                min_fallback_ms: prev.min_fallback_ms,
                js_fallback_ms: prev.js_fallback_ms,
                require_cancel_on: prev.require_cancel_on,
                require_monotonic_fence: prev.require_monotonic_fence,
                max_unfenced: prev.max_unfenced,
                max_unpaired: prev.max_unpaired,
                allows: prev.allows,
            })
        } else {
            Ok(Self {
                lineno,
                name,
                universe,
                min_fallback_ms: None,
                js_fallback_ms: None,
                require_cancel_on: Vec::new(),
                require_monotonic_fence: false,
                max_unfenced: None,
                max_unpaired: None,
                allows: Vec::new(),
            })
        }
    }
}

fn split_race_header(rest: &str) -> Result<((String, String), String, bool), String> {
    let trimmed = rest.trim();
    let (key, after_key) = trimmed
        .split_once(char::is_whitespace)
        .ok_or_else(|| "expected `race <rule_id> on <universe> {`".to_string())?;
    let key = key.trim();
    if !is_valid_name(key) {
        return Err(format!("invalid race rule name {key:?}"));
    }
    let after_on = after_key
        .trim_start()
        .strip_prefix("on ")
        .ok_or_else(|| "expected `race <rule_id> on <universe> {`".to_string())?
        .trim_start();
    let (uni_raw, brace_tail) = after_on
        .split_once('{')
        .ok_or_else(|| "expected `{` after `race <rule_id> on <universe>`".to_string())?;
    let uni = uni_raw.trim();
    if !is_valid_name(uni) {
        return Err(format!("invalid universe name {uni:?} in race {key}"));
    }
    let tail = brace_tail.trim();
    if let Some(before_close) = tail.strip_suffix('}') {
        Ok((
            (key.to_string(), uni.to_string()),
            before_close.trim().to_string(),
            true,
        ))
    } else {
        Ok(((key.to_string(), uni.to_string()), tail.to_string(), false))
    }
}

fn parse_string_list_brackets(raw: &str) -> Result<Vec<String>, String> {
    let inner = raw
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("expected bracketed string list [...], got {raw:?}"))?
        .trim();
    if inner.is_empty() {
        return Err("empty list [] is not allowed".into());
    }
    let mut out = Vec::new();
    let mut rest = inner;
    while !rest.is_empty() {
        let (item, after) = parse_single_quoted_prefix(rest)?;
        out.push(item);
        let after = after.trim_start();
        if after.is_empty() {
            break;
        }
        rest = after
            .strip_prefix(',')
            .ok_or_else(|| format!("expected ',' in string list near {after:?}"))?
            .trim_start();
    }
    Ok(out)
}

fn parse_cmp_num_clause(raw: &str, field: &str) -> Result<(CmpOp, f64, String), String> {
    let s = raw.trim();
    let (op, val_raw) = if let Some(r) = s.strip_prefix(">=") {
        (CmpOp::Ge, r.trim())
    } else if let Some(r) = s.strip_prefix('>') {
        (CmpOp::Gt, r.trim())
    } else {
        return Err(format!("{field} expects `>= <ms>` or `> <ms>`, got {s:?}"));
    };
    let scalar = expr::parse_scalar_literal(val_raw)?;
    match scalar {
        Scalar::Num(v, raw_num) if v >= 0.0 => Ok((op, v, raw_num)),
        _ => Err(format!(
            "{field} expects non-negative numeric literal, got {val_raw:?}"
        )),
    }
}

fn parse_upper_int_clause(raw: &str, field: &str) -> Result<usize, String> {
    let s = raw.trim();
    let val_raw = s.strip_prefix("<=").map(str::trim).unwrap_or(s);
    val_raw
        .parse::<usize>()
        .map_err(|_| format!("{field} expects non-negative integer, got {raw:?}"))
}

fn apply_race_clause(p: &mut PendingRace, raw: &str) -> Result<(), String> {
    let s = raw.trim();
    if s.is_empty() {
        return Ok(());
    }
    if let Some(rest) = s.strip_prefix("min_fallback_ms") {
        let rest = rest.trim();
        if !rest.starts_with('>') {
            return Err(format!(
                "min_fallback_ms expects `>= <ms>` or `> <ms>`, got {rest:?}"
            ));
        }
        p.min_fallback_ms = Some(parse_cmp_num_clause(rest, "min_fallback_ms")?);
        return Ok(());
    }
    if let Some(rest) = s.strip_prefix("js_fallback_ms") {
        let rest = rest.trim();
        let (op, rhs_raw) = if let Some(r) = rest.strip_prefix(">=") {
            (CmpOp::Ge, r.trim())
        } else if let Some(r) = rest.strip_prefix('>') {
            (CmpOp::Gt, r.trim())
        } else {
            return Err(format!(
                "js_fallback_ms expects `> <bound>` or `>= <bound>`, got {rest:?}"
            ));
        };
        let rhs = if let Ok(Scalar::Num(v, raw_num)) = expr::parse_scalar_literal(rhs_raw) {
            TimingRhs::Literal(v, raw_num)
        } else if rhs_raw.contains('.')
            && rhs_raw.split('.').all(|seg| {
                !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            })
        {
            TimingRhs::JsonField(rhs_raw.to_string())
        } else {
            return Err(format!(
                "js_fallback_ms expects numeric literal or json.field, got {rhs_raw:?}"
            ));
        };
        p.js_fallback_ms = Some(TimingBound { op, rhs });
        return Ok(());
    }
    if let Some(rest) = s.strip_prefix("require_cancel_on") {
        let hooks = parse_string_list_brackets(rest)?;
        for h in hooks {
            if !p.require_cancel_on.contains(&h) {
                p.require_cancel_on.push(h);
            }
        }
        return Ok(());
    }
    if s == "require_monotonic_fence" {
        p.require_monotonic_fence = true;
        return Ok(());
    }
    if let Some(rest) = s.strip_prefix("max_unfenced") {
        p.max_unfenced = Some(parse_upper_int_clause(rest, "max_unfenced")?);
        return Ok(());
    }
    if let Some(rest) = s.strip_prefix("max_unpaired") {
        p.max_unpaired = Some(parse_upper_int_clause(rest, "max_unpaired")?);
        return Ok(());
    }
    if let Some(rest) = s.strip_prefix("allow ") {
        let trimmed = rest.trim();
        let (pattern, tail) = if trimmed.starts_with('"') {
            parse_single_quoted_prefix(trimmed)?
        } else {
            match trimmed.split_once(char::is_whitespace) {
                Some((pat, t)) => (pat.to_string(), t.trim()),
                None => (trimmed.to_string(), ""),
            }
        };
        if pattern.is_empty() {
            return Err("allow pattern cannot be empty".into());
        }
        let reason = if tail.is_empty() {
            String::new()
        } else if let Some(r_raw) = tail.strip_prefix("reason ") {
            let (r, rem) = parse_single_quoted_prefix(r_raw)?;
            if !rem.is_empty() {
                return Err(format!(
                    "unexpected trailing tokens after allow reason: {rem:?}"
                ));
            }
            r
        } else if tail.starts_with('"') {
            let (r, rem) = parse_single_quoted_prefix(tail)?;
            if !rem.is_empty() {
                return Err(format!(
                    "unexpected trailing tokens after allow reason: {rem:?}"
                ));
            }
            r
        } else {
            tail.to_string()
        };
        if !p.allows.iter().any(|a| a.pattern == pattern) {
            p.allows.push(RaceAllowEntry { pattern, reason });
        }
        return Ok(());
    }
    Err(format!("unexpected race clause {s:?}"))
}

fn finalize_race(
    p: PendingRace,
    parent: &Option<Box<Contract>>,
    races: &mut crate::json::SmallMap<String, RaceSpec>,
) -> Result<(), String> {
    let spec = RaceSpec {
        universe: p.universe,
        min_fallback_ms: p.min_fallback_ms,
        js_fallback_ms: p.js_fallback_ms,
        require_cancel_on: p.require_cancel_on,
        require_monotonic_fence: p.require_monotonic_fence,
        max_unfenced: p.max_unfenced,
        max_unpaired: p.max_unpaired,
        allows: p.allows,
    };
    if spec.is_empty() {
        return Err(format!("race {} has no active constraints", p.name));
    }
    if let Some(par) = parent {
        if let Some(prev) = par.races.get(&p.name) {
            races::check_race_monotonicity(&p.name, prev, &spec, &format!("extends:{}", par.name))?;
        }
    }
    races.insert(p.name, spec);
    Ok(())
}

struct PendingSingularity {
    lineno: usize,
    name: String,
    universe: String,
    braced: bool,
    max_count: Option<usize>,
    max_lines: Option<usize>,
    max_exports: Option<usize>,
}

impl PendingSingularity {
    fn new(
        lineno: usize,
        name: String,
        universe: String,
        braced: bool,
        inherited: Option<SingularitySpec>,
    ) -> Result<Self, String> {
        if let Some(prev) = inherited {
            if prev.universe != universe {
                return Err(format!(
                    "child cannot change universe of inherited singularity {name} ({:?} -> {:?})",
                    prev.universe, universe
                ));
            }
            Ok(Self {
                lineno,
                name,
                universe,
                braced,
                max_count: Some(prev.max_count),
                max_lines: prev.max_lines,
                max_exports: prev.max_exports,
            })
        } else {
            Ok(Self {
                lineno,
                name,
                universe,
                braced,
                max_count: None,
                max_lines: None,
                max_exports: None,
            })
        }
    }
}

fn split_singularity_header(rest: &str) -> Result<((String, String), String, bool, bool), String> {
    let trimmed = rest.trim();
    let (key, after_key) = trimmed
        .split_once(char::is_whitespace)
        .ok_or_else(|| "expected `singularity <name> on <universe>`".to_string())?;
    let key = key.trim();
    if !is_valid_name(key) {
        return Err(format!("invalid singularity name {key:?}"));
    }
    let after_on = after_key
        .trim_start()
        .strip_prefix("on ")
        .ok_or_else(|| "expected `singularity <name> on <universe>`".to_string())?
        .trim_start();
    if let Some((uni_raw, brace_tail)) = after_on.split_once('{') {
        let uni = uni_raw.trim();
        if !is_valid_name(uni) {
            return Err(format!(
                "invalid universe name {uni:?} in singularity {key}"
            ));
        }
        let tail = brace_tail.trim();
        if let Some(before_close) = tail.strip_suffix('}') {
            return Ok((
                (key.to_string(), uni.to_string()),
                before_close.trim().to_string(),
                true,
                true,
            ));
        }
        return Ok((
            (key.to_string(), uni.to_string()),
            tail.to_string(),
            true,
            false,
        ));
    }
    let (uni, tail) = match after_on.split_once(char::is_whitespace) {
        Some((u, t)) => (u.trim(), t.trim()),
        None => (after_on.trim(), ""),
    };
    if !is_valid_name(uni) {
        return Err(format!(
            "invalid universe name {uni:?} in singularity {key}"
        ));
    }
    Ok((
        (key.to_string(), uni.to_string()),
        tail.to_string(),
        false,
        false,
    ))
}

fn is_singularity_clause_line(s: &str) -> bool {
    s.starts_with("max_count") || s.starts_with("max_lines") || s.starts_with("max_exports")
}

fn apply_singularity_clause(p: &mut PendingSingularity, raw: &str) -> Result<(), String> {
    let toks: Vec<&str> = raw.split_whitespace().collect();
    let mut i = 0usize;
    while i < toks.len() {
        let field = toks[i];
        if !matches!(field, "max_count" | "max_lines" | "max_exports") {
            return Err(format!("unexpected singularity clause {field:?}"));
        }
        let next = toks
            .get(i + 1)
            .ok_or_else(|| format!("expected integer after `{field}`"))?;
        let (val_raw, step) = if *next == "<=" {
            let v = toks
                .get(i + 2)
                .ok_or_else(|| format!("expected integer after `{field} <=`"))?;
            (*v, 3)
        } else if let Some(rest) = next.strip_prefix("<=") {
            if rest.is_empty() {
                return Err(format!("expected integer after `{field} <=`"));
            }
            (rest, 2)
        } else {
            (*next, 2)
        };
        let n = val_raw
            .parse::<usize>()
            .map_err(|_| format!("{field} expects non-negative integer, got {val_raw:?}"))?;
        match field {
            "max_count" => p.max_count = Some(n),
            "max_lines" => p.max_lines = Some(n),
            "max_exports" => p.max_exports = Some(n),
            _ => unreachable!(),
        }
        i += step;
    }
    Ok(())
}

fn finalize_singularity(
    p: PendingSingularity,
    parent: &Option<Box<Contract>>,
    singularities: &mut crate::json::SmallMap<String, SingularitySpec>,
) -> Result<(), String> {
    let max_count = p
        .max_count
        .ok_or_else(|| format!("singularity {} requires `max_count <N>`", p.name))?;
    let spec = SingularitySpec {
        universe: p.universe,
        max_count,
        max_lines: p.max_lines,
        max_exports: p.max_exports,
    };
    if let Some(par) = parent {
        if let Some(prev) = par.singularities.get(&p.name) {
            singularity::check_singularity_monotonicity(
                &p.name,
                prev,
                &spec,
                &format!("extends:{}", par.name),
            )?;
        }
    }
    singularities.insert(p.name, spec);
    Ok(())
}

struct PendingTrace {
    lineno: usize,
    name: String,
    braced: bool,
    inherited: Vec<TraceAssertion>,
    added: Vec<TraceAssertion>,
}

impl PendingTrace {
    fn new(lineno: usize, name: String, braced: bool, inherited: Option<TraceSpec>) -> Self {
        Self {
            lineno,
            name,
            braced,
            inherited: inherited.map(|t| t.assertions).unwrap_or_default(),
            added: Vec::new(),
        }
    }
}

fn split_trace_header(rest: &str) -> Result<(String, String, bool, bool), String> {
    let trimmed = rest.trim();
    if let Some((name_raw, brace_tail)) = trimmed.split_once('{') {
        let key = name_raw.trim();
        if !is_valid_name(key) {
            return Err(format!("invalid trace rule name {key:?}"));
        }
        let tail = brace_tail.trim();
        if let Some(before_close) = tail.strip_suffix('}') {
            return Ok((key.to_string(), before_close.trim().to_string(), true, true));
        }
        return Ok((key.to_string(), tail.to_string(), true, false));
    }
    let (key, tail) = match trimmed.split_once(char::is_whitespace) {
        Some((k, t)) => (k.trim(), t.trim()),
        None => (trimmed, ""),
    };
    if !is_valid_name(key) {
        return Err(format!("invalid trace rule name {key:?}"));
    }
    Ok((key.to_string(), tail.to_string(), false, false))
}

fn is_trace_clause_line(s: &str) -> bool {
    s.starts_with("assert ")
}

fn parse_trace_assertion(raw: &str) -> Result<TraceAssertion, String> {
    let rest = raw
        .trim()
        .strip_prefix("assert ")
        .ok_or_else(|| format!("expected `assert <agg>(<path>) <op> <number>`, got {raw:?}"))?
        .trim();
    let open = rest
        .find('(')
        .ok_or_else(|| format!("expected `<agg>(<path>)` in trace assertion {raw:?}"))?;
    let agg_raw = rest[..open].trim();
    let agg = TraceAgg::parse(agg_raw).ok_or_else(|| {
        format!("unknown trace aggregate {agg_raw:?} (expected max, min, count, or p95)")
    })?;
    let after_open = &rest[open + 1..];
    let close = after_open
        .find(')')
        .ok_or_else(|| format!("missing ')' in trace assertion {raw:?}"))?;
    let path = after_open[..close].trim();
    if path.is_empty()
        || !path.split('.').all(|seg| {
            !seg.is_empty()
                && seg
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
        })
    {
        return Err(format!("invalid trace JSON path {path:?}"));
    }
    let rhs = after_open[close + 1..].trim();
    let (op, num_raw) = if let Some(r) = rhs.strip_prefix("<=") {
        (CmpOp::Le, r.trim())
    } else if let Some(r) = rhs.strip_prefix(">=") {
        (CmpOp::Ge, r.trim())
    } else if let Some(r) = rhs.strip_prefix("==") {
        (CmpOp::Eq, r.trim())
    } else if let Some(r) = rhs.strip_prefix("!=") {
        (CmpOp::Ne, r.trim())
    } else if let Some(r) = rhs.strip_prefix('<') {
        (CmpOp::Lt, r.trim())
    } else if let Some(r) = rhs.strip_prefix('>') {
        (CmpOp::Gt, r.trim())
    } else {
        return Err(format!(
            "expected comparison operator (<=, <, >=, >, ==, !=) in trace assertion {raw:?}"
        ));
    };
    let scalar = expr::parse_scalar_literal(num_raw)?;
    match scalar {
        Scalar::Num(bound, bound_raw) => Ok(TraceAssertion {
            agg,
            path: path.to_string(),
            op,
            bound,
            bound_raw,
        }),
        _ => Err(format!(
            "trace assertion bound must be numeric, got {num_raw:?}"
        )),
    }
}

fn apply_trace_clause(p: &mut PendingTrace, raw: &str) -> Result<(), String> {
    let s = raw.trim();
    if s.is_empty() {
        return Ok(());
    }
    let assertion = parse_trace_assertion(s)?;
    p.added.push(assertion);
    Ok(())
}

fn finalize_trace(
    p: PendingTrace,
    parent: &Option<Box<Contract>>,
    traces: &mut crate::json::SmallMap<String, TraceSpec>,
) -> Result<(), String> {
    let overridden_keys: BTreeSet<(TraceAgg, String)> =
        p.added.iter().map(|a| (a.agg, a.path.clone())).collect();
    let mut merged = Vec::new();
    for inh in p.inherited {
        if !overridden_keys.contains(&(inh.agg, inh.path.clone())) {
            merged.push(inh);
        }
    }
    merged.extend(p.added);
    if merged.is_empty() {
        return Err(format!("trace {} requires at least one `assert`", p.name));
    }
    let spec = TraceSpec { assertions: merged };
    if let Some(par) = parent {
        if let Some(prev) = par.traces.get(&p.name) {
            trace::check_trace_monotonicity(
                &p.name,
                prev,
                &spec,
                &format!("extends:{}", par.name),
            )?;
        }
    }
    traces.insert(p.name, spec);
    Ok(())
}

fn complete_probe_universe(var: &str) -> Option<&str> {
    let open = var.find('(')?;
    if !var.ends_with(')') {
        return None;
    }
    let fn_name = &var[..open];
    let inner = &var[open + 1..var.len() - 1];
    match fn_name {
        "covered_count" | "gap_count" | "waived_count" | "covered_ratio" => Some(inner),
        "tier_count" | "tier_ratio" => inner.split_once(',').map(|(u, _)| u),
        _ => None,
    }
}

fn compute_completeness_probe(
    var: &str,
    universes: &BTreeMap<String, ExtractedUniverse>,
    complete_by_universe: &BTreeMap<String, CompleteEvalResult>,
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
        "universe_size" => {
            let u = universes
                .get(inner)
                .ok_or_else(|| format!("missing extracted universe {inner:?}"))?;
            Ok(Some(u.entities.len() as f64))
        }
        "covered_count" => {
            let r = complete_by_universe
                .get(inner)
                .ok_or_else(|| format!("missing complete evaluation for universe {inner:?}"))?;
            Ok(Some(r.covered_count as f64))
        }
        "gap_count" => {
            let r = complete_by_universe
                .get(inner)
                .ok_or_else(|| format!("missing complete evaluation for universe {inner:?}"))?;
            Ok(Some(r.gap_count as f64))
        }
        "waived_count" => {
            let r = complete_by_universe
                .get(inner)
                .ok_or_else(|| format!("missing complete evaluation for universe {inner:?}"))?;
            Ok(Some(r.waived_count as f64))
        }
        "covered_ratio" => {
            let r = complete_by_universe
                .get(inner)
                .ok_or_else(|| format!("missing complete evaluation for universe {inner:?}"))?;
            Ok(Some(r.covered_ratio()))
        }
        "tier_count" | "tier_ratio" => {
            let (u_name, raw_tier) = inner
                .split_once(',')
                .ok_or_else(|| format!("invalid tier probe {var}"))?;
            let tier_str = raw_tier.trim().trim_matches('"');
            let tier = Tier::parse_required(tier_str)
                .ok_or_else(|| format!("unknown tier {tier_str:?} in {var}"))?;
            let r = complete_by_universe
                .get(u_name)
                .ok_or_else(|| format!("missing complete evaluation for universe {u_name:?}"))?;
            if fn_name == "tier_count" {
                Ok(Some(r.tier_count(tier) as f64))
            } else {
                Ok(Some(r.tier_ratio(tier)))
            }
        }
        _ => Ok(None),
    }
}

fn split_reject_items(raw: &str) -> Result<Vec<String>, String> {
    let mut items = Vec::new();
    let mut cur = String::new();
    let mut in_quote = false;
    let mut escaped = false;
    let mut paren_depth = 0usize;
    for ch in raw.chars() {
        if escaped {
            cur.push(ch);
            escaped = false;
            continue;
        }
        if ch == '\\' && in_quote {
            cur.push(ch);
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_quote = !in_quote;
            cur.push(ch);
            continue;
        }
        if !in_quote {
            if ch == '(' {
                paren_depth += 1;
            } else if ch == ')' && paren_depth > 0 {
                paren_depth -= 1;
            } else if ch == ',' && paren_depth == 0 {
                items.push(cur.trim().to_string());
                cur.clear();
                continue;
            }
        }
        cur.push(ch);
    }
    if in_quote {
        return Err("unterminated string in reject clause".into());
    }
    if !cur.trim().is_empty() {
        items.push(cur.trim().to_string());
    }
    Ok(items)
}

fn normalize_reject_field(raw: &str) -> String {
    if raw.contains('(') && raw.ends_with(')') {
        raw.chars().filter(|c| !c.is_whitespace()).collect()
    } else {
        raw.to_string()
    }
}

fn make_env(vars: &BTreeMap<String, Kind>) -> BTreeMap<String, String> {
    crate::json::bmap(
        vars.keys()
            .enumerate()
            .map(|(i, k)| (k.clone(), format!("v_{i}"))),
    )
}

const Z3_PROCESS_TIMEOUT: Duration = Duration::from_secs(20);

pub(crate) fn run_z3(script: &str) -> Result<Vec<String>, String> {
    let mut child = Command::new("z3")
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to launch z3: {e}"))?;

    // Drain stdout/stderr concurrently so large models cannot deadlock pipes
    let mut stdout_pipe = child
        .stdout
        .take()
        .ok_or_else(|| "missing z3 stdout".to_string())?;
    let mut stderr_pipe = child
        .stderr
        .take()
        .ok_or_else(|| "missing z3 stderr".to_string())?;
    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout_pipe.read_to_end(&mut buf);
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr_pipe.read_to_end(&mut buf);
        buf
    });

    if let Some(mut stdin) = child.stdin.take() {
        if let Err(e) = stdin.write_all(script.as_bytes()) {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("failed writing to z3: {e}"));
        }
    }

    // Bounded wait with explicit kill-on-timeout so a hung solver can never stall an agent turn
    let deadline = Instant::now() + Z3_PROCESS_TIMEOUT;
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break s,
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err("z3 solver timed out after 20s".into());
                }
                thread::sleep(Duration::from_micros(250));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("failed waiting for z3: {e}"));
            }
        }
    };

    let out_bytes = out_handle.join().unwrap_or_default();
    let err_bytes = err_handle.join().unwrap_or_default();
    let stdout = String::from_utf8_lossy(&out_bytes).to_string();
    let stderr = String::from_utf8_lossy(&err_bytes).to_string();
    if !status.success() || !stderr.trim().is_empty() {
        let msg = format!("{stderr}{stdout}");
        return Err(format!("solver failure {}", &msg[..msg.len().min(300)]));
    }
    Ok(stdout.lines().map(String::from).collect())
}

pub(crate) fn parse_z3_info_version(line: &str) -> String {
    if let Some(start) = line.find('"') {
        if let Some(end) = line[start + 1..].find('"') {
            return format!("Z3 version {}", &line[start + 1..start + 1 + end]);
        }
    }
    line.trim().to_string()
}

fn synthetic_violation(mode: ForbidMode, pat: &str) -> String {
    match mode {
        ForbidMode::Quoted | ForbidMode::StringLit => format!("let bad = \"{pat}\";"),
        ForbidMode::Symbol | ForbidMode::CodeSymbol => format!("let x = {pat};"),
        ForbidMode::Call => format!("let x = {pat}();"),
        ForbidMode::Text | ForbidMode::IText => format!("// {pat}"),
    }
}

fn forbid_matches_tokens(
    mode: ForbidMode,
    pat: &str,
    toks: &[lexer::LexToken<'_>],
) -> Option<usize> {
    for t in toks {
        let hit = match (mode, t.kind) {
            (ForbidMode::CodeSymbol, LexKind::Ident) => t.text == pat,
            (ForbidMode::Call, LexKind::Call) => t.text == pat,
            (ForbidMode::StringLit, LexKind::StringLit) => t.text.eq_ignore_ascii_case(pat),
            _ => false,
        };
        if hit {
            return Some(t.line);
        }
    }
    None
}

fn forbid_matches_lexed(
    mode: ForbidMode,
    pat: &str,
    text: &str,
    style: LangStyle,
) -> Option<usize> {
    let toks = lexer::lex_source(text, style);
    forbid_matches_tokens(mode, pat, &toks)
}

fn compute_image_probe(
    var: &str,
    images: &BTreeMap<String, RgbImage>,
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
        "width" => Ok(Some(images[inner].width as f64)),
        "height" => Ok(Some(images[inner].height as f64)),
        "mean_luma" => Ok(Some(images[inner].luma_stats().0)),
        "min_luma" => Ok(Some(images[inner].luma_stats().1)),
        "max_luma" => Ok(Some(images[inner].luma_stats().2)),
        "pixel_rmse" => {
            let (a, b) = inner
                .split_once(',')
                .ok_or_else(|| format!("invalid pixel_rmse probe {var}"))?;
            Ok(Some(images[a].pixel_rmse(&images[b])?))
        }
        _ => Ok(None),
    }
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn forbid_matches_line(mode: ForbidMode, pat: &str, line: &str) -> bool {
    match mode {
        ForbidMode::Text => line.contains(pat),
        ForbidMode::IText => line
            .to_ascii_lowercase()
            .contains(&pat.to_ascii_lowercase()),
        ForbidMode::Symbol => {
            let lb = line.as_bytes();
            let pb = pat.as_bytes();
            if pb.is_empty() || pb.len() > lb.len() {
                return false;
            }
            let mut pos = 0;
            while let Some(idx) = line[pos..].find(pat) {
                let start = pos + idx;
                let end = start + pb.len();
                let left_ok = start == 0 || !is_ident_byte(lb[start - 1]);
                let right_ok = end == lb.len() || !is_ident_byte(lb[end]);
                if left_ok && right_ok {
                    return true;
                }
                pos = start + 1;
            }
            false
        }
        ForbidMode::Quoted => {
            let lower_line = line.to_ascii_lowercase();
            let lower_pat = pat.to_ascii_lowercase();
            let double = format!("\"{lower_pat}\"");
            let single = format!("'{lower_pat}'");
            lower_line.contains(&double) || lower_line.contains(&single)
        }
        ForbidMode::CodeSymbol | ForbidMode::Call | ForbidMode::StringLit => false,
    }
}

fn resolve_base_and_rel(
    raw: &str,
    root: &Path,
    artifacts: Option<&Path>,
) -> Result<(PathBuf, String), String> {
    let (base, rel) = if let Some(rest) = raw.strip_prefix("@artifacts/") {
        let arts = artifacts.ok_or_else(|| format!("{raw:?} requires --artifacts <dir>"))?;
        (
            fs::canonicalize(arts)
                .map_err(|e| format!("cannot resolve --artifacts {}: {e}", arts.display()))?,
            rest.to_string(),
        )
    } else {
        (
            fs::canonicalize(root)
                .map_err(|e| format!("cannot resolve --root {}: {e}", root.display()))?,
            raw.to_string(),
        )
    };
    let rel_path = Path::new(&rel);
    if rel_path.is_absolute() {
        return Err(format!(
            "absolute paths are forbidden in contracts: {raw:?}"
        ));
    }
    for comp in rel_path.components() {
        if matches!(comp, Component::ParentDir) {
            return Err(format!(
                "parent traversal '..' is forbidden in contracts: {raw:?}"
            ));
        }
    }
    Ok((base, rel))
}

fn resolve_single_file(
    raw: &str,
    root: &Path,
    artifacts: Option<&Path>,
) -> Result<PathBuf, String> {
    let (base, rel) = resolve_base_and_rel(raw, root, artifacts)?;
    let joined = base.join(&rel);
    let canon = fs::canonicalize(&joined)
        .map_err(|_| format!("missing artifact file: {}", joined.display()))?;
    if !canon.starts_with(&base) {
        return Err(format!("file escapes root: {raw:?}"));
    }
    if !canon.is_file() {
        return Err(format!("missing artifact file: {}", canon.display()));
    }
    Ok(canon)
}

fn expand_glob(raw: &str, root: &Path, artifacts: Option<&Path>) -> Result<Vec<PathBuf>, String> {
    let (base, rel) = resolve_base_and_rel(raw, root, artifacts)?;
    let pat_segs: Vec<&str> = rel.split('/').filter(|s| !s.is_empty()).collect();
    if pat_segs.is_empty() {
        return Err(format!("empty glob {raw:?}"));
    }
    // Walk only from the literal non-wildcard prefix directory for speed
    let mut prefix = base.clone();
    let mut split_idx = 0;
    while split_idx < pat_segs.len() && !has_wild(pat_segs[split_idx]) {
        prefix.push(pat_segs[split_idx]);
        split_idx += 1;
    }
    let mut matched = Vec::new();
    if split_idx == pat_segs.len() {
        if prefix.is_file() {
            let canon = fs::canonicalize(&prefix)
                .map_err(|e| format!("cannot resolve {}: {e}", prefix.display()))?;
            if !canon.starts_with(&base) {
                return Err(format!("matched path escapes root: {}", canon.display()));
            }
            matched.push(canon);
        }
        return Ok(matched);
    }
    if !prefix.exists() {
        return Ok(matched);
    }
    let rem_segs = &pat_segs[split_idx..];
    walk_collect(&prefix, &prefix, rem_segs, &base, &mut matched)?;
    matched.sort_unstable();
    matched.dedup();
    Ok(matched)
}

fn has_wild(seg: &str) -> bool {
    seg.contains('*') || seg.contains('?')
}

fn walk_collect(
    start_dir: &Path,
    cur_dir: &Path,
    rem_segs: &[&str],
    base: &Path,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let entries = match fs::read_dir(cur_dir) {
        Ok(rd) => rd,
        Err(_) => return Ok(()),
    };
    for ent in entries.flatten() {
        let p = ent.path();
        if p.is_dir() {
            // Only recurse if remaining pattern can match deeper paths
            if rem_segs.len() > 1 || rem_segs.contains(&"**") {
                walk_collect(start_dir, &p, rem_segs, base, out)?;
            }
        } else if p.is_file() {
            if let Ok(rel) = p.strip_prefix(start_dir) {
                let path_segs: Vec<String> = rel
                    .components()
                    .filter_map(|c| match c {
                        Component::Normal(os) => Some(os.to_string_lossy().into_owned()),
                        _ => None,
                    })
                    .collect();
                let refs: Vec<&str> = path_segs.iter().map(String::as_str).collect();
                if glob_match_segments(rem_segs, &refs) {
                    let canon = fs::canonicalize(&p)
                        .map_err(|e| format!("cannot resolve {}: {e}", p.display()))?;
                    if !canon.starts_with(base) {
                        return Err(format!("matched path escapes root: {}", canon.display()));
                    }
                    out.push(canon);
                }
            }
        }
    }
    Ok(())
}

fn glob_match_segments(pat: &[&str], path: &[&str]) -> bool {
    if pat.is_empty() {
        return path.is_empty();
    }
    if pat[0] == "**" {
        // Match 0 or more directory segments
        if glob_match_segments(&pat[1..], path) {
            return true;
        }
        if !path.is_empty() && glob_match_segments(pat, &path[1..]) {
            return true;
        }
        return false;
    }
    if path.is_empty() {
        return false;
    }
    wildcard_match(pat[0], path[0]) && glob_match_segments(&pat[1..], &path[1..])
}

fn wildcard_match(pat: &str, text: &str) -> bool {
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

fn digest_file_set(paths: &[PathBuf]) -> Result<String, String> {
    let mut parts = Vec::with_capacity(paths.len());
    for p in paths {
        let bytes = fs::read(p).map_err(|e| format!("cannot read {}: {e}", p.display()))?;
        let name = p
            .file_name()
            .map(|s| s.to_string_lossy())
            .unwrap_or_default();
        parts.push(format!("{name}:{}", sha256_hex(&bytes)));
    }
    Ok(sha256_hex(parts.join("\n").as_bytes()))
}

fn digest_file_set_cached(
    paths: &[PathBuf],
    cache: &mut BTreeMap<PathBuf, Vec<u8>>,
) -> Result<String, String> {
    type DigestItem = (usize, Option<(PathBuf, Vec<u8>)>, String);
    if paths.len() >= 4 {
        let n_threads = paths.len().min(6);
        let cache_ref = &*cache;
        let loaded: Result<Vec<Vec<DigestItem>>, String> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(n_threads);
            for tid in 0..n_threads {
                handles.push(s.spawn(move || -> Result<Vec<DigestItem>, String> {
                    let mut out = Vec::new();
                    for idx in (tid..paths.len()).step_by(n_threads) {
                        let p = &paths[idx];
                        let name = p
                            .file_name()
                            .map(|n| n.to_string_lossy())
                            .unwrap_or_default();
                        if let Some(existing) = cache_ref.get(p) {
                            out.push((idx, None, format!("{name}:{}", sha256_hex(existing))));
                        } else {
                            let bytes = fs::read(p)
                                .map_err(|e| format!("cannot read {}: {e}", p.display()))?;
                            let digest = format!("{name}:{}", sha256_hex(&bytes));
                            out.push((idx, Some((p.clone(), bytes)), digest));
                        }
                    }
                    Ok(out)
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("digest worker"))
                .collect()
        });
        let mut parts = vec![String::new(); paths.len()];
        for batch in loaded? {
            for (idx, opt_entry, part) in batch {
                if let Some((p, bytes)) = opt_entry {
                    cache.insert(p, bytes);
                }
                parts[idx] = part;
            }
        }
        return Ok(sha256_hex(parts.join("\n").as_bytes()));
    }
    let mut parts = Vec::with_capacity(paths.len());
    for p in paths {
        if !cache.contains_key(p) {
            let bytes = fs::read(p).map_err(|e| format!("cannot read {}: {e}", p.display()))?;
            cache.insert(p.clone(), bytes);
        }
        let bytes = &cache[p];
        let name = p
            .file_name()
            .map(|s| s.to_string_lossy())
            .unwrap_or_default();
        parts.push(format!("{name}:{}", sha256_hex(bytes)));
    }
    Ok(sha256_hex(parts.join("\n").as_bytes()))
}

fn lookup_json_path<'a>(doc: &'a Json, segs: &[&str], full: &str) -> Result<&'a Json, String> {
    let mut cur = doc;
    for s in segs {
        cur = cur
            .as_obj()
            .and_then(|m| m.get(*s))
            .ok_or_else(|| format!("missing JSON field {full}"))?;
    }
    Ok(cur)
}

fn set_json_path(doc: &mut Json, segs: &[&str], val: Json, full: &str) -> Result<(), String> {
    if segs.is_empty() {
        return Err(format!("empty field path {full}"));
    }
    let mut cur = doc;
    for s in &segs[..segs.len() - 1] {
        cur = match cur {
            Json::Obj(m) => m
                .get_mut(*s)
                .ok_or_else(|| format!("missing JSON field {full} during reject mutation"))?,
            _ => return Err(format!("missing JSON field {full} during reject mutation")),
        };
    }
    match cur {
        Json::Obj(m) if m.contains_key(segs[segs.len() - 1]) => {
            m.insert(segs[segs.len() - 1].to_string(), val);
            Ok(())
        }
        _ => Err(format!("missing JSON field {full} during reject mutation")),
    }
}

fn scalar_to_json(s: &Scalar) -> Json {
    match s {
        Scalar::Num(n, _) => Json::Num(*n),
        Scalar::Bool(b) => Json::Bool(*b),
        Scalar::Str(v) => Json::Str(v.clone()),
    }
}

fn extract_values(
    vars: &BTreeMap<String, Kind>,
    docs: &BTreeMap<String, Json>,
    counts: &BTreeMap<String, usize>,
    probes: &BTreeMap<String, f64>,
) -> Result<BTreeMap<String, Val>, String> {
    let mut out = BTreeMap::new();
    for (var, kind) in vars {
        if let Some(target) = var.strip_prefix("count(").and_then(|s| s.strip_suffix(')')) {
            let n = *counts
                .get(target)
                .ok_or_else(|| format!("missing count for {target}"))?;
            out.insert(var.clone(), Val::Num(n as f64));
        } else if let Some(&pv) = probes.get(var) {
            out.insert(var.clone(), Val::Num(pv));
        } else {
            let mut segs = var.split('.');
            let root_name = segs.next().unwrap();
            let rest: Vec<&str> = segs.collect();
            let doc = docs
                .get(root_name)
                .ok_or_else(|| format!("missing json artifact {root_name}"))?;
            let raw = lookup_json_path(doc, &rest, var)?;
            let typed = match (kind, raw) {
                (Kind::Num, Json::Int(i)) => Val::Num(*i as f64),
                (Kind::Num, Json::Num(n)) if n.is_finite() => Val::Num(*n),
                (Kind::Num, Json::Bool(_)) => {
                    return Err(format!("{var}: expected number, got bool"));
                }
                (Kind::Num, other) => {
                    return Err(format!("{var}: expected number, got {:?}", other));
                }
                (Kind::Bool, Json::Bool(b)) => Val::Bool(*b),
                (Kind::Bool, other) => {
                    return Err(format!("{var}: expected bool, got {:?}", other));
                }
                (Kind::Str, Json::Str(s)) => Val::Str(s.clone()),
                (Kind::Str, other) => {
                    return Err(format!("{var}: expected string, got {:?}", other));
                }
            };
            out.insert(var.clone(), typed);
        }
    }
    Ok(out)
}

pub fn format_brief(
    path: &Path,
    root: Option<&Path>,
    artifacts: Option<&Path>,
) -> Result<String, String> {
    let contract = Contract::load(path)?;
    let (static_obs, _) = contract.prove_static(None)?;
    let chain_names: Vec<String> = contract
        .chain_digests()
        .into_iter()
        .map(|(n, _)| n)
        .collect();

    let mut out = String::new();
    out.push_str(&format!(
        "# LOCKED LAW CONTRACT: {} (chain: {})\n",
        contract.name,
        chain_names.join(" -> ")
    ));
    out.push_str("# Rules are enforced fail-closed by `law` at Stop and git commit. Do not take forbidden shortcuts or leave artifacts stale.\n\n");

    if !contract.sources.is_empty() {
        out.push_str("SOURCES:\n");
        for (k, globs) in &contract.sources {
            out.push_str(&format!("  {k} = {}\n", globs.join(" | ")));
        }
        out.push('\n');
    }

    if !contract.singularities.is_empty() {
        let live_sings = match root {
            Some(r) => contract.inspect_live_singularities(r, artifacts),
            None => BTreeMap::new(),
        };
        out.push_str("SINGULARITY CEILINGS (anti-sprawl & anti-stuffing):\n");
        for (k, s) in &contract.singularities {
            let mut caps = Vec::new();
            if let Some(ml) = s.max_lines {
                caps.push(format!("max_lines {ml}"));
            }
            if let Some(me) = s.max_exports {
                caps.push(format!("max_exports {me}"));
            }
            let cap_str = if caps.is_empty() {
                String::new()
            } else {
                format!(" ({})", caps.join(", "))
            };
            if let Some(live) = live_sings.get(k) {
                let status = if live.offenders.is_empty() {
                    "OK"
                } else {
                    "OVER"
                };
                out.push_str(&format!(
                    "  - {k} on {}: live {}/{} [{status}]{cap_str}\n",
                    s.universe, live.count, s.max_count
                ));
            } else {
                out.push_str(&format!(
                    "  - {k} on {}: max_count {}{cap_str}\n",
                    s.universe, s.max_count
                ));
            }
        }
        out.push('\n');
    }

    if !contract.forbids.is_empty() {
        out.push_str("FORBIDDEN SHORTCUTS (must NOT appear in sources):\n");
        for (k, f) in &contract.forbids {
            let pats: Vec<String> = f.patterns.iter().map(|p| format!("{p:?}")).collect();
            out.push_str(&format!(
                "  - {k} [{}] {} in {}\n",
                f.mode.as_str(),
                pats.join(" | "),
                f.target
            ));
        }
        out.push('\n');
    }

    if !contract.checks.is_empty() {
        out.push_str("REQUIRED TARGETS (monotonic ratchets cannot be loosened):\n");
        for (k, c) in &contract.checks {
            out.push_str(&format!("  - {k} [{}] {}\n", c.kind, c.expr_src));
        }
        out.push('\n');
    }

    if !contract.completes.is_empty() {
        out.push_str("COMPLETENESS OBLIGATIONS (closed-world partition U = M ⊔ W ⊔ G):\n");
        for (k, c) in &contract.completes {
            let mut reqs = vec![
                format!("on {}", c.universe),
                format!("using {}", c.registry),
                format!("min_tier {}", c.min_tier.as_str()),
                format!("max_waivers {}", c.max_waivers),
                format!("max_gaps {}", c.max_gaps),
            ];
            if let Some(fi) = c.max_fan_in {
                reqs.push(format!("max_fan_in {fi}"));
            }
            if let Some((_, raw)) = &c.min_variant_coverage {
                reqs.push(format!("require_variant_coverage >= {raw}"));
            }
            out.push_str(&format!("  - {k} ({})\n", reqs.join("; ")));
        }
        out.push('\n');
    }

    if !contract.races.is_empty() {
        out.push_str("RACE PREVENTION OBLIGATIONS (timing, teardown & monotonic fences):\n");
        for (k, r) in &contract.races {
            let mut reqs = vec![format!("on {}", r.universe)];
            if let Some((op, _, ref raw)) = r.min_fallback_ms {
                let s = if op == CmpOp::Gt { ">" } else { ">=" };
                reqs.push(format!("min_fallback_ms {s} {raw}"));
            }
            if let Some(tb) = &r.js_fallback_ms {
                let s = if tb.op == CmpOp::Gt { ">" } else { ">=" };
                match &tb.rhs {
                    TimingRhs::Literal(_, raw) => reqs.push(format!("js_fallback_ms {s} {raw}")),
                    TimingRhs::JsonField(f) => reqs.push(format!("js_fallback_ms {s} {f}")),
                }
            }
            if !r.require_cancel_on.is_empty() {
                reqs.push(format!("require_cancel_on {:?}", r.require_cancel_on));
            }
            if r.require_monotonic_fence {
                reqs.push("require_monotonic_fence".into());
            }
            if let Some(mu) = r.max_unfenced {
                reqs.push(format!("max_unfenced <= {mu}"));
            }
            if let Some(mp) = r.max_unpaired {
                reqs.push(format!("max_unpaired <= {mp}"));
            }
            if !r.allows.is_empty() {
                reqs.push(format!("{} allow(s)", r.allows.len()));
            }
            out.push_str(&format!("  - {k} ({})\n", reqs.join("; ")));
        }
        out.push('\n');
    }

    if !contract.traces.is_empty() {
        out.push_str("RUNTIME TRACE INVARIANTS (verify with --trace <json>):\n");
        for (k, t) in &contract.traces {
            let exprs: Vec<String> = t
                .assertions
                .iter()
                .map(TraceAssertion::format_expr)
                .collect();
            out.push_str(&format!("  - {k}: {}\n", exprs.join("; ")));
        }
        out.push('\n');
    }

    let mut fresh_lines = Vec::new();
    for (k, j) in &contract.jsons {
        if !j.fresh_after.is_empty() {
            fresh_lines.push(format!(
                "  - json   {k} = {} (fresh_after: {})\n",
                j.path,
                j.fresh_after.join(", ")
            ));
        }
    }
    for (k, f) in &contract.files {
        if !f.fresh_after.is_empty() {
            fresh_lines.push(format!(
                "  - files  {k} = {} (fresh_after: {})\n",
                f.path,
                f.fresh_after.join(", ")
            ));
        }
    }
    for (k, img) in &contract.images {
        if !img.fresh_after.is_empty() {
            fresh_lines.push(format!(
                "  - image  {k} = {} (fresh_after: {})\n",
                img.path,
                img.fresh_after.join(", ")
            ));
        }
    }
    for (k, o) in &contract.oracles {
        let mut reqs = Vec::new();
        if !o.fresh_after.is_empty() {
            reqs.push(format!("fresh_after: {}", o.fresh_after.join(", ")));
        }
        reqs.push(format!("min_families >= {}", o.min_families));
        if let Some(ms) = o.max_spotted {
            reqs.push(format!("max_spotted <= {ms}"));
        }
        fresh_lines.push(format!(
            "  - oracle {k} = {} ({})\n",
            o.path,
            reqs.join("; ")
        ));
    }
    if !fresh_lines.is_empty() {
        out.push_str("FRESHNESS & ORACLES (regenerate after editing upstream sources):\n");
        for line in fresh_lines {
            out.push_str(&line);
        }
        out.push('\n');
    }

    if let Some(r) = root {
        match contract.evaluate_workspace(r, artifacts) {
            Ok(live) => {
                out.push_str(&format!(
                    "LIVE STATUS: PASS ({} obligations verified)\n",
                    static_obs.len() + live.obligations.len()
                ));
            }
            Err(err) => {
                out.push_str(&format!("LIVE STATUS: CURRENTLY FAILING — {err}\n"));
            }
        }
    } else {
        out.push_str(&format!(
            "STATIC STATUS: VALID ({} static obligations proved)\n",
            static_obs.len()
        ));
    }

    Ok(out)
}

pub fn verify(
    path: &Path,
    root: Option<&Path>,
    artifacts: Option<&Path>,
    against: Option<&Path>,
    need_digests: bool,
) -> Result<Json, String> {
    verify_detailed(
        path,
        VerifyOptions {
            root,
            artifacts,
            against,
            trace: None,
            strict_trace: false,
            need_digests,
        },
    )
    .map_err(|e| e.message)
}

pub fn verify_detailed(path: &Path, opts: VerifyOptions<'_>) -> Result<Json, VerifyError> {
    let raw_bytes =
        fs::read(path).map_err(|e| format!("cannot read contract {}: {e}", path.display()))?;
    let contract = Contract::load(path)?;
    let baseline = match opts.against {
        Some(p) => Some(Contract::load(p)?),
        None => None,
    };
    let (mut obligations, solver_ver) = contract.prove_static(baseline.as_ref())?;

    let mut out = BTreeMap::new();
    out.insert("abi".into(), Json::Str("contract".into()));
    let chain = contract
        .chain_digests()
        .into_iter()
        .map(|(l, h)| {
            let mut m = BTreeMap::new();
            m.insert("law".into(), Json::Str(l));
            m.insert("sha256".into(), Json::Str(h));
            Json::Obj(m)
        })
        .collect();
    out.insert("chain".into(), Json::Arr(chain));
    if opts.need_digests {
        let exe_bytes = std::env::current_exe()
            .and_then(fs::read)
            .unwrap_or_default();
        out.insert("checker".into(), Json::Str(sha256_hex(&exe_bytes)));
    }
    out.insert("engine".into(), Json::Str("rust-native".into()));
    out.insert("law".into(), Json::Str(contract.name.clone()));
    out.insert("solver".into(), Json::Str(solver_ver));
    out.insert("source".into(), Json::Str(sha256_hex(&raw_bytes)));
    out.insert("version".into(), Json::Num(2.3));

    if let Some(b) = &baseline {
        let mut am = BTreeMap::new();
        am.insert("law".into(), Json::Str(b.name.clone()));
        am.insert("sha256".into(), Json::Str(b.own_digest.clone()));
        out.insert("against".into(), Json::Obj(am));
    }

    if let Some(r) = opts.root {
        let live = contract.evaluate_workspace_detailed(
            r,
            opts.artifacts,
            baseline.as_ref(),
            opts.trace,
            opts.strict_trace,
        )?;
        obligations.extend(live.obligations);
        out.insert("artifacts".into(), Json::Obj(live.artifacts));
        out.insert("measurements".into(), Json::Obj(live.measurements));
        out.insert("oracles".into(), Json::Obj(live.oracles));
        if !live.completeness.is_empty() {
            out.insert("completeness".into(), Json::Obj(live.completeness));
        }
        if !live.races.is_empty() {
            out.insert("races".into(), Json::Obj(live.races));
        }
        if !live.singularities.is_empty() {
            out.insert("singularities".into(), Json::Obj(live.singularities));
        }
        if !live.traces.is_empty() {
            out.insert("traces".into(), Json::Obj(live.traces));
        }
        out.insert("implementation".into(), Json::Str("verified".into()));
    } else if !contract.traces.is_empty() {
        let (traces_json, trace_obs, trace_art) =
            contract.evaluate_traces(opts.trace, opts.strict_trace)?;
        obligations.extend(trace_obs);
        if let Some((k, v)) = trace_art {
            let mut arts = BTreeMap::new();
            arts.insert(k, v);
            out.insert("artifacts".into(), Json::Obj(arts));
        }
        out.insert("traces".into(), Json::Obj(traces_json));
        out.insert(
            "implementation".into(),
            Json::Str(
                if opts.trace.is_some() {
                    "verified"
                } else {
                    "unmeasured"
                }
                .into(),
            ),
        );
    } else {
        out.insert("implementation".into(), Json::Str("unmeasured".into()));
    }
    out.insert(
        "obligations".into(),
        Json::Arr(obligations.into_iter().map(Json::Str).collect()),
    );
    Ok(Json::Obj(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digest_of_verifies_content_hash_and_blocks_touch_spoofing() {
        let dir = std::env::temp_dir().join(format!(
            "law-digest-of-test-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).unwrap();
        let src_path = dir.join("src/app.ts");
        fs::write(&src_path, "export const x = 1;\n").unwrap();

        let src_digest = digest_file_set(&[src_path.clone()]).unwrap();
        let receipt_path = dir.join("metrics.json");
        fs::write(
            &receipt_path,
            format!(r#"{{"source_sha256": "{src_digest}", "tests_passed": 42}}"#),
        )
        .unwrap();

        let contract_v1 = dir.join("v1.law");
        fs::write(
            &contract_v1,
            r#"law DigestTest
abi contract
sources app = "src/**/*.ts"
json metrics = "metrics.json" digest_of app
ratchet tests_passed = metrics.tests_passed >= 40
reject tests_passed: metrics.tests_passed = 10
"#,
        )
        .unwrap();

        // 1. Valid SHA-256 passes
        verify(&contract_v1, Some(&dir), Some(&dir), None, false).unwrap();

        // 2. Modifying source breaks digest_of even if receipt is rewritten/touched newer
        fs::write(&src_path, "export const x = 2;\n").unwrap();
        fs::write(
            &receipt_path,
            format!(r#"{{"source_sha256": "{src_digest}", "tests_passed": 42}}"#),
        )
        .unwrap();
        let err = verify(&contract_v1, Some(&dir), Some(&dir), None, false).unwrap_err();
        assert!(
            err.to_string().contains("sha256 mismatch"),
            "expected sha256 mismatch, got: {err}"
        );

        // 3. Dropping digest_of in child contract fails --against monotonicity
        let contract_v2 = dir.join("v2.law");
        fs::write(
            &contract_v2,
            r#"law DigestTestV2
abi contract
sources app = "src/**/*.ts"
json metrics = "metrics.json"
ratchet tests_passed = metrics.tests_passed >= 40
reject tests_passed: metrics.tests_passed = 10
"#,
        )
        .unwrap();
        let mono_err = verify(&contract_v2, None, None, Some(&contract_v1), false).unwrap_err();
        assert!(
            mono_err.to_string().contains("dropped digest_of"),
            "expected dropped digest_of error, got: {mono_err}"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
