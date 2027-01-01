//! Deterministic, comment- and string-safe closed-world universe extractors for
//! Law v2.1 (`universe <name> = extract <kind> from <sources>`).
//!
//! Pure Rust, zero external crates, O(N) linear scan over `lexer::lex_structural`.
//! Produces a canonically sorted `BTreeMap<EntityKey, EntitySig>` and a
//! deterministic SHA-256 universe digest.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::lexer::{self, LangStyle, StructTokKind, StructToken};
use crate::pattern::Pattern;
use crate::sha256::sha256_hex;

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(universe extractor kind tag)
pub enum ExtractorKind {
    Files,
    ExportedSymbols,
    PatternMatches,
    RustStateMachines,
    TsStateMachines,
    SwiftStateMachines,
    SqlStatusMachines,
    AsyncRaces,
    BridgePairs,
    CssCascadeClobbers,
    CssBlanketImportant,
    CssInflatedMobileIcons,
}

impl ExtractorKind {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "files" => Some(Self::Files),
            "exported_symbols" => Some(Self::ExportedSymbols),
            "pattern_matches" => Some(Self::PatternMatches),
            "rust_state_machines" => Some(Self::RustStateMachines),
            "ts_state_machines" => Some(Self::TsStateMachines),
            "swift_state_machines" => Some(Self::SwiftStateMachines),
            "sql_status_machines" => Some(Self::SqlStatusMachines),
            "async_races" => Some(Self::AsyncRaces),
            "bridge_pairs" => Some(Self::BridgePairs),
            "css_cascade_clobbers" => Some(Self::CssCascadeClobbers),
            "css_blanket_important" => Some(Self::CssBlanketImportant),
            "css_inflated_mobile_icons" => Some(Self::CssInflatedMobileIcons),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Files => "files",
            Self::ExportedSymbols => "exported_symbols",
            Self::PatternMatches => "pattern_matches",
            Self::RustStateMachines => "rust_state_machines",
            Self::TsStateMachines => "ts_state_machines",
            Self::SwiftStateMachines => "swift_state_machines",
            Self::SqlStatusMachines => "sql_status_machines",
            Self::AsyncRaces => "async_races",
            Self::BridgePairs => "bridge_pairs",
            Self::CssCascadeClobbers => "css_cascade_clobbers",
            Self::CssBlanketImportant => "css_blanket_important",
            Self::CssInflatedMobileIcons => "css_inflated_mobile_icons",
        }
    }

    pub fn is_defect_extractor(self) -> bool {
        matches!(
            self,
            Self::CssCascadeClobbers | Self::CssBlanketImportant | Self::CssInflatedMobileIcons
        )
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct EntityKey {
    pub rel_path: String,
    pub symbol: String,
}

impl EntityKey {
    pub fn canonical_id(&self) -> String {
        if self.symbol == self.rel_path {
            self.rel_path.clone()
        } else if self
            .symbol
            .strip_prefix(&self.rel_path)
            .is_some_and(|rest| rest.starts_with(":L"))
        {
            self.symbol.clone()
        } else {
            format!("{}::{}", self.rel_path, self.symbol)
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct RaceMeta {
    pub race_kind: String, // "timer_fallback" | "unfenced_callback" | "uncancelled_effect"
    pub timeout_ms: Option<u64>,
    pub fenced: bool,
    pub cleanup: bool,
    pub cancel_hooks: Vec<String>,
    pub timer_expr: Option<String>,
    pub side_effects: Vec<String>,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct BridgeMeta {
    pub channel: String,
    pub has_emitter: bool,
    pub has_receiver: bool,
    pub emitters: Vec<String>,
    pub receivers: Vec<String>,
    pub js_timeout_ms: Option<u64>,
    pub has_native_fence: bool,
    pub native_async_op: bool,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct EntityMetrics {
    pub lines: usize,
    pub exports: usize,
    pub functions: usize,
    pub state_hooks: usize,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct EntitySig {
    pub kind: String,
    pub line: usize,
    pub variants: Vec<String>,
    pub race: Option<RaceMeta>,
    pub bridge: Option<BridgeMeta>,
    pub metrics: Option<EntityMetrics>,
}

impl EntitySig {
    pub fn simple(kind: impl Into<String>, line: usize, variants: Vec<String>) -> Self {
        Self {
            kind: kind.into(),
            line,
            variants,
            race: None,
            bridge: None,
            metrics: None,
        }
    }

    pub fn with_metrics(kind: impl Into<String>, line: usize, metrics: EntityMetrics) -> Self {
        Self {
            kind: kind.into(),
            line,
            variants: Vec::new(),
            race: None,
            bridge: None,
            metrics: Some(metrics),
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct ExtractedUniverse {
    pub name: String,
    pub kind: ExtractorKind,
    pub entities: BTreeMap<EntityKey, EntitySig>,
    pub digest: String,
}

impl ExtractedUniverse {
    pub fn from_entities(
        name: String,
        kind: ExtractorKind,
        entities: BTreeMap<EntityKey, EntitySig>,
    ) -> Self {
        let digest = compute_universe_digest(kind, &entities);
        Self {
            name,
            kind,
            entities,
            digest,
        }
    }
}

pub fn compute_universe_digest(
    kind: ExtractorKind,
    entities: &BTreeMap<EntityKey, EntitySig>,
) -> String {
    let mut lines = Vec::with_capacity(entities.len() + 1);
    lines.push(format!("extractor:{}", kind.as_str()));
    for (k, sig) in entities {
        let mut line = format!(
            "{}|{}|{}|{}",
            k.rel_path,
            k.symbol,
            sig.kind,
            sig.variants.join(",")
        );
        if let Some(r) = &sig.race {
            let ms = r
                .timeout_ms
                .map(|v| v.to_string())
                .unwrap_or_else(|| "none".into());
            line.push_str(&format!(
                "|race:{}|ms:{}|fenced:{}|cleanup:{}|hooks:{}",
                r.race_kind,
                ms,
                r.fenced,
                r.cleanup,
                r.cancel_hooks.join(",")
            ));
        }
        if let Some(b) = &sig.bridge {
            let ms = b
                .js_timeout_ms
                .map(|v| v.to_string())
                .unwrap_or_else(|| "none".into());
            line.push_str(&format!(
                "|bridge:{}|emit:{}|recv:{}|js_ms:{}|fence:{}|async:{}",
                b.channel, b.has_emitter, b.has_receiver, ms, b.has_native_fence, b.native_async_op
            ));
        }
        if let Some(m) = &sig.metrics {
            line.push_str(&format!(
                "|metrics:L{}E{}F{}H{}",
                m.lines, m.exports, m.functions, m.state_hooks
            ));
        }
        lines.push(line);
    }
    sha256_hex(lines.join("\n").as_bytes())
}

pub fn normalize_rel_path(path: &Path, root: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    rel.to_string_lossy().replace('\\', "/")
}

/// Extended universe extractor supporting `matching "<regex>"` and optional empty-allowed
/// semantics (used when a `singularity` rule explicitly enforces `max_count 0`).
pub fn extract_universe_with_options(
    name: &str,
    kind: ExtractorKind,
    pattern: Option<&Pattern>,
    allow_empty: bool,
    files: &[PathBuf],
    source_bytes: &BTreeMap<PathBuf, Vec<u8>>,
    root: &Path,
) -> Result<ExtractedUniverse, String> {
    let mut entities: BTreeMap<EntityKey, EntitySig> = BTreeMap::new();

    if kind == ExtractorKind::AsyncRaces {
        extract_async_races_universe(name, files, source_bytes, root, &mut entities)?;
    } else if kind == ExtractorKind::BridgePairs {
        extract_bridge_pairs_universe(name, files, source_bytes, root, &mut entities)?;
    } else if kind == ExtractorKind::CssCascadeClobbers {
        crate::css_ui::extract_css_cascade_clobbers_universe(
            name,
            files,
            source_bytes,
            root,
            &mut entities,
        )?;
    } else if kind == ExtractorKind::CssBlanketImportant {
        crate::css_ui::extract_css_blanket_important_universe(
            name,
            files,
            source_bytes,
            root,
            &mut entities,
        )?;
    } else if kind == ExtractorKind::CssInflatedMobileIcons {
        crate::css_ui::extract_css_inflated_mobile_icons_universe(
            name,
            files,
            source_bytes,
            root,
            &mut entities,
        )?;
    } else {
        for path in files {
            let rel = normalize_rel_path(path, root);
            let bytes = source_bytes.get(path).ok_or_else(|| {
                format!("universe {name}: missing cached source {}", path.display())
            })?;
            let text = std::str::from_utf8(bytes).map_err(|e| {
                format!("universe {name}: invalid UTF-8 in {}: {e}", path.display())
            })?;

            match kind {
                ExtractorKind::AsyncRaces
                | ExtractorKind::BridgePairs
                | ExtractorKind::CssCascadeClobbers
                | ExtractorKind::CssBlanketImportant
                | ExtractorKind::CssInflatedMobileIcons => unreachable!(),
                ExtractorKind::Files => {
                    let metrics = compute_file_metrics(path, text);
                    entities.insert(
                        EntityKey {
                            rel_path: rel.clone(),
                            symbol: rel,
                        },
                        EntitySig::with_metrics("file", 1, metrics),
                    );
                }
                ExtractorKind::ExportedSymbols => {
                    extract_exported_symbols_file(&rel, path, text, pattern, &mut entities);
                }
                ExtractorKind::PatternMatches => {
                    let pat = pattern.ok_or_else(|| {
                        format!(
                            "universe {name} (pattern_matches): requires `matching \"<pattern>\"`"
                        )
                    })?;
                    extract_pattern_matches_file(&rel, path, text, pat, &mut entities);
                }
                ExtractorKind::RustStateMachines => extract_rust_file(&rel, text, &mut entities),
                ExtractorKind::TsStateMachines => extract_ts_file(&rel, text, &mut entities),
                ExtractorKind::SwiftStateMachines => extract_swift_file(&rel, text, &mut entities),
                ExtractorKind::SqlStatusMachines => {
                    extract_sql_file(&rel, path, text, &mut entities)
                }
            }
        }
    }

    if entities.is_empty() && !allow_empty {
        return Err(format!(
            "universe {name} ({}): extracted 0 entities from {} file(s) (vacuous universe rejected)",
            kind.as_str(),
            files.len()
        ));
    }

    Ok(ExtractedUniverse::from_entities(
        name.to_string(),
        kind,
        entities,
    ))
}

// ---------------------------------------------------------------------------
// Token navigation helpers
// ---------------------------------------------------------------------------

fn is_ident<'a>(toks: &'a [StructToken<'a>], idx: usize, kw: &str) -> bool {
    matches!(toks.get(idx).map(|t| &t.kind), Some(StructTokKind::Ident(s)) if *s == kw)
}

fn as_ident<'a>(toks: &'a [StructToken<'a>], idx: usize) -> Option<&'a str> {
    match toks.get(idx).map(|t| &t.kind) {
        Some(StructTokKind::Ident(s)) => Some(*s),
        _ => None,
    }
}

fn is_punct(toks: &[StructToken<'_>], idx: usize, ch: u8) -> bool {
    matches!(toks.get(idx).map(|t| &t.kind), Some(StructTokKind::Punct(p)) if *p == ch)
}

/// Given `idx` pointing at an opening delimiter (`open`), returns the index
/// immediately AFTER its matching closing delimiter (`close`), or `toks.len()`.
fn skip_balanced(toks: &[StructToken<'_>], idx: usize, open: u8, close: u8) -> usize {
    if !is_punct(toks, idx, open) {
        return idx;
    }
    let mut depth = 0usize;
    let mut i = idx;
    while i < toks.len() {
        if is_punct(toks, i, open) {
            depth += 1;
        } else if is_punct(toks, i, close) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return i + 1;
            }
        }
        i += 1;
    }
    toks.len()
}

/// Skip balanced `< ... >` generic parameters if present at `idx`.
fn skip_generics(toks: &[StructToken<'_>], idx: usize) -> usize {
    if !is_punct(toks, idx, b'<') {
        return idx;
    }
    let mut depth = 0usize;
    let mut i = idx;
    while i < toks.len() {
        if is_punct(toks, i, b'<') {
            depth += 1;
        } else if is_punct(toks, i, b'>') {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return i + 1;
            }
        } else if is_punct(toks, i, b'{') || is_punct(toks, i, b';') {
            // Abort if this wasn't a generic list
            return idx;
        }
        i += 1;
    }
    idx
}

// ---------------------------------------------------------------------------
// 1. Rust state-machine extractor
// ---------------------------------------------------------------------------

fn is_rust_interior_mut_type(ident: &str) -> bool {
    matches!(
        ident,
        "Mutex"
            | "RwLock"
            | "RefCell"
            | "Cell"
            | "AtomicBool"
            | "AtomicUsize"
            | "AtomicIsize"
            | "AtomicU8"
            | "AtomicU16"
            | "AtomicU32"
            | "AtomicU64"
            | "AtomicI8"
            | "AtomicI16"
            | "AtomicI32"
            | "AtomicI64"
    )
}

fn is_cfg_test_attr(toks: &[StructToken<'_>], idx: usize) -> Option<usize> {
    if !is_punct(toks, idx, b'#') {
        return None;
    }
    let bracket = if is_punct(toks, idx + 1, b'!') {
        idx + 2
    } else {
        idx + 1
    };
    if !is_punct(toks, bracket, b'[') {
        return None;
    }
    let end = skip_balanced(toks, bracket, b'[', b']');
    // Check if `cfg` `(` ... `test` ... `)` appears inside the attribute
    let mut k = bracket + 1;
    while k + 2 < end {
        if is_ident(toks, k, "cfg") && is_punct(toks, k + 1, b'(') {
            let p_end = skip_balanced(toks, k + 1, b'(', b')');
            for j in (k + 2)..p_end.min(end) {
                if is_ident(toks, j, "test") {
                    return Some(end);
                }
            }
        }
        k += 1;
    }
    None
}

fn skip_rust_item(toks: &[StructToken<'_>], mut i: usize) -> usize {
    // Skip any stacked attributes on the item
    while is_punct(toks, i, b'#') && is_punct(toks, i + 1, b'[') {
        i = skip_balanced(toks, i + 1, b'[', b']');
    }
    while i < toks.len() {
        if is_punct(toks, i, b'{') {
            return skip_balanced(toks, i, b'{', b'}');
        }
        if is_punct(toks, i, b';') {
            return i + 1;
        }
        i += 1;
    }
    toks.len()
}

fn extract_rust_enum_variants(toks: &[StructToken<'_>], open_brace: usize) -> (Vec<String>, usize) {
    let close_after = skip_balanced(toks, open_brace, b'{', b'}');
    let body_end = close_after.saturating_sub(1);
    let mut variants = Vec::new();
    let mut seen = BTreeSet::new();
    let mut i = open_brace + 1;

    while i < body_end {
        // Skip attributes `#[...]`
        while i < body_end && is_punct(toks, i, b'#') && is_punct(toks, i + 1, b'[') {
            i = skip_balanced(toks, i + 1, b'[', b']');
        }
        if i >= body_end {
            break;
        }
        if let Some(vname) = as_ident(toks, i) {
            if seen.insert(vname.to_string()) {
                variants.push(vname.to_string());
            }
            i += 1;
            // Skip tuple/struct payload and discriminant up to top-level `,` or end of enum
            while i < body_end && !is_punct(toks, i, b',') {
                if is_punct(toks, i, b'(') {
                    i = skip_balanced(toks, i, b'(', b')');
                } else if is_punct(toks, i, b'{') {
                    i = skip_balanced(toks, i, b'{', b'}');
                } else if is_punct(toks, i, b'[') {
                    i = skip_balanced(toks, i, b'[', b']');
                } else {
                    i += 1;
                }
            }
            if i < body_end && is_punct(toks, i, b',') {
                i += 1;
            }
        } else {
            i += 1;
        }
    }

    (variants, close_after)
}

fn impl_block_has_mut_self(
    toks: &[StructToken<'_>],
    open_brace: usize,
    close_after: usize,
) -> bool {
    let body_end = close_after.saturating_sub(1);
    let mut i = open_brace + 1;
    let mut depth = 0usize;
    while i < body_end {
        if is_punct(toks, i, b'{') {
            depth += 1;
            i += 1;
            continue;
        }
        if is_punct(toks, i, b'}') {
            depth = depth.saturating_sub(1);
            i += 1;
            continue;
        }
        if depth == 0 && is_ident(toks, i, "fn") {
            let mut k = i + 1;
            while k < body_end
                && !is_punct(toks, k, b'(')
                && !is_punct(toks, k, b'{')
                && !is_punct(toks, k, b';')
            {
                k += 1;
            }
            if is_punct(toks, k, b'(') {
                let p_end = skip_balanced(toks, k, b'(', b')');
                // Look for `& mut self` inside parameter list
                for j in (k + 1)..p_end.min(body_end) {
                    if is_punct(toks, j, b'&')
                        && is_ident(toks, j + 1, "mut")
                        && is_ident(toks, j + 2, "self")
                    {
                        return true;
                    }
                }
                i = p_end;
                continue;
            }
        }
        i += 1;
    }
    false
}

pub fn extract_rust_file(rel: &str, src: &str, out: &mut BTreeMap<EntityKey, EntitySig>) {
    let toks = lexer::lex_structural(src, LangStyle::RustSwift);
    let n = toks.len();

    // Candidate structs: name -> (line, has_interior_mut)
    let mut structs: BTreeMap<String, (usize, bool)> = BTreeMap::new();
    let mut mut_self_types: BTreeSet<String> = BTreeSet::new();

    let mut i = 0usize;
    while i < n {
        if let Some(after_attr) = is_cfg_test_attr(&toks, i) {
            i = skip_rust_item(&toks, after_attr);
            continue;
        }

        // `enum <Name> [<...>] [where ...] { ... }`
        if is_ident(&toks, i, "enum") {
            if let Some(name) = as_ident(&toks, i + 1) {
                let line = toks[i].line;
                let mut k = skip_generics(&toks, i + 2);
                // Optional `where ...` clause before `{`
                while k < n && !is_punct(&toks, k, b'{') && !is_punct(&toks, k, b';') {
                    k += 1;
                }
                if is_punct(&toks, k, b'{') {
                    let (variants, next_i) = extract_rust_enum_variants(&toks, k);
                    if variants.len() >= 2 {
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: name.to_string(),
                            },
                            EntitySig::simple("rust_enum", line, variants),
                        );
                    }
                    i = next_i;
                    continue;
                }
            }
        }

        // `struct <Name> ...`
        if is_ident(&toks, i, "struct") {
            if let Some(name) = as_ident(&toks, i + 1) {
                let line = toks[i].line;
                let mut k = skip_generics(&toks, i + 2);
                while k < n
                    && !is_punct(&toks, k, b'{')
                    && !is_punct(&toks, k, b'(')
                    && !is_punct(&toks, k, b';')
                {
                    k += 1;
                }
                let mut has_interior_mut = false;
                let next_i = if is_punct(&toks, k, b'{') {
                    let end = skip_balanced(&toks, k, b'{', b'}');
                    for j in (k + 1)..end.saturating_sub(1) {
                        if let Some(id) = as_ident(&toks, j) {
                            if is_rust_interior_mut_type(id) {
                                has_interior_mut = true;
                                break;
                            }
                        }
                    }
                    end
                } else if is_punct(&toks, k, b'(') {
                    let end = skip_balanced(&toks, k, b'(', b')');
                    for j in (k + 1)..end.saturating_sub(1) {
                        if let Some(id) = as_ident(&toks, j) {
                            if is_rust_interior_mut_type(id) {
                                has_interior_mut = true;
                                break;
                            }
                        }
                    }
                    end
                } else {
                    k + 1
                };
                structs
                    .entry(name.to_string())
                    .and_modify(|e| e.1 |= has_interior_mut)
                    .or_insert((line, has_interior_mut));
                i = next_i;
                continue;
            }
        }

        // `impl [<...>] [Trait for] <TypeName> [<...>] [where ...] { ... }`
        if is_ident(&toks, i, "impl") {
            let mut k = skip_generics(&toks, i + 1);
            let mut target_type: Option<&str> = None;
            let mut saw_for = false;
            while k < n && !is_punct(&toks, k, b'{') && !is_punct(&toks, k, b';') {
                if is_ident(&toks, k, "where") {
                    while k < n && !is_punct(&toks, k, b'{') && !is_punct(&toks, k, b';') {
                        k += 1;
                    }
                    break;
                }
                if is_ident(&toks, k, "for") {
                    saw_for = true;
                    target_type = None;
                    k += 1;
                    continue;
                }
                if is_punct(&toks, k, b'<') {
                    let after = skip_generics(&toks, k);
                    if after > k {
                        k = after;
                        continue;
                    }
                }
                if let Some(id) = as_ident(&toks, k) {
                    if !saw_for || target_type.is_none() {
                        target_type = Some(id);
                    }
                }
                k += 1;
            }
            if is_punct(&toks, k, b'{') {
                let end = skip_balanced(&toks, k, b'{', b'}');
                if let Some(ty) = target_type {
                    if impl_block_has_mut_self(&toks, k, end) {
                        mut_self_types.insert(ty.to_string());
                    }
                }
                i = end;
                continue;
            }
        }

        i += 1;
    }

    for (name, (line, has_interior_mut)) in structs {
        if has_interior_mut || mut_self_types.contains(&name) {
            out.insert(
                EntityKey {
                    rel_path: rel.to_string(),
                    symbol: name,
                },
                EntitySig::simple("rust_stateful_struct", line, Vec::new()),
            );
        }
    }
}

// ---------------------------------------------------------------------------
// 2. TypeScript / TSX state-machine extractor
// ---------------------------------------------------------------------------

fn extract_ts_enum_variants(toks: &[StructToken<'_>], open_brace: usize) -> (Vec<String>, usize) {
    let close_after = skip_balanced(toks, open_brace, b'{', b'}');
    let body_end = close_after.saturating_sub(1);
    let mut variants = Vec::new();
    let mut seen = BTreeSet::new();
    let mut i = open_brace + 1;

    while i < body_end {
        if let Some(vname) = as_ident(toks, i) {
            if seen.insert(vname.to_string()) {
                variants.push(vname.to_string());
            }
            i += 1;
            while i < body_end && !is_punct(toks, i, b',') {
                if is_punct(toks, i, b'(') {
                    i = skip_balanced(toks, i, b'(', b')');
                } else if is_punct(toks, i, b'{') {
                    i = skip_balanced(toks, i, b'{', b'}');
                } else {
                    i += 1;
                }
            }
            if i < body_end && is_punct(toks, i, b',') {
                i += 1;
            }
        } else {
            i += 1;
        }
    }

    (variants, close_after)
}

pub fn extract_ts_file(rel: &str, src: &str, out: &mut BTreeMap<EntityKey, EntitySig>) {
    let toks = lexer::lex_structural(src, LangStyle::CStyle);
    let n = toks.len();
    let mut i = 0usize;

    // Track enclosing function/component names by brace depth for hooks
    let mut scope_stack: Vec<(usize, String, usize, Vec<String>)> = Vec::new();
    let mut brace_depth = 0usize;

    while i < n {
        // Track function declarations (`function Foo(...) {`)
        if is_ident(&toks, i, "function") {
            if let Some(fname) = as_ident(&toks, i + 1) {
                let mut k = i + 2;
                while k < n && !is_punct(&toks, k, b'{') && !is_punct(&toks, k, b';') {
                    k += 1;
                }
                if is_punct(&toks, k, b'{') {
                    scope_stack.push((
                        brace_depth + 1,
                        fname.to_string(),
                        toks[i].line,
                        Vec::new(),
                    ));
                }
            }
        }

        // Track arrow component/function (`const Foo = (...) => {`)
        if matches!(as_ident(&toks, i), Some("const" | "let")) {
            if let Some(cname) = as_ident(&toks, i + 1) {
                if is_punct(&toks, i + 2, b'=') {
                    // Check if `useState` or `useReducer` is on RHS or if arrow function `{`
                    // Look ahead on same declaration for `(` ... `)` `=` `>` `{`
                    let mut k = i + 3;
                    let mut limit = 0;
                    while k < n && limit < 32 && !is_punct(&toks, k, b';') {
                        if is_punct(&toks, k, b'=')
                            && is_punct(&toks, k + 1, b'>')
                            && is_punct(&toks, k + 2, b'{')
                        {
                            scope_stack.push((
                                brace_depth + 1,
                                cname.to_string(),
                                toks[i].line,
                                Vec::new(),
                            ));
                            break;
                        }
                        k += 1;
                        limit += 1;
                    }
                }
            }
        }

        if is_punct(&toks, i, b'{') {
            brace_depth += 1;
            i += 1;
            continue;
        }
        if is_punct(&toks, i, b'}') {
            while let Some((d, _, _, _)) = scope_stack.last() {
                if *d == brace_depth {
                    let (_, scope_name, scope_line, bool_hooks) = scope_stack.pop().unwrap();
                    if bool_hooks.len() >= 5 {
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: format!("{scope_name}::coupled_booleans"),
                            },
                            EntitySig::simple("ts_coupled_booleans", scope_line, bool_hooks),
                        );
                    }
                } else {
                    break;
                }
            }
            brace_depth = brace_depth.saturating_sub(1);
            i += 1;
            continue;
        }

        // 1. `enum <Name> { A, B, ... }`
        if is_ident(&toks, i, "enum") {
            if let Some(name) = as_ident(&toks, i + 1) {
                if is_punct(&toks, i + 2, b'{') {
                    let line = toks[i].line;
                    let (variants, next_i) = extract_ts_enum_variants(&toks, i + 2);
                    if variants.len() >= 2 {
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: name.to_string(),
                            },
                            EntitySig::simple("ts_enum", line, variants),
                        );
                    }
                    i = next_i;
                    continue;
                }
            }
        }

        // 2. `type <Name> = [|] "a" | "b" | ...`
        if is_ident(&toks, i, "type") {
            if let Some(name) = as_ident(&toks, i + 1) {
                let line = toks[i].line;
                let k = skip_generics(&toks, i + 2);
                if is_punct(&toks, k, b'=') {
                    let mut p = k + 1;
                    if is_punct(&toks, p, b'|') {
                        p += 1;
                    }
                    let mut variants = Vec::new();
                    let mut seen = BTreeSet::new();
                    let mut ok = true;
                    loop {
                        match toks.get(p).map(|t| &t.kind) {
                            Some(StructTokKind::Str(s)) => {
                                let v = s.to_string();
                                if !v.is_empty() && seen.insert(v.clone()) {
                                    variants.push(v);
                                }
                                p += 1;
                            }
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                        if is_punct(&toks, p, b'|') {
                            p += 1;
                        } else {
                            break;
                        }
                    }
                    // Ensure the type alias didn't continue into an intersection or complex type
                    let clean_end = p >= n
                        || is_punct(&toks, p, b';')
                        || toks[p].line > toks[p.saturating_sub(1)].line;
                    if ok && clean_end && variants.len() >= 2 {
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: name.to_string(),
                            },
                            EntitySig::simple("ts_string_union", line, variants),
                        );
                        i = p;
                        continue;
                    }
                }
            }
        }

        // 3. `const [varName, setter] = [React.]useState...` / `useReducer...`
        if matches!(as_ident(&toks, i), Some("const" | "let")) && is_punct(&toks, i + 1, b'[') {
            if let Some(var_name) = as_ident(&toks, i + 2) {
                let close_sq = skip_balanced(&toks, i + 1, b'[', b']');
                if is_punct(&toks, close_sq, b'=') {
                    let mut rhs = close_sq + 1;
                    if is_ident(&toks, rhs, "React") && is_punct(&toks, rhs + 1, b'.') {
                        rhs += 2;
                    }
                    if is_ident(&toks, rhs, "useState") {
                        let line = toks[i].line;
                        let mut k = rhs + 1;
                        let mut is_bool_state = false;
                        // Check generic `<...>`
                        if is_punct(&toks, k, b'<') {
                            let gen_end = skip_balanced(&toks, k, b'<', b'>');
                            if gen_end > k + 2 {
                                // Check for `<boolean>`
                                if gen_end == k + 3 && is_ident(&toks, k + 1, "boolean") {
                                    is_bool_state = true;
                                } else {
                                    // Check for string-literal union inside `< "a" | "b" >`
                                    let mut variants = Vec::new();
                                    let mut seen = BTreeSet::new();
                                    let mut all_str = true;
                                    let mut p = k + 1;
                                    if is_punct(&toks, p, b'|') {
                                        p += 1;
                                    }
                                    while p < gen_end - 1 {
                                        match toks.get(p).map(|t| &t.kind) {
                                            Some(StructTokKind::Str(s)) => {
                                                let v = s.to_string();
                                                if !v.is_empty() && seen.insert(v.clone()) {
                                                    variants.push(v);
                                                }
                                                p += 1;
                                                if p < gen_end - 1 {
                                                    if is_punct(&toks, p, b'|') {
                                                        p += 1;
                                                    } else {
                                                        all_str = false;
                                                        break;
                                                    }
                                                }
                                            }
                                            _ => {
                                                all_str = false;
                                                break;
                                            }
                                        }
                                    }
                                    if all_str && variants.len() >= 2 {
                                        let sym = match scope_stack.last() {
                                            Some((_, sc, _, _)) => format!("{sc}.{var_name}"),
                                            None => var_name.to_string(),
                                        };
                                        out.insert(
                                            EntityKey {
                                                rel_path: rel.to_string(),
                                                symbol: sym,
                                            },
                                            EntitySig::simple("ts_use_state_union", line, variants),
                                        );
                                    }
                                }
                            }
                            k = gen_end;
                        }
                        if is_punct(&toks, k, b'(')
                            && matches!(as_ident(&toks, k + 1), Some("true" | "false"))
                            && is_punct(&toks, k + 2, b')')
                        {
                            is_bool_state = true;
                        }
                        if is_bool_state {
                            if let Some((_, _, _, hooks)) = scope_stack.last_mut() {
                                hooks.push(var_name.to_string());
                            }
                        }
                    } else if is_ident(&toks, rhs, "useReducer") {
                        let line = toks[i].line;
                        let sym = match scope_stack.last() {
                            Some((_, sc, _, _)) => format!("{sc}.{var_name}"),
                            None => var_name.to_string(),
                        };
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: sym,
                            },
                            EntitySig::simple("ts_use_reducer", line, Vec::new()),
                        );
                    }
                }
            }
        }

        i += 1;
    }
}

// ---------------------------------------------------------------------------
// 3. Swift state-machine extractor
// ---------------------------------------------------------------------------

fn is_swift_decl_keyword(id: &str) -> bool {
    matches!(
        id,
        "case"
            | "func"
            | "var"
            | "let"
            | "init"
            | "deinit"
            | "static"
            | "class"
            | "struct"
            | "enum"
            | "actor"
            | "public"
            | "private"
            | "internal"
            | "fileprivate"
            | "open"
            | "typealias"
            | "subscript"
            | "mutating"
            | "nonmutating"
            | "override"
            | "indirect"
    )
}

fn extract_swift_enum_cases(toks: &[StructToken<'_>], open_brace: usize) -> (Vec<String>, usize) {
    let close_after = skip_balanced(toks, open_brace, b'{', b'}');
    let body_end = close_after.saturating_sub(1);
    let mut cases = Vec::new();
    let mut seen = BTreeSet::new();
    let mut i = open_brace + 1;

    while i < body_end {
        if is_punct(toks, i, b'{') {
            i = skip_balanced(toks, i, b'{', b'}');
            continue;
        }
        if is_ident(toks, i, "case") {
            i += 1;
            while let Some(cname) = as_ident(toks, i) {
                if is_swift_decl_keyword(cname) {
                    break;
                }
                if seen.insert(cname.to_string()) {
                    cases.push(cname.to_string());
                }
                i += 1;
                // Optional associated value `(...)`
                if i < body_end && is_punct(toks, i, b'(') {
                    i = skip_balanced(toks, i, b'(', b')');
                }
                // Optional raw value `= <literal>`
                if i < body_end && is_punct(toks, i, b'=') {
                    i += 2;
                }
                if i < body_end && is_punct(toks, i, b',') {
                    i += 1;
                    continue;
                }
                break;
            }
            continue;
        }
        i += 1;
    }

    (cases, close_after)
}

pub fn extract_swift_file(rel: &str, src: &str, out: &mut BTreeMap<EntityKey, EntitySig>) {
    let toks = lexer::lex_structural(src, LangStyle::RustSwift);
    let n = toks.len();
    let mut i = 0usize;

    while i < n {
        if is_ident(&toks, i, "enum") {
            if let Some(name) = as_ident(&toks, i + 1) {
                let line = toks[i].line;
                let mut k = i + 2;
                while k < n && !is_punct(&toks, k, b'{') && !is_punct(&toks, k, b';') {
                    k += 1;
                }
                if is_punct(&toks, k, b'{') {
                    let (cases, next_i) = extract_swift_enum_cases(&toks, k);
                    if cases.len() >= 2 {
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: name.to_string(),
                            },
                            EntitySig::simple("swift_enum", line, cases),
                        );
                    }
                    i = next_i;
                    continue;
                }
            }
        }

        if matches!(as_ident(&toks, i), Some("actor" | "struct" | "class")) {
            let decl_kw = as_ident(&toks, i).unwrap();
            if let Some(name) = as_ident(&toks, i + 1) {
                let line = toks[i].line;
                let mut k = i + 2;
                while k < n && !is_punct(&toks, k, b'{') && !is_punct(&toks, k, b';') {
                    k += 1;
                }
                if is_punct(&toks, k, b'{') {
                    let end = skip_balanced(&toks, k, b'{', b'}');
                    let body_end = end.saturating_sub(1);
                    let mut mutating_funcs = 0usize;
                    let mut has_published_var = false;
                    let mut has_var = false;
                    let mut j = k + 1;
                    let mut inner_depth = 0usize;
                    while j < body_end {
                        if is_punct(&toks, j, b'{') {
                            inner_depth += 1;
                        } else if is_punct(&toks, j, b'}') {
                            inner_depth = inner_depth.saturating_sub(1);
                        } else if inner_depth == 0 {
                            if is_ident(&toks, j, "mutating") && is_ident(&toks, j + 1, "func") {
                                mutating_funcs += 1;
                            } else if is_punct(&toks, j, b'@')
                                && is_ident(&toks, j + 1, "Published")
                            {
                                has_published_var = true;
                            } else if is_ident(&toks, j, "var") {
                                has_var = true;
                            }
                        }
                        j += 1;
                    }
                    if (decl_kw == "actor" && has_var) || mutating_funcs >= 2 || has_published_var {
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: name.to_string(),
                            },
                            EntitySig::simple("swift_stateful_type", line, Vec::new()),
                        );
                    }
                    i = end;
                    continue;
                }
            }
        }

        i += 1;
    }
}

// ---------------------------------------------------------------------------
// 4. SQL status-machine extractor (standalone .sql + embedded SQL strings)
// ---------------------------------------------------------------------------

fn is_status_column_name(col: &str) -> bool {
    let lower = col.to_ascii_lowercase();
    lower == "status"
        || lower == "state"
        || lower == "phase"
        || lower == "stage"
        || lower == "mode"
        || lower == "lifecycle"
        || lower.ends_with("_status")
        || lower.ends_with("_state")
        || lower.ends_with("_phase")
        || lower.ends_with("_stage")
        || lower.ends_with("_mode")
}

fn scan_sql_fragment(
    rel: &str,
    base_line: usize,
    sql: &str,
    out: &mut BTreeMap<EntityKey, EntitySig>,
    update_vals: &mut BTreeMap<String, (usize, BTreeSet<String>)>,
) {
    let toks = lexer::lex_structural(sql, LangStyle::SqlLean);
    let n = toks.len();
    let mut i = 0usize;

    while i < n {
        let Some(word) = as_ident(&toks, i) else {
            i += 1;
            continue;
        };

        // 1. `CREATE TYPE <name> AS ENUM ('a', 'b', ...)`
        if word.eq_ignore_ascii_case("CREATE")
            && as_ident(&toks, i + 1).is_some_and(|w| w.eq_ignore_ascii_case("TYPE"))
        {
            if let Some(type_name) = as_ident(&toks, i + 2) {
                if as_ident(&toks, i + 3).is_some_and(|w| w.eq_ignore_ascii_case("AS"))
                    && as_ident(&toks, i + 4).is_some_and(|w| w.eq_ignore_ascii_case("ENUM"))
                    && is_punct(&toks, i + 5, b'(')
                {
                    let end = skip_balanced(&toks, i + 5, b'(', b')');
                    let mut variants = Vec::new();
                    let mut seen = BTreeSet::new();
                    for tok in &toks[(i + 6)..end.saturating_sub(1)] {
                        if let StructTokKind::Str(s) = &tok.kind {
                            let v = s.to_string();
                            if !v.is_empty() && seen.insert(v.clone()) {
                                variants.push(v);
                            }
                        }
                    }
                    if variants.len() >= 2 {
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: type_name.to_string(),
                            },
                            EntitySig::simple(
                                "sql_type_enum",
                                base_line + toks[i].line - 1,
                                variants,
                            ),
                        );
                    }
                    i = end;
                    continue;
                }
            }
        }

        // 2. `CHECK ( <col> IN ('a', 'b', ...) )`
        if word.eq_ignore_ascii_case("CHECK") && is_punct(&toks, i + 1, b'(') {
            let chk_end = skip_balanced(&toks, i + 1, b'(', b')');
            let mut k = i + 2;
            while k + 2 < chk_end {
                if let Some(col) = as_ident(&toks, k) {
                    if as_ident(&toks, k + 1).is_some_and(|w| w.eq_ignore_ascii_case("IN"))
                        && is_punct(&toks, k + 2, b'(')
                    {
                        let in_end = skip_balanced(&toks, k + 2, b'(', b')');
                        let mut variants = Vec::new();
                        let mut seen = BTreeSet::new();
                        for tok in &toks[(k + 3)..in_end.saturating_sub(1)] {
                            if let StructTokKind::Str(s) = &tok.kind {
                                let v = s.to_string();
                                if !v.is_empty() && seen.insert(v.clone()) {
                                    variants.push(v);
                                }
                            }
                        }
                        if variants.len() >= 2 && is_status_column_name(col) {
                            out.insert(
                                EntityKey {
                                    rel_path: rel.to_string(),
                                    symbol: format!("sql_check.{col}"),
                                },
                                EntitySig::simple(
                                    "sql_check_enum",
                                    base_line + toks[i].line - 1,
                                    variants,
                                ),
                            );
                        }
                        k = in_end;
                        continue;
                    }
                }
                k += 1;
            }
            i = chk_end;
            continue;
        }

        // 3. `UPDATE <table> SET <status_col> = '<val>'`
        if word.eq_ignore_ascii_case("UPDATE") {
            if let Some(table) = as_ident(&toks, i + 1) {
                if as_ident(&toks, i + 2).is_some_and(|w| w.eq_ignore_ascii_case("SET")) {
                    let mut k = i + 3;
                    while k + 2 < n
                        && !is_punct(&toks, k, b';')
                        && !as_ident(&toks, k).is_some_and(|w| w.eq_ignore_ascii_case("WHERE"))
                    {
                        if let Some(col) = as_ident(&toks, k) {
                            if is_status_column_name(col) && is_punct(&toks, k + 1, b'=') {
                                if let StructTokKind::Str(val) = &toks[k + 2].kind {
                                    if !val.is_empty() {
                                        let key = format!("{table}.{col}");
                                        let entry = update_vals.entry(key).or_insert_with(|| {
                                            (base_line + toks[i].line - 1, BTreeSet::new())
                                        });
                                        entry.1.insert(val.to_string());
                                    }
                                    k += 3;
                                    continue;
                                }
                            }
                        }
                        k += 1;
                    }
                }
            }
        }

        i += 1;
    }
}

pub fn extract_sql_file(
    rel: &str,
    path: &Path,
    src: &str,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) {
    let mut update_vals: BTreeMap<String, (usize, BTreeSet<String>)> = BTreeMap::new();
    let style = LangStyle::from_path(path);
    if style == LangStyle::SqlLean {
        scan_sql_fragment(rel, 1, src, out, &mut update_vals);
    } else {
        // Scan string/template literals inside host code (comments stripped!)
        let host_toks = lexer::lex_structural(src, style);
        for tok in host_toks {
            if let StructTokKind::Str(s) = tok.kind {
                let upper = s.to_ascii_uppercase();
                if upper.contains("CHECK")
                    || upper.contains("CREATE TYPE")
                    || upper.contains("UPDATE ")
                {
                    scan_sql_fragment(rel, tok.line, &s, out, &mut update_vals);
                }
            }
        }
    }

    for (sym, (line, vals)) in update_vals {
        if vals.len() >= 2 {
            out.insert(
                EntityKey {
                    rel_path: rel.to_string(),
                    symbol: sym,
                },
                EntitySig::simple("sql_status_transitions", line, vals.into_iter().collect()),
            );
        }
    }
}

// ---------------------------------------------------------------------------
// 5. Async race-condition extractor (`extract async_races`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(source file language tag for race/bridge extraction)
enum FileLang {
    JsTs,
    Swift,
    Rust,
}

fn detect_file_lang(rel: &str) -> Option<FileLang> {
    let lower = rel.to_ascii_lowercase();
    if lower.ends_with(".ts")
        || lower.ends_with(".tsx")
        || lower.ends_with(".js")
        || lower.ends_with(".mjs")
    {
        Some(FileLang::JsTs)
    } else if lower.ends_with(".swift") {
        Some(FileLang::Swift)
    } else if lower.ends_with(".rs") {
        Some(FileLang::Rust)
    } else {
        None
    }
}

fn parse_num_f64(raw: &str) -> Option<f64> {
    let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
    let v = cleaned.parse::<f64>().ok()?;
    if v.is_finite() && v >= 0.0 {
        Some(v)
    } else {
        None
    }
}

fn as_num<'a>(toks: &'a [StructToken<'a>], idx: usize) -> Option<&'a str> {
    match toks.get(idx).map(|t| &t.kind) {
        Some(StructTokKind::Num(s)) => Some(*s),
        _ => None,
    }
}

fn as_str<'a>(toks: &'a [StructToken<'a>], idx: usize) -> Option<&'a str> {
    match toks.get(idx).map(|t| &t.kind) {
        Some(StructTokKind::Str(s)) => Some(s.as_ref()),
        _ => None,
    }
}

/// Checks whether an identifier represents a monotonic generation/sequence/cancellation/unloading fence.
pub fn is_fence_ident(id: &str) -> bool {
    let lower = id.to_ascii_lowercase();
    if lower.contains("generation")
        || lower.contains("epoch")
        || lower.contains("fence")
        || lower.contains("attemptid")
        || lower.contains("attempt_id")
        || lower.contains("cancelled")
        || lower.contains("canceled")
        || lower.contains("aborted")
        || lower.contains("abortcontroller")
        || lower.contains("unloading")
    {
        return true;
    }
    if matches!(
        lower.as_str(),
        "seq"
            | "sequence"
            | "rev"
            | "revision"
            | "disposed"
            | "isdisposed"
            | "is_disposed"
            | "ismounted"
            | "is_mounted"
            | "iscancelled"
            | "is_cancelled"
    ) {
        return true;
    }
    if lower.ends_with("_seq")
        || lower.starts_with("seq_")
        || (id.len() > 3 && id.ends_with("Seq"))
        || (id.len() > 3 && id.starts_with("seq") && id.as_bytes()[3].is_ascii_uppercase())
    {
        return true;
    }
    if lower.ends_with("_rev")
        || lower.starts_with("rev_")
        || (id.len() > 3 && id.ends_with("Rev") && !lower.ends_with("prev"))
    {
        return true;
    }
    false
}

#[derive(Default)]
struct ConstTable {
    global_consts: BTreeMap<String, Option<f64>>,
    global_props: BTreeMap<String, Option<f64>>,
    file_consts: BTreeMap<String, BTreeMap<String, f64>>,
    file_props: BTreeMap<String, BTreeMap<String, f64>>,
}

impl ConstTable {
    fn insert_global(map: &mut BTreeMap<String, Option<f64>>, key: String, val: f64) {
        map.entry(key)
            .and_modify(|cur| {
                if let Some(prev) = *cur {
                    if (prev - val).abs() > 1e-9 {
                        *cur = None;
                    }
                }
            })
            .or_insert(Some(val));
    }

    fn resolve_ident(&self, rel: &str, name: &str) -> Option<f64> {
        if let Some(fc) = self.file_consts.get(rel) {
            if let Some(&v) = fc.get(name) {
                return Some(v);
            }
        }
        self.global_consts.get(name).copied().flatten()
    }

    fn resolve_prop(&self, rel: &str, prop: &str) -> Option<f64> {
        if let Some(fp) = self.file_props.get(rel) {
            if let Some(&v) = fp.get(prop) {
                return Some(v);
            }
        }
        if let Some(v) = self.global_props.get(prop).copied().flatten() {
            return Some(v);
        }
        self.resolve_ident(rel, prop)
    }

    fn build(files: &[(String, FileLang, Vec<StructToken<'_>>)]) -> Self {
        let mut tbl = ConstTable::default();
        // Pass 1: direct numeric constant declarations (`const X = 4_500`, `let x = 650`, `Duration::from_millis(650)`)
        for (rel, lang, toks) in files {
            let mut fc = BTreeMap::new();
            let n = toks.len();
            let mut i = 0usize;
            while i < n {
                if *lang == FileLang::Rust {
                    if let Some(after_attr) = is_cfg_test_attr(toks, i) {
                        i = skip_rust_item(toks, after_attr);
                        continue;
                    }
                }
                if matches!(as_ident(toks, i), Some("const" | "let" | "var" | "static")) {
                    if let Some(name) = as_ident(toks, i + 1) {
                        let mut k = i + 2;
                        // Skip optional type annotation `: ...` until `=` or `;` or `{`
                        if is_punct(toks, k, b':') {
                            k += 1;
                            while k < n
                                && !is_punct(toks, k, b'=')
                                && !is_punct(toks, k, b';')
                                && !is_punct(toks, k, b'{')
                            {
                                k += 1;
                            }
                        }
                        if is_punct(toks, k, b'=') {
                            if let Some(num_s) = as_num(toks, k + 1) {
                                // Only take simple scalar literal (not followed by operator except `;`, `,`, newline)
                                let next_is_op = matches!(
                                    toks.get(k + 2).map(|t| &t.kind),
                                    Some(StructTokKind::Punct(b'+'))
                                );
                                if !next_is_op {
                                    if let Some(v) = parse_num_f64(num_s) {
                                        fc.insert(name.to_string(), v);
                                        Self::insert_global(
                                            &mut tbl.global_consts,
                                            name.to_string(),
                                            v,
                                        );
                                    }
                                }
                            } else if *lang == FileLang::Rust {
                                // `Duration::from_millis(N)` / `Duration::from_secs(N)`
                                if let Some(ms) = parse_rust_duration_ms(toks, k + 1, n) {
                                    fc.insert(name.to_string(), ms as f64);
                                    Self::insert_global(
                                        &mut tbl.global_consts,
                                        name.to_string(),
                                        ms as f64,
                                    );
                                }
                            }
                        }
                    }
                }
                i += 1;
            }
            tbl.file_consts.insert(rel.clone(), fc);
        }

        // Pass 2: object property bindings (`nativeFallbackMs: RELOAD_NATIVE_FALLBACK_MS` or `timeoutMs: 4500`)
        for (rel, lang, toks) in files {
            if *lang != FileLang::JsTs {
                continue;
            }
            let mut fp = BTreeMap::new();
            let n = toks.len();
            let mut i = 0usize;
            while i + 2 < n {
                if let Some(prop) = as_ident(toks, i) {
                    if is_punct(toks, i + 1, b':') {
                        // Avoid ternary `a ? b : c` or type annotations after `const/let/var`
                        let prev_is_decl = i > 0
                            && matches!(
                                as_ident(toks, i - 1),
                                Some("const" | "let" | "var" | "case")
                            );
                        if !prev_is_decl {
                            let val_opt = if let Some(num_s) = as_num(toks, i + 2) {
                                parse_num_f64(num_s)
                            } else if let Some(rhs_id) = as_ident(toks, i + 2) {
                                tbl.resolve_ident(rel, rhs_id)
                            } else {
                                None
                            };
                            if let Some(v) = val_opt {
                                // Ensure the property value ends cleanly at `,`, `}`, or newline
                                let end_ok = toks.get(i + 3).is_none_or(|t| {
                                    matches!(t.kind, StructTokKind::Punct(b',' | b'}' | b';'))
                                        || t.line > toks[i + 2].line
                                });
                                if end_ok {
                                    fp.insert(prop.to_string(), v);
                                    Self::insert_global(&mut tbl.global_props, prop.to_string(), v);
                                }
                            }
                        }
                    }
                }
                i += 1;
            }
            tbl.file_props.insert(rel.clone(), fp);
        }
        tbl
    }
}

fn parse_rust_duration_ms(toks: &[StructToken<'_>], start: usize, end: usize) -> Option<u64> {
    let mut i = start;
    while i + 2 < end {
        if let Some(id) = as_ident(toks, i) {
            if matches!(
                id,
                "from_millis" | "from_secs" | "from_secs_f64" | "from_secs_f32"
            ) && is_punct(toks, i + 1, b'(')
            {
                if let Some(num_s) = as_num(toks, i + 2) {
                    if let Some(v) = parse_num_f64(num_s) {
                        return Some(if id == "from_millis" {
                            v.round() as u64
                        } else {
                            (v * 1000.0).round() as u64
                        });
                    }
                }
            }
        }
        if is_punct(toks, i, b';') || is_punct(toks, i, b',') {
            break;
        }
        i += 1;
    }
    None
}

fn split_call_args(toks: &[StructToken<'_>], open_paren: usize) -> (Vec<(usize, usize)>, usize) {
    let close_after = skip_balanced(toks, open_paren, b'(', b')');
    let body_end = close_after.saturating_sub(1);
    let mut args = Vec::new();
    let mut i = open_paren + 1;
    let mut arg_start = i;
    let mut p_depth = 0usize;
    let mut b_depth = 0usize;
    let mut s_depth = 0usize;
    while i < body_end {
        match toks[i].kind {
            StructTokKind::Punct(b'(') => p_depth += 1,
            StructTokKind::Punct(b')') => p_depth = p_depth.saturating_sub(1),
            StructTokKind::Punct(b'{') => b_depth += 1,
            StructTokKind::Punct(b'}') => b_depth = b_depth.saturating_sub(1),
            StructTokKind::Punct(b'[') => s_depth += 1,
            StructTokKind::Punct(b']') => s_depth = s_depth.saturating_sub(1),
            StructTokKind::Punct(b',') if p_depth == 0 && b_depth == 0 && s_depth == 0 => {
                args.push((arg_start, i));
                arg_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if arg_start < body_end {
        args.push((arg_start, body_end));
    }
    (args, close_after)
}

fn eval_js_timeout_slice(
    toks: &[StructToken<'_>],
    start: usize,
    end: usize,
    rel: &str,
    consts: &ConstTable,
) -> (Option<u64>, Option<String>) {
    if start >= end {
        return (None, None);
    }
    // Build compact display string for the expression
    let mut expr_parts = Vec::new();
    for t in &toks[start..end] {
        match &t.kind {
            StructTokKind::Ident(s) | StructTokKind::Num(s) => expr_parts.push((*s).to_string()),
            StructTokKind::Punct(p) => expr_parts.push((*p as char).to_string()),
            _ => {}
        }
    }
    let expr_str = if expr_parts.is_empty() {
        None
    } else {
        Some(expr_parts.join(""))
    };

    // Split by top-level `+` and sum resolved terms
    let mut sum = 0.0f64;
    let mut cur = start;
    let mut all_ok = true;
    while cur < end {
        let mut seg_end = cur;
        while seg_end < end && !is_punct(toks, seg_end, b'+') {
            seg_end += 1;
        }
        let term = eval_js_timeout_atom(toks, cur, seg_end, rel, consts);
        match term {
            Some(v) => sum += v,
            None => {
                all_ok = false;
                break;
            }
        }
        cur = if seg_end < end { seg_end + 1 } else { end };
    }
    if all_ok && sum.is_finite() && sum >= 0.0 {
        (Some(sum.round() as u64), expr_str)
    } else {
        (None, expr_str)
    }
}

fn eval_js_timeout_atom(
    toks: &[StructToken<'_>],
    start: usize,
    end: usize,
    rel: &str,
    consts: &ConstTable,
) -> Option<f64> {
    if start >= end {
        return None;
    }
    // Strip wrapping parens
    if is_punct(toks, start, b'(') && skip_balanced(toks, start, b'(', b')') == end {
        return eval_js_timeout_atom(toks, start + 1, end - 1, rel, consts);
    }
    if end == start + 1 {
        if let Some(ns) = as_num(toks, start) {
            return parse_num_f64(ns);
        }
        if let Some(id) = as_ident(toks, start) {
            return consts.resolve_ident(rel, id);
        }
        return None;
    }
    // Dotted access like `plan.nativeFallbackMs` or `cfg.reload.fallbackMs`
    if end >= start + 3 && is_punct(toks, end - 2, b'.') {
        if let Some(prop) = as_ident(toks, end - 1) {
            return consts.resolve_prop(rel, prop);
        }
    }
    None
}

#[derive(Clone)]
struct FnScope {
    open_brace: usize,
    close_after: usize,
    name: String,
}

fn collect_js_fn_scopes(toks: &[StructToken<'_>]) -> Vec<FnScope> {
    let n = toks.len();
    let mut scopes = Vec::new();
    let mut i = 0usize;
    while i < n {
        // `function [name](...) { ... }`
        if is_ident(toks, i, "function") {
            let (fname, mut k) = match as_ident(toks, i + 1) {
                Some(nm) => (nm.to_string(), i + 2),
                None => (String::new(), i + 1),
            };
            while k < n
                && !is_punct(toks, k, b'(')
                && !is_punct(toks, k, b'{')
                && !is_punct(toks, k, b';')
            {
                k += 1;
            }
            if is_punct(toks, k, b'(') {
                k = skip_balanced(toks, k, b'(', b')');
                // Skip optional TS return type until `{` or `;`
                while k < n && !is_punct(toks, k, b'{') && !is_punct(toks, k, b';') {
                    k += 1;
                }
                if is_punct(toks, k, b'{') {
                    let close_after = skip_balanced(toks, k, b'{', b'}');
                    scopes.push(FnScope {
                        open_brace: k,
                        close_after,
                        name: fname,
                    });
                }
            }
        }
        // Arrow function `=> { ... }`
        if is_punct(toks, i, b'=') && is_punct(toks, i + 1, b'>') && is_punct(toks, i + 2, b'{') {
            let open_brace = i + 2;
            let close_after = skip_balanced(toks, open_brace, b'{', b'}');
            // Try to infer name from `const/let/var <name> = ... => {`
            let mut fname = String::new();
            let back_limit = i.saturating_sub(24);
            let mut b = i;
            while b > back_limit {
                b -= 1;
                if is_punct(toks, b, b';') || is_punct(toks, b, b'{') || is_punct(toks, b, b'}') {
                    break;
                }
                if is_punct(toks, b, b'=') && b > 0 {
                    if let Some(nm) = as_ident(toks, b - 1) {
                        if b >= 2 && matches!(as_ident(toks, b - 2), Some("const" | "let" | "var"))
                        {
                            fname = nm.to_string();
                            break;
                        }
                    }
                }
            }
            scopes.push(FnScope {
                open_brace,
                close_after,
                name: fname,
            });
        }
        i += 1;
    }
    scopes
}

fn innermost_scope(scopes: &[FnScope], idx: usize) -> Option<&FnScope> {
    scopes
        .iter()
        .filter(|s| idx > s.open_brace && idx < s.close_after)
        .min_by_key(|s| s.close_after - s.open_brace)
}

fn range_has_fence(toks: &[StructToken<'_>], start: usize, end: usize) -> bool {
    for t in &toks[start..end.min(toks.len())] {
        if let StructTokKind::Ident(id) = t.kind {
            if is_fence_ident(id) {
                return true;
            }
        }
    }
    false
}

fn find_js_cancel_hooks(toks: &[StructToken<'_>], scopes: &[FnScope]) -> BTreeSet<String> {
    // 1. Identify named functions whose body contains `clearTimeout(` or sets a fence/unloading flag
    let mut clear_helpers: BTreeSet<String> = BTreeSet::new();
    for sc in scopes {
        if sc.name.is_empty() {
            continue;
        }
        for k in (sc.open_brace + 1)..sc.close_after.saturating_sub(1) {
            if is_ident(toks, k, "clearTimeout") && is_punct(toks, k + 1, b'(') {
                clear_helpers.insert(sc.name.clone());
                break;
            }
        }
    }
    // Propagate 2 hops (e.g., `onUnload` calls `cancelActiveReloadTimers` which calls `clearTimeout`)
    for _ in 0..2 {
        let prev = clear_helpers.clone();
        for sc in scopes {
            if sc.name.is_empty() || clear_helpers.contains(&sc.name) {
                continue;
            }
            for k in (sc.open_brace + 1)..sc.close_after.saturating_sub(1) {
                if let Some(id) = as_ident(toks, k) {
                    if prev.contains(id) && is_punct(toks, k + 1, b'(') {
                        clear_helpers.insert(sc.name.clone());
                        break;
                    }
                }
            }
        }
    }

    let body_cancels = |start: usize, end: usize| -> bool {
        for k in start..end.min(toks.len()) {
            if let Some(id) = as_ident(toks, k) {
                if (id == "clearTimeout" || clear_helpers.contains(id))
                    && is_punct(toks, k + 1, b'(')
                {
                    return true;
                }
                if is_fence_ident(id) {
                    return true;
                }
            }
        }
        false
    };

    let mut hooks = BTreeSet::new();
    let n = toks.len();
    let mut i = 0usize;
    while i + 2 < n {
        if is_ident(toks, i, "addEventListener") && is_punct(toks, i + 1, b'(') {
            let (args, _) = split_call_args(toks, i + 1);
            if args.len() >= 2 {
                if let Some(ev) = as_str(toks, args[0].0) {
                    if matches!(
                        ev,
                        "pagehide" | "beforeunload" | "unload" | "visibilitychange"
                    ) {
                        let (h_start, h_end) = args[1];
                        let cancels = if h_end == h_start + 1 {
                            as_ident(toks, h_start).is_some_and(|hname| {
                                clear_helpers.contains(hname)
                                    || scopes.iter().any(|sc| {
                                        sc.name == hname
                                            && body_cancels(sc.open_brace + 1, sc.close_after)
                                    })
                            })
                        } else {
                            body_cancels(h_start, h_end)
                        };
                        if cancels {
                            hooks.insert(ev.to_string());
                        }
                    }
                }
            }
        }
        if let Some(id) = as_ident(toks, i) {
            if matches!(id, "onpagehide" | "onbeforeunload" | "onunload")
                && is_punct(toks, i + 1, b'=')
            {
                let ev = &id[2..];
                let mut k = i + 2;
                while k < n && !is_punct(toks, k, b';') && !is_punct(toks, k, b'{') {
                    k += 1;
                }
                let end = if is_punct(toks, k, b'{') {
                    skip_balanced(toks, k, b'{', b'}')
                } else {
                    k
                };
                if body_cancels(i + 2, end) {
                    hooks.insert(ev.to_string());
                }
            }
        }
        i += 1;
    }
    hooks
}

fn is_js_state_or_nav_mutation(toks: &[StructToken<'_>], k: usize) -> Option<&'static str> {
    let id = as_ident(toks, k)?;
    if !is_punct(toks, k + 1, b'(') {
        return None;
    }
    match id {
        "load" => Some("load"),
        "setState" => Some("setState"),
        "commitDirectory" => Some("commitDirectory"),
        "dispatch" => Some("dispatch"),
        "replace" | "reload" | "assign" => {
            if k >= 2 && is_punct(toks, k - 1, b'.') && is_ident(toks, k - 2, "location") {
                match id {
                    "replace" => Some("location.replace"),
                    "reload" => Some("location.reload"),
                    _ => Some("location.assign"),
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_js_async_side_effect(toks: &[StructToken<'_>], k: usize) -> Option<&'static str> {
    let id = as_ident(toks, k)?;
    if id == "await" {
        return Some("await");
    }
    if !is_punct(toks, k + 1, b'(') {
        return None;
    }
    match id {
        "postMessage" => Some("postMessage"),
        "fetch" => Some("fetch"),
        "removeData" => Some("removeData"),
        "load" => Some("load"),
        "call" | "callDesktopHost" | "invoke" => Some("call"),
        "replace" | "reload" | "assign" => {
            if k >= 2 && is_punct(toks, k - 1, b'.') && is_ident(toks, k - 2, "location") {
                match id {
                    "replace" => Some("location.replace"),
                    "reload" => Some("location.reload"),
                    _ => Some("location.assign"),
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_js_async_races(
    rel: &str,
    toks: &[StructToken<'_>],
    consts: &ConstTable,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) {
    let n = toks.len();
    let scopes = collect_js_fn_scopes(toks);
    let file_cancel_hooks = find_js_cancel_hooks(toks, &scopes);
    let cancel_hooks_vec: Vec<String> = file_cancel_hooks.iter().cloned().collect();

    // Helper: check if token `k` sits inside a nested function/arrow body strictly inside `outer`
    let in_nested_fn = |outer_open: usize, outer_close: usize, k: usize| -> bool {
        scopes.iter().any(|s| {
            s.open_brace > outer_open
                && s.close_after <= outer_close
                && k >= s.open_brace
                && k < s.close_after
        })
    };

    // 1. Collect React `useEffect` / `useLayoutEffect` ranges first
    let mut effect_ranges: Vec<(usize, usize)> = Vec::new();
    let mut i = 0usize;
    while i + 1 < n {
        if matches!(as_ident(toks, i), Some("useEffect" | "useLayoutEffect"))
            && is_punct(toks, i + 1, b'(')
        {
            let line = toks[i].line;
            let (args, call_close) = split_call_args(toks, i + 1);
            effect_ranges.push((i, call_close));
            if let Some(&(cb_start, cb_end)) = args.first() {
                // Find callback body `{ ... }` or arrow expression
                let mut body_start = cb_start;
                let mut body_end = cb_end;
                for k in cb_start..cb_end {
                    if is_punct(toks, k, b'{') {
                        body_start = k + 1;
                        body_end = skip_balanced(toks, k, b'{', b'}').saturating_sub(1);
                        break;
                    }
                }

                let mut triggers = BTreeSet::new();
                for k in body_start..body_end {
                    if let Some(id) = as_ident(toks, k) {
                        if id == "await" {
                            triggers.insert("await".to_string());
                        } else if is_punct(toks, k + 1, b'(')
                            && matches!(id, "fetch" | "then" | "setTimeout" | "addEventListener")
                        {
                            triggers.insert(id.to_string());
                        }
                    }
                }

                if !triggers.is_empty() {
                    // Check for top-level cleanup return inside the effect body
                    let mut has_cleanup_return = false;
                    let mut cleanup_has_teardown = false;
                    let mut depth = 0usize;
                    let mut k = body_start;
                    while k < body_end {
                        if is_punct(toks, k, b'{') {
                            depth += 1;
                        } else if is_punct(toks, k, b'}') {
                            depth = depth.saturating_sub(1);
                        } else if depth == 0 && is_ident(toks, k, "return") {
                            let next = k + 1;
                            if next < body_end && !is_punct(toks, next, b';') {
                                let is_void_ret = matches!(
                                    as_ident(toks, next),
                                    Some("undefined" | "null" | "void")
                                );
                                if !is_void_ret {
                                    has_cleanup_return = true;
                                    // Inspect cleanup statement / closure for teardown calls
                                    let mut c_end = next;
                                    while c_end < body_end && !is_punct(toks, c_end, b';') {
                                        if is_punct(toks, c_end, b'{') {
                                            c_end = skip_balanced(toks, c_end, b'{', b'}');
                                            break;
                                        }
                                        c_end += 1;
                                    }
                                    for j in next..c_end.min(body_end) {
                                        if let Some(cid) = as_ident(toks, j) {
                                            if matches!(
                                                cid,
                                                "clearTimeout"
                                                    | "clearInterval"
                                                    | "removeEventListener"
                                                    | "abort"
                                                    | "cancel"
                                            ) || is_fence_ident(cid)
                                            {
                                                cleanup_has_teardown = true;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        k += 1;
                    }

                    let has_fence =
                        range_has_fence(toks, body_start, body_end) || cleanup_has_teardown;
                    let fenced = has_cleanup_return && has_fence;
                    let enclosing_name = innermost_scope(&scopes, i)
                        .map(|s| s.name.as_str())
                        .filter(|s| !s.is_empty());
                    let anchor = match enclosing_name {
                        Some(nm) => format!("{nm}_L{line}"),
                        None => format!("L{line}"),
                    };
                    let symbol = format!("uncancelled_effect::{anchor}");
                    out.insert(
                        EntityKey {
                            rel_path: rel.to_string(),
                            symbol,
                        },
                        EntitySig {
                            kind: "uncancelled_effect".into(),
                            line,
                            variants: triggers.iter().cloned().collect(),
                            race: Some(RaceMeta {
                                race_kind: "uncancelled_effect".into(),
                                timeout_ms: None,
                                fenced,
                                cleanup: has_cleanup_return,
                                cancel_hooks: Vec::new(),
                                timer_expr: None,
                                side_effects: triggers.into_iter().collect(),
                            }),
                            bridge: None,
                            metrics: None,
                        },
                    );
                }
            }
        }
        i += 1;
    }

    // 2. Scan for `timer_fallback` (`setTimeout`) and standalone `unfenced_callback` (`.then`)
    let mut i = 0usize;
    while i + 1 < n {
        // 2a. `setTimeout(cb, delay)`
        if is_ident(toks, i, "setTimeout") && is_punct(toks, i + 1, b'(') {
            let line = toks[i].line;
            let (args, call_close) = split_call_args(toks, i + 1);
            // Skip pure delay helpers like `new Promise(resolve => { setTimeout(resolve, ms); })`
            let is_pure_resolve_delay = args.first().is_some_and(|&(s, e)| {
                e == s + 1 && matches!(as_ident(toks, s), Some("resolve" | "res"))
            });
            if !is_pure_resolve_delay && args.len() >= 2 {
                let (s_open, s_close, fn_name) = match innermost_scope(&scopes, i) {
                    Some(sc) => (sc.open_brace, sc.close_after, sc.name.as_str()),
                    None => (0, n, ""),
                };
                // Search sibling tokens in enclosing function scope (outside this setTimeout call
                // and outside nested functions) for async side-effects and non-catch clearTimeout
                let mut side_effects = BTreeSet::new();
                let mut non_catch_clear = false;
                let mut k = if s_open == 0 { 0 } else { s_open + 1 };
                let s_body_end = if s_close == n {
                    n
                } else {
                    s_close.saturating_sub(1)
                };
                while k < s_body_end {
                    if k >= i && k < call_close {
                        k = call_close;
                        continue;
                    }
                    if s_open > 0 && in_nested_fn(s_open, s_close, k) {
                        k += 1;
                        continue;
                    }
                    // Skip `catch (...) { ... }` blocks when checking for real teardown `clearTimeout`
                    if is_ident(toks, k, "catch") {
                        let mut ck = k + 1;
                        if is_punct(toks, ck, b'(') {
                            ck = skip_balanced(toks, ck, b'(', b')');
                        }
                        if is_punct(toks, ck, b'{') {
                            let c_end = skip_balanced(toks, ck, b'{', b'}');
                            // Still check catch block for async side effects, just don't count clearTimeout there
                            for j in (ck + 1)..c_end.saturating_sub(1) {
                                if let Some(se) = is_js_async_side_effect(toks, j) {
                                    side_effects.insert(se.to_string());
                                }
                            }
                            k = c_end;
                            continue;
                        }
                    }
                    if let Some(se) = is_js_async_side_effect(toks, k) {
                        side_effects.insert(se.to_string());
                    }
                    if is_ident(toks, k, "clearTimeout") && is_punct(toks, k + 1, b'(') {
                        non_catch_clear = true;
                    }
                    k += 1;
                }

                if !side_effects.is_empty() {
                    let (timeout_ms, timer_expr) =
                        eval_js_timeout_slice(toks, args[1].0, args[1].1, rel, consts);
                    let cb_fenced = range_has_fence(toks, args[0].0, args[0].1);
                    let has_teardown_hooks = !file_cancel_hooks.is_empty();
                    let cleanup = non_catch_clear || has_teardown_hooks;
                    let fenced = cb_fenced || cleanup;
                    let anchor = if !fn_name.is_empty() {
                        format!("{fn_name}_L{line}")
                    } else {
                        format!("L{line}")
                    };
                    let symbol = format!("timer_fallback::{anchor}");
                    out.insert(
                        EntityKey {
                            rel_path: rel.to_string(),
                            symbol,
                        },
                        EntitySig {
                            kind: "timer_fallback".into(),
                            line,
                            variants: side_effects.iter().cloned().collect(),
                            race: Some(RaceMeta {
                                race_kind: "timer_fallback".into(),
                                timeout_ms,
                                fenced,
                                cleanup,
                                cancel_hooks: cancel_hooks_vec.clone(),
                                timer_expr,
                                side_effects: side_effects.into_iter().collect(),
                            }),
                            bridge: None,
                            metrics: None,
                        },
                    );
                }
            }
        }

        // 2b. Standalone `.then(cb)` mutating shared navigation/state (outside useEffect)
        if is_punct(toks, i, b'.') && is_ident(toks, i + 1, "then") && is_punct(toks, i + 2, b'(') {
            let inside_effect = effect_ranges.iter().any(|&(es, ee)| i >= es && i < ee);
            if !inside_effect {
                let line = toks[i + 1].line;
                let (args, _) = split_call_args(toks, i + 2);
                if let Some(&(cb_s, cb_e)) = args.first() {
                    let mut muts = BTreeSet::new();
                    for k in cb_s..cb_e {
                        if let Some(m) = is_js_state_or_nav_mutation(toks, k) {
                            muts.insert(m.to_string());
                        }
                    }
                    if !muts.is_empty() {
                        let fenced = range_has_fence(toks, cb_s, cb_e);
                        let fn_name = innermost_scope(&scopes, i)
                            .map(|s| s.name.as_str())
                            .filter(|s| !s.is_empty());
                        let anchor = match fn_name {
                            Some(nm) => format!("{nm}_L{line}"),
                            None => format!("L{line}"),
                        };
                        let symbol = format!("unfenced_callback::{anchor}");
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol,
                            },
                            EntitySig {
                                kind: "unfenced_callback".into(),
                                line,
                                variants: muts.iter().cloned().collect(),
                                race: Some(RaceMeta {
                                    race_kind: "unfenced_callback".into(),
                                    timeout_ms: None,
                                    fenced,
                                    cleanup: fenced,
                                    cancel_hooks: Vec::new(),
                                    timer_expr: None,
                                    side_effects: muts.into_iter().collect(),
                                }),
                                bridge: None,
                                metrics: None,
                            },
                        );
                    }
                }
            }
        }

        i += 1;
    }
}

fn collect_swift_named_closures(toks: &[StructToken<'_>]) -> Vec<(String, usize, usize, usize)> {
    let n = toks.len();
    let mut closures = Vec::new();
    let mut i = 0usize;
    while i + 2 < n {
        if matches!(as_ident(toks, i), Some("let" | "var")) {
            if let Some(cname) = as_ident(toks, i + 1) {
                let mut k = i + 2;
                while k < n
                    && !is_punct(toks, k, b'=')
                    && !is_punct(toks, k, b';')
                    && !is_punct(toks, k, b'{')
                    && (toks[k].line <= toks[i].line + 2)
                {
                    k += 1;
                }
                if is_punct(toks, k, b'=') && is_punct(toks, k + 1, b'{') {
                    let open = k + 1;
                    let close_after = skip_balanced(toks, open, b'{', b'}');
                    closures.push((cname.to_string(), open, close_after, toks[i].line));
                }
            }
        }
        i += 1;
    }
    closures
}

fn collect_swift_fn_scopes(toks: &[StructToken<'_>]) -> Vec<FnScope> {
    let n = toks.len();
    let mut scopes = Vec::new();
    let mut i = 0usize;
    while i < n {
        if is_ident(toks, i, "func") {
            let fname = as_ident(toks, i + 1).unwrap_or("").to_string();
            let mut k = i + 2;
            while k < n && !is_punct(toks, k, b'{') && !is_punct(toks, k, b';') {
                if is_punct(toks, k, b'(') {
                    k = skip_balanced(toks, k, b'(', b')');
                } else {
                    k += 1;
                }
            }
            if is_punct(toks, k, b'{') {
                let close_after = skip_balanced(toks, k, b'{', b'}');
                scopes.push(FnScope {
                    open_brace: k,
                    close_after,
                    name: fname,
                });
            }
        }
        i += 1;
    }
    scopes
}

fn swift_closure_mutations(toks: &[StructToken<'_>], start: usize, end: usize) -> BTreeSet<String> {
    let mut muts = BTreeSet::new();
    for k in start..end.min(toks.len()) {
        if let Some(id) = as_ident(toks, k) {
            if is_punct(toks, k + 1, b'(')
                && matches!(
                    id,
                    "load" | "reload" | "setState" | "commitDirectory" | "dispatch" | "navigate"
                )
            {
                muts.insert(id.to_string());
            }
        }
    }
    muts
}

fn parse_swift_async_after_ms(
    toks: &[StructToken<'_>],
    open_paren: usize,
    close_after: usize,
    rel: &str,
    consts: &ConstTable,
) -> Option<u64> {
    let end = close_after.saturating_sub(1);
    for k in (open_paren + 1)..end {
        if is_ident(toks, k, "milliseconds") && is_punct(toks, k + 1, b'(') {
            if let Some(ns) = as_num(toks, k + 2) {
                return parse_num_f64(ns).map(|v| v.round() as u64);
            }
            if let Some(id) = as_ident(toks, k + 2) {
                return consts.resolve_ident(rel, id).map(|v| v.round() as u64);
            }
        }
        if is_ident(toks, k, "seconds") && is_punct(toks, k + 1, b'(') {
            if let Some(ns) = as_num(toks, k + 2) {
                return parse_num_f64(ns).map(|v| (v * 1000.0).round() as u64);
            }
            if let Some(id) = as_ident(toks, k + 2) {
                return consts
                    .resolve_ident(rel, id)
                    .map(|v| (v * 1000.0).round() as u64);
            }
        }
        if is_punct(toks, k, b'+') {
            if let Some(ns) = as_num(toks, k + 1) {
                return parse_num_f64(ns).map(|v| (v * 1000.0).round() as u64);
            }
            if let Some(id) = as_ident(toks, k + 1) {
                return consts
                    .resolve_ident(rel, id)
                    .map(|v| (v * 1000.0).round() as u64);
            }
        }
    }
    None
}

fn extract_swift_async_races(
    rel: &str,
    toks: &[StructToken<'_>],
    consts: &ConstTable,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) {
    let n = toks.len();
    let named_closures = collect_swift_named_closures(toks);
    let scopes = collect_swift_fn_scopes(toks);
    let mut emitted_closure_starts: BTreeSet<usize> = BTreeSet::new();

    let mut i = 0usize;
    while i < n {
        // 1. Swift completion handlers: `completionHandler: { ... }` or `completionHandler: loadFresh`
        if matches!(as_ident(toks, i), Some("completionHandler" | "completion"))
            && is_punct(toks, i + 1, b':')
        {
            let target = if is_punct(toks, i + 2, b'{') {
                let open = i + 2;
                let close_after = skip_balanced(toks, open, b'{', b'}');
                Some((open, close_after, toks[i].line, None))
            } else if let Some(cname) = as_ident(toks, i + 2) {
                if cname != "nil" {
                    named_closures
                        .iter()
                        .rev()
                        .find(|(nm, open, _, _)| nm == cname && *open < i)
                        .map(|(nm, open, close_after, ln)| {
                            (*open, *close_after, *ln, Some(nm.as_str()))
                        })
                } else {
                    None
                }
            } else {
                None
            };

            if let Some((c_open, c_close, c_line, cname)) = target {
                if emitted_closure_starts.insert(c_open) {
                    let muts = swift_closure_mutations(toks, c_open + 1, c_close.saturating_sub(1));
                    if !muts.is_empty() {
                        let fenced = range_has_fence(toks, c_open + 1, c_close.saturating_sub(1));
                        let anchor = match cname {
                            Some(nm) => format!("{nm}_L{c_line}"),
                            None => match innermost_scope(&scopes, i)
                                .map(|s| s.name.as_str())
                                .filter(|s| !s.is_empty())
                            {
                                Some(fnm) => format!("{fnm}_L{c_line}"),
                                None => format!("L{c_line}"),
                            },
                        };
                        let symbol = format!("unfenced_callback::{anchor}");
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol,
                            },
                            EntitySig {
                                kind: "unfenced_callback".into(),
                                line: c_line,
                                variants: muts.iter().cloned().collect(),
                                race: Some(RaceMeta {
                                    race_kind: "unfenced_callback".into(),
                                    timeout_ms: None,
                                    fenced,
                                    cleanup: fenced,
                                    cancel_hooks: Vec::new(),
                                    timer_expr: None,
                                    side_effects: muts.into_iter().collect(),
                                }),
                                bridge: None,
                                metrics: None,
                            },
                        );
                    }
                }
            }
        }

        // 2. Trailing completion closure on async Swift APIs: `removeData(...) { ... }`, `dataTask(...) { ... }`, `evaluateJavaScript(...) { ... }`
        if let Some(call_name) = as_ident(toks, i) {
            if matches!(
                call_name,
                "removeData" | "dataTask" | "evaluateJavaScript" | "downloadTask" | "uploadTask"
            ) && is_punct(toks, i + 1, b'(')
            {
                let after_paren = skip_balanced(toks, i + 1, b'(', b')');
                if is_punct(toks, after_paren, b'{') && emitted_closure_starts.insert(after_paren) {
                    let close_after = skip_balanced(toks, after_paren, b'{', b'}');
                    let muts = swift_closure_mutations(
                        toks,
                        after_paren + 1,
                        close_after.saturating_sub(1),
                    );
                    if !muts.is_empty() {
                        let c_line = toks[i].line;
                        let fenced =
                            range_has_fence(toks, after_paren + 1, close_after.saturating_sub(1));
                        let anchor = format!("{call_name}_L{c_line}");
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: format!("unfenced_callback::{anchor}"),
                            },
                            EntitySig {
                                kind: "unfenced_callback".into(),
                                line: c_line,
                                variants: muts.iter().cloned().collect(),
                                race: Some(RaceMeta {
                                    race_kind: "unfenced_callback".into(),
                                    timeout_ms: None,
                                    fenced,
                                    cleanup: fenced,
                                    cancel_hooks: Vec::new(),
                                    timer_expr: None,
                                    side_effects: muts.into_iter().collect(),
                                }),
                                bridge: None,
                                metrics: None,
                            },
                        );
                    }
                }
            }
        }

        // 3. Swift `DispatchQueue.main.asyncAfter(...) { ... }` racing sibling async side-effect
        if is_ident(toks, i, "asyncAfter") && is_punct(toks, i + 1, b'(') {
            let line = toks[i].line;
            let after_paren = skip_balanced(toks, i + 1, b'(', b')');
            let (cb_open, cb_close) = if is_punct(toks, after_paren, b'{') {
                (after_paren, skip_balanced(toks, after_paren, b'{', b'}'))
            } else {
                (i + 1, after_paren)
            };
            let (s_open, s_close, fn_name) = match innermost_scope(&scopes, i) {
                Some(sc) => (sc.open_brace, sc.close_after, sc.name.as_str()),
                None => (0, n, ""),
            };
            let mut side_effects = BTreeSet::new();
            let mut has_cancel = false;
            let mut k = if s_open == 0 { 0 } else { s_open + 1 };
            let s_end = if s_close == n {
                n
            } else {
                s_close.saturating_sub(1)
            };
            while k < s_end {
                if k >= i && k < cb_close {
                    k = cb_close;
                    continue;
                }
                if let Some(id) = as_ident(toks, k) {
                    if id == "await" {
                        side_effects.insert("await".to_string());
                    } else if is_punct(toks, k + 1, b'(')
                        && matches!(
                            id,
                            "removeData"
                                | "load"
                                | "postMessage"
                                | "evaluateJavaScript"
                                | "dataTask"
                                | "fetch"
                        )
                    {
                        side_effects.insert(id.to_string());
                    } else if is_punct(toks, k + 1, b'(') && matches!(id, "cancel" | "invalidate") {
                        has_cancel = true;
                    }
                }
                k += 1;
            }
            if !side_effects.is_empty() {
                let timeout_ms = parse_swift_async_after_ms(toks, i + 1, after_paren, rel, consts);
                let cb_fenced = range_has_fence(toks, cb_open, cb_close);
                let fenced = cb_fenced || has_cancel;
                let anchor = if !fn_name.is_empty() {
                    format!("{fn_name}_L{line}")
                } else {
                    format!("L{line}")
                };
                out.insert(
                    EntityKey {
                        rel_path: rel.to_string(),
                        symbol: format!("timer_fallback::{anchor}"),
                    },
                    EntitySig {
                        kind: "timer_fallback".into(),
                        line,
                        variants: side_effects.iter().cloned().collect(),
                        race: Some(RaceMeta {
                            race_kind: "timer_fallback".into(),
                            timeout_ms,
                            fenced,
                            cleanup: has_cancel,
                            cancel_hooks: Vec::new(),
                            timer_expr: None,
                            side_effects: side_effects.into_iter().collect(),
                        }),
                        bridge: None,
                        metrics: None,
                    },
                );
            }
        }

        i += 1;
    }
}

fn collect_rust_fn_scopes(toks: &[StructToken<'_>]) -> Vec<FnScope> {
    let n = toks.len();
    let mut scopes = Vec::new();
    let mut i = 0usize;
    while i < n {
        if let Some(after_attr) = is_cfg_test_attr(toks, i) {
            i = skip_rust_item(toks, after_attr);
            continue;
        }
        if is_ident(toks, i, "fn") {
            let fname = as_ident(toks, i + 1).unwrap_or("").to_string();
            let mut k = i + 2;
            while k < n && !is_punct(toks, k, b'{') && !is_punct(toks, k, b';') {
                if is_punct(toks, k, b'(') {
                    k = skip_balanced(toks, k, b'(', b')');
                } else {
                    k += 1;
                }
            }
            if is_punct(toks, k, b'{') {
                let close_after = skip_balanced(toks, k, b'{', b'}');
                scopes.push(FnScope {
                    open_brace: k,
                    close_after,
                    name: fname,
                });
            }
        }
        i += 1;
    }
    scopes
}

fn extract_rust_async_races(
    rel: &str,
    toks: &[StructToken<'_>],
    consts: &ConstTable,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) {
    let n = toks.len();
    let scopes = collect_rust_fn_scopes(toks);
    let mut i = 0usize;
    while i < n {
        if let Some(after_attr) = is_cfg_test_attr(toks, i) {
            i = skip_rust_item(toks, after_attr);
            continue;
        }

        // 1. `tokio::time::sleep(...)` / `sleep(Duration::from_millis(...))`
        if is_ident(toks, i, "sleep") && is_punct(toks, i + 1, b'(') {
            let is_tokio_or_async_sleep = (i >= 2
                && matches!(toks[i - 1].kind, StructTokKind::ColonColon)
                && matches!(as_ident(toks, i - 2), Some("time" | "tokio")))
                || innermost_scope(&scopes, i).is_some();
            if is_tokio_or_async_sleep {
                let line = toks[i].line;
                let call_close = skip_balanced(toks, i + 1, b'(', b')');
                let timeout_ms = parse_rust_duration_ms(toks, i + 2, call_close).or_else(|| {
                    as_ident(toks, i + 2)
                        .and_then(|id| consts.resolve_ident(rel, id))
                        .map(|v| v.round() as u64)
                });
                if let Some(sc) = innermost_scope(&scopes, i) {
                    let mut side_effects = BTreeSet::new();
                    let mut has_cancel = false;
                    for k in (sc.open_brace + 1)..sc.close_after.saturating_sub(1) {
                        if k >= i && k < call_close {
                            continue;
                        }
                        if let Some(id) = as_ident(toks, k) {
                            if id == "await" && k > 0 && is_punct(toks, k - 1, b'.') {
                                side_effects.insert("await".to_string());
                            } else if is_punct(toks, k + 1, b'(')
                                && matches!(
                                    id,
                                    "post_message"
                                        | "postMessage"
                                        | "fetch"
                                        | "remove_data"
                                        | "load"
                                        | "call"
                                )
                            {
                                side_effects.insert(id.to_string());
                            } else if (id == "select" && is_punct(toks, k + 1, b'!'))
                                || (matches!(id, "abort" | "cancel") && is_punct(toks, k + 1, b'('))
                            {
                                has_cancel = true;
                            }
                        }
                    }
                    if !side_effects.is_empty() && timeout_ms.is_some() {
                        let fenced = range_has_fence(
                            toks,
                            sc.open_brace + 1,
                            sc.close_after.saturating_sub(1),
                        ) || has_cancel;
                        let anchor = if !sc.name.is_empty() {
                            format!("{}_L{line}", sc.name)
                        } else {
                            format!("L{line}")
                        };
                        out.insert(
                            EntityKey {
                                rel_path: rel.to_string(),
                                symbol: format!("timer_fallback::{anchor}"),
                            },
                            EntitySig {
                                kind: "timer_fallback".into(),
                                line,
                                variants: side_effects.iter().cloned().collect(),
                                race: Some(RaceMeta {
                                    race_kind: "timer_fallback".into(),
                                    timeout_ms,
                                    fenced,
                                    cleanup: has_cancel,
                                    cancel_hooks: Vec::new(),
                                    timer_expr: None,
                                    side_effects: side_effects.into_iter().collect(),
                                }),
                                bridge: None,
                                metrics: None,
                            },
                        );
                    }
                }
            }
        }

        // 2. `tokio::spawn(async [move] { ... })` mutating shared state
        if is_ident(toks, i, "spawn") && is_punct(toks, i + 1, b'(') {
            let call_close = skip_balanced(toks, i + 1, b'(', b')');
            let mut k = i + 2;
            while k < call_close && !is_punct(toks, k, b'{') {
                k += 1;
            }
            if is_punct(toks, k, b'{') {
                let b_close = skip_balanced(toks, k, b'{', b'}');
                let mut muts = BTreeSet::new();
                for j in (k + 1)..b_close.saturating_sub(1) {
                    if let Some(id) = as_ident(toks, j) {
                        if is_punct(toks, j + 1, b'(')
                            && matches!(
                                id,
                                "load"
                                    | "set_state"
                                    | "setState"
                                    | "commit_directory"
                                    | "commitDirectory"
                                    | "dispatch"
                            )
                        {
                            muts.insert(id.to_string());
                        }
                    }
                }
                if !muts.is_empty() {
                    let line = toks[i].line;
                    let fenced = range_has_fence(toks, k + 1, b_close.saturating_sub(1));
                    let anchor = match innermost_scope(&scopes, i)
                        .map(|s| s.name.as_str())
                        .filter(|s| !s.is_empty())
                    {
                        Some(nm) => format!("{nm}_L{line}"),
                        None => format!("L{line}"),
                    };
                    out.insert(
                        EntityKey {
                            rel_path: rel.to_string(),
                            symbol: format!("unfenced_callback::{anchor}"),
                        },
                        EntitySig {
                            kind: "unfenced_callback".into(),
                            line,
                            variants: muts.iter().cloned().collect(),
                            race: Some(RaceMeta {
                                race_kind: "unfenced_callback".into(),
                                timeout_ms: None,
                                fenced,
                                cleanup: fenced,
                                cancel_hooks: Vec::new(),
                                timer_expr: None,
                                side_effects: muts.into_iter().collect(),
                            }),
                            bridge: None,
                            metrics: None,
                        },
                    );
                }
            }
        }

        i += 1;
    }
}

pub fn extract_async_races_from_sources(
    entries: &[(&str, &str)],
) -> BTreeMap<EntityKey, EntitySig> {
    let mut parsed: Vec<(String, FileLang, Vec<StructToken<'_>>)> = Vec::new();
    for &(rel, text) in entries {
        if let Some(lang) = detect_file_lang(rel) {
            let style = match lang {
                FileLang::JsTs => LangStyle::CStyle,
                FileLang::Swift | FileLang::Rust => LangStyle::RustSwift,
            };
            parsed.push((rel.to_string(), lang, lexer::lex_structural(text, style)));
        }
    }
    let consts = ConstTable::build(&parsed);
    let mut out = BTreeMap::new();
    for (rel, lang, toks) in &parsed {
        match lang {
            FileLang::JsTs => extract_js_async_races(rel, toks, &consts, &mut out),
            FileLang::Swift => extract_swift_async_races(rel, toks, &consts, &mut out),
            FileLang::Rust => extract_rust_async_races(rel, toks, &consts, &mut out),
        }
    }
    out
}

fn extract_async_races_universe(
    name: &str,
    files: &[PathBuf],
    source_bytes: &BTreeMap<PathBuf, Vec<u8>>,
    root: &Path,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) -> Result<(), String> {
    let mut owned: Vec<(String, &str)> = Vec::new();
    for path in files {
        let rel = normalize_rel_path(path, root);
        if detect_file_lang(&rel).is_none() {
            continue;
        }
        let bytes = source_bytes
            .get(path)
            .ok_or_else(|| format!("universe {name}: missing cached source {}", path.display()))?;
        let text = std::str::from_utf8(bytes)
            .map_err(|e| format!("universe {name}: invalid UTF-8 in {}: {e}", path.display()))?;
        owned.push((rel, text));
    }
    let refs: Vec<(&str, &str)> = owned.iter().map(|(r, t)| (r.as_str(), *t)).collect();
    *out = extract_async_races_from_sources(&refs);
    Ok(())
}

// ---------------------------------------------------------------------------
// 6. Cross-boundary bridge pair extractor (`extract bridge_pairs`)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct BridgeAcc {
    emitters: BTreeSet<String>,
    receivers: BTreeSet<String>,
    first_line: Option<usize>,
    js_timeout_ms: Option<u64>,
    has_native_fence: bool,
    native_async_op: bool,
}

impl BridgeAcc {
    fn record_line(&mut self, line: usize) {
        self.first_line = Some(self.first_line.map_or(line, |prev| prev.min(line)));
    }

    fn record_timeout(&mut self, ms: u64) {
        self.js_timeout_ms = Some(self.js_timeout_ms.map_or(ms, |prev| prev.min(ms)));
    }
}

fn is_standard_dom_event(ev: &str) -> bool {
    matches!(
        ev,
        "click"
            | "dblclick"
            | "keydown"
            | "keyup"
            | "keypress"
            | "mousedown"
            | "mouseup"
            | "mousemove"
            | "mouseenter"
            | "mouseleave"
            | "mouseover"
            | "mouseout"
            | "pointerdown"
            | "pointerup"
            | "pointermove"
            | "pointercancel"
            | "touchstart"
            | "touchend"
            | "touchmove"
            | "touchcancel"
            | "scroll"
            | "resize"
            | "focus"
            | "blur"
            | "focusin"
            | "focusout"
            | "input"
            | "change"
            | "submit"
            | "reset"
            | "load"
            | "unload"
            | "beforeunload"
            | "pagehide"
            | "pageshow"
            | "error"
            | "unhandledrejection"
            | "rejectionhandled"
            | "message"
            | "storage"
            | "online"
            | "offline"
            | "visibilitychange"
            | "popstate"
            | "hashchange"
            | "DOMContentLoaded"
            | "readystatechange"
            | "contextmenu"
            | "wheel"
            | "dragover"
            | "dragenter"
            | "dragleave"
            | "drop"
            | "copy"
            | "paste"
            | "cut"
            | "animationend"
            | "transitionend"
            | "abort"
            | "open"
            | "close"
            | "selectionchange"
            | "fullscreenchange"
    )
}

fn extract_custom_event_names_from_string(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = s;
    while let Some(pos) = rest.find("CustomEvent") {
        rest = &rest[pos + "CustomEvent".len()..];
        let trimmed = rest.trim_start();
        if let Some(after_paren) = trimmed.strip_prefix('(') {
            let arg = after_paren.trim_start();
            let quote = arg.as_bytes().first().copied();
            if matches!(quote, Some(b'\'' | b'"')) {
                let q = quote.unwrap() as char;
                if let Some(end) = arg[1..].find(q) {
                    let name = &arg[1..1 + end];
                    if !name.is_empty() && !name.contains('{') && !name.contains('$') {
                        out.push(name.to_string());
                    }
                }
            }
        }
    }
    out
}

fn find_enclosing_js_timeout_ms(
    toks: &[StructToken<'_>],
    scopes: &[FnScope],
    idx: usize,
    rel: &str,
    consts: &ConstTable,
) -> Option<u64> {
    let (s_open, s_close) = match innermost_scope(scopes, idx) {
        Some(sc) => (sc.open_brace + 1, sc.close_after.saturating_sub(1)),
        None => (0, toks.len()),
    };
    let mut min_ms: Option<u64> = None;
    for k in s_open..s_close {
        if is_ident(toks, k, "setTimeout") && is_punct(toks, k + 1, b'(') {
            let (args, _) = split_call_args(toks, k + 1);
            if args.len() >= 2 {
                let is_pure_resolve = args[0].1 == args[0].0 + 1
                    && matches!(as_ident(toks, args[0].0), Some("resolve" | "res"));
                if !is_pure_resolve {
                    if let (Some(ms), _) =
                        eval_js_timeout_slice(toks, args[1].0, args[1].1, rel, consts)
                    {
                        min_ms = Some(min_ms.map_or(ms, |p| p.min(ms)));
                    }
                }
            }
        }
    }
    min_ms
}

fn scan_js_bridges(
    rel: &str,
    toks: &[StructToken<'_>],
    consts: &ConstTable,
    acc: &mut BTreeMap<String, BridgeAcc>,
) {
    let n = toks.len();
    let scopes = collect_js_fn_scopes(toks);
    // Track local aliases like `const iosReloadHandler = win.webkit?.messageHandlers?.appReload;`
    let mut handler_aliases: BTreeMap<String, String> = BTreeMap::new();

    let mut i = 0usize;
    while i < n {
        // Detect alias assignment: `const/let/var <alias> = ... webkit.messageHandlers.<channel>`
        if matches!(as_ident(toks, i), Some("const" | "let" | "var")) {
            if let Some(alias) = as_ident(toks, i + 1) {
                if is_punct(toks, i + 2, b'=') {
                    let mut k = i + 3;
                    while k + 4 < n && !is_punct(toks, k, b';') && toks[k].line == toks[i].line {
                        if is_ident(toks, k, "webkit")
                            && is_punct(toks, k + 1, b'.')
                            && is_ident(toks, k + 2, "messageHandlers")
                            && is_punct(toks, k + 3, b'.')
                        {
                            if let Some(ch) = as_ident(toks, k + 4) {
                                handler_aliases.insert(alias.to_string(), ch.to_string());
                                break;
                            }
                        }
                        k += 1;
                    }
                }
            }
        }

        // 1. Direct `webkit.messageHandlers.<channel>.postMessage(`
        if is_ident(toks, i, "webkit")
            && is_punct(toks, i + 1, b'.')
            && is_ident(toks, i + 2, "messageHandlers")
            && is_punct(toks, i + 3, b'.')
        {
            if let Some(ch) = as_ident(toks, i + 4) {
                if is_punct(toks, i + 5, b'.')
                    && is_ident(toks, i + 6, "postMessage")
                    && is_punct(toks, i + 7, b'(')
                {
                    let ln = toks[i].line;
                    let entry = acc.entry(ch.to_string()).or_default();
                    entry.emitters.insert(format!("{rel}:{ln}"));
                    entry.record_line(ln);
                    if let Some(ms) = find_enclosing_js_timeout_ms(toks, &scopes, i, rel, consts) {
                        entry.record_timeout(ms);
                    }
                    i += 8;
                    continue;
                }
            }
        }

        // 2. Aliased `<alias>.postMessage(`
        if let Some(alias) = as_ident(toks, i) {
            if is_punct(toks, i + 1, b'.')
                && is_ident(toks, i + 2, "postMessage")
                && is_punct(toks, i + 3, b'(')
            {
                if let Some(ch) = handler_aliases.get(alias) {
                    let ln = toks[i].line;
                    let entry = acc.entry(ch.clone()).or_default();
                    entry.emitters.insert(format!("{rel}:{ln}"));
                    entry.record_line(ln);
                    if let Some(ms) = find_enclosing_js_timeout_ms(toks, &scopes, i, rel, consts) {
                        entry.record_timeout(ms);
                    }
                    i += 4;
                    continue;
                }
            }
        }

        // 3. `dispatchEvent(new CustomEvent('<name>', ...))`
        if is_ident(toks, i, "dispatchEvent") && is_punct(toks, i + 1, b'(') {
            let call_close = skip_balanced(toks, i + 1, b'(', b')');
            for k in (i + 2)..call_close {
                if is_ident(toks, k, "CustomEvent") && is_punct(toks, k + 1, b'(') {
                    if let Some(ch) = as_str(toks, k + 2) {
                        if !ch.is_empty() {
                            let ln = toks[i].line;
                            let entry = acc.entry(ch.to_string()).or_default();
                            entry.emitters.insert(format!("{rel}:{ln}"));
                            entry.record_line(ln);
                        }
                    }
                }
            }
        }

        // 4. `addEventListener('<custom_name>', ...)`
        if is_ident(toks, i, "addEventListener") && is_punct(toks, i + 1, b'(') {
            if let Some(ch) = as_str(toks, i + 2) {
                if !ch.is_empty() && !is_standard_dom_event(ch) {
                    let ln = toks[i].line;
                    let entry = acc.entry(ch.to_string()).or_default();
                    entry.receivers.insert(format!("{rel}:{ln}"));
                    entry.record_line(ln);
                }
            }
        }

        // 5. `cefQuery({ request: "<name>" ... })`
        if is_ident(toks, i, "cefQuery") && is_punct(toks, i + 1, b'(') {
            let call_close = skip_balanced(toks, i + 1, b'(', b')');
            for k in (i + 2)..call_close {
                if matches!(
                    as_ident(toks, k),
                    Some("request" | "channel" | "name" | "kind")
                ) && is_punct(toks, k + 1, b':')
                {
                    if let Some(ch) = as_str(toks, k + 2) {
                        if !ch.is_empty() {
                            let ln = toks[i].line;
                            let entry = acc.entry(ch.to_string()).or_default();
                            entry.emitters.insert(format!("{rel}:{ln}"));
                            entry.record_line(ln);
                            if let Some(ms) =
                                find_enclosing_js_timeout_ms(toks, &scopes, i, rel, consts)
                            {
                                entry.record_timeout(ms);
                            }
                        }
                    }
                }
            }
        }

        i += 1;
    }
}

fn inspect_swift_handler_body(
    toks: &[StructToken<'_>],
    start: usize,
    end: usize,
    named_closures: &[(String, usize, usize, usize)],
) -> (bool, bool) {
    let mut has_async = false;
    let mut has_fence = range_has_fence(toks, start, end);
    for k in start..end.min(toks.len()) {
        if let Some(id) = as_ident(toks, k) {
            if is_punct(toks, k + 1, b'(')
                && matches!(
                    id,
                    "removeData" | "dataTask" | "evaluateJavaScript" | "asyncAfter"
                )
            {
                has_async = true;
            }
            if id == "Task" && is_punct(toks, k + 1, b'{') {
                has_async = true;
            }
            if matches!(id, "completionHandler" | "completion") && is_punct(toks, k + 1, b':') {
                if let Some(cname) = as_ident(toks, k + 2) {
                    if let Some((_, c_open, c_close, _)) = named_closures
                        .iter()
                        .rev()
                        .find(|(nm, open, _, _)| nm == cname && *open < k)
                    {
                        if range_has_fence(toks, *c_open + 1, c_close.saturating_sub(1)) {
                            has_fence = true;
                        }
                    }
                }
            }
        }
    }
    (has_async, has_fence)
}

fn scan_swift_bridges(rel: &str, toks: &[StructToken<'_>], acc: &mut BTreeMap<String, BridgeAcc>) {
    let n = toks.len();
    let named_closures = collect_swift_named_closures(toks);
    // Track local string variables containing CustomEvent('...') for `evaluateJavaScript(js)`
    let mut custom_event_vars: BTreeMap<String, Vec<String>> = BTreeMap::new();

    // Find `userContentController` function ranges
    let mut ucc_ranges: Vec<(usize, usize)> = Vec::new();
    for i in 0..n {
        if is_ident(toks, i, "func") && is_ident(toks, i + 1, "userContentController") {
            let mut k = i + 2;
            while k < n && !is_punct(toks, k, b'{') {
                if is_punct(toks, k, b'(') {
                    k = skip_balanced(toks, k, b'(', b')');
                } else {
                    k += 1;
                }
            }
            if is_punct(toks, k, b'{') {
                let close_after = skip_balanced(toks, k, b'{', b'}');
                ucc_ranges.push((k, close_after));
            }
        }
    }

    let mut i = 0usize;
    while i < n {
        // Track `let js = "...CustomEvent('name'..."`
        if matches!(as_ident(toks, i), Some("let" | "var")) {
            if let Some(vname) = as_ident(toks, i + 1) {
                if is_punct(toks, i + 2, b'=') {
                    if let Some(s) = as_str(toks, i + 3) {
                        let evs = extract_custom_event_names_from_string(s);
                        if !evs.is_empty() {
                            custom_event_vars.insert(vname.to_string(), evs);
                        }
                    }
                }
            }
        }

        // 1. `message.name == "<channel>"`
        if is_ident(toks, i, "message")
            && is_punct(toks, i + 1, b'.')
            && is_ident(toks, i + 2, "name")
            && is_punct(toks, i + 3, b'=')
            && is_punct(toks, i + 4, b'=')
        {
            if let Some(ch) = as_str(toks, i + 5) {
                if !ch.is_empty() {
                    let ln = toks[i].line;
                    let mut body_start = i + 6;
                    while body_start < n
                        && !is_punct(toks, body_start, b'{')
                        && toks[body_start].line <= ln + 2
                    {
                        body_start += 1;
                    }
                    let (has_async, has_fence) = if is_punct(toks, body_start, b'{') {
                        let close_after = skip_balanced(toks, body_start, b'{', b'}');
                        inspect_swift_handler_body(
                            toks,
                            body_start + 1,
                            close_after.saturating_sub(1),
                            &named_closures,
                        )
                    } else {
                        (false, false)
                    };
                    let entry = acc.entry(ch.to_string()).or_default();
                    entry.receivers.insert(format!("{rel}:{ln}"));
                    entry.record_line(ln);
                    entry.native_async_op |= has_async;
                    entry.has_native_fence |= has_fence;
                }
            }
        }

        // 2. `case "<channel>"` inside `userContentController`
        if is_ident(toks, i, "case") && ucc_ranges.iter().any(|&(s, e)| i > s && i < e) {
            if let Some(ch) = as_str(toks, i + 1) {
                if !ch.is_empty() {
                    let ln = toks[i].line;
                    // Body runs until next `case`, `default`, or closing `}` at same brace depth
                    let mut body_start = i + 2;
                    while body_start < n && !is_punct(toks, body_start, b':') {
                        body_start += 1;
                    }
                    let mut k = body_start + 1;
                    let mut depth = 0usize;
                    while k < n {
                        if is_punct(toks, k, b'{') {
                            depth += 1;
                        } else if is_punct(toks, k, b'}') {
                            if depth == 0 {
                                break;
                            }
                            depth -= 1;
                        } else if depth == 0
                            && !(k > 0 && is_punct(toks, k - 1, b'.'))
                            && (is_ident(toks, k, "case")
                                || (is_ident(toks, k, "default") && is_punct(toks, k + 1, b':')))
                        {
                            break;
                        }
                        k += 1;
                    }
                    let (has_async, has_fence) =
                        inspect_swift_handler_body(toks, body_start + 1, k, &named_closures);
                    let entry = acc.entry(ch.to_string()).or_default();
                    entry.receivers.insert(format!("{rel}:{ln}"));
                    entry.record_line(ln);
                    entry.native_async_op |= has_async;
                    entry.has_native_fence |= has_fence;
                }
            }
        }

        // 3. `evaluateJavaScript(...CustomEvent('<name>'...)`
        if is_ident(toks, i, "evaluateJavaScript") && is_punct(toks, i + 1, b'(') {
            let call_close = skip_balanced(toks, i + 1, b'(', b')');
            let ln = toks[i].line;
            for k in (i + 2)..call_close.saturating_sub(1) {
                if let Some(s) = as_str(toks, k) {
                    for ev in extract_custom_event_names_from_string(s) {
                        let entry = acc.entry(ev).or_default();
                        entry.emitters.insert(format!("{rel}:{ln}"));
                        entry.record_line(ln);
                    }
                } else if let Some(vname) = as_ident(toks, k) {
                    if let Some(evs) = custom_event_vars.get(vname) {
                        for ev in evs {
                            let entry = acc.entry(ev.clone()).or_default();
                            entry.emitters.insert(format!("{rel}:{ln}"));
                            entry.record_line(ln);
                        }
                    }
                }
            }
        }

        i += 1;
    }
}

fn scan_rust_bridges(rel: &str, toks: &[StructToken<'_>], acc: &mut BTreeMap<String, BridgeAcc>) {
    let n = toks.len();
    let scopes = collect_rust_fn_scopes(toks);
    let mut i = 0usize;
    while i < n {
        if let Some(after_attr) = is_cfg_test_attr(toks, i) {
            i = skip_rust_item(toks, after_attr);
            continue;
        }
        // 1. Explicit registration calls: `register_handler("ch", ...)` / `on_message("ch", ...)` / `handle_cef_query("ch", ...)`
        if let Some(id) = as_ident(toks, i) {
            let lower = id.to_ascii_lowercase();
            if is_punct(toks, i + 1, b'(')
                && (lower.contains("register_handler")
                    || lower.contains("on_message")
                    || lower.contains("on_cef")
                    || lower.contains("register_bridge")
                    || lower.contains("handle_query"))
            {
                let call_close = skip_balanced(toks, i + 1, b'(', b')');
                if let Some(ch) = as_str(toks, i + 2) {
                    if !ch.is_empty() {
                        let ln = toks[i].line;
                        let entry = acc.entry(ch.to_string()).or_default();
                        entry.receivers.insert(format!("{rel}:{ln}"));
                        entry.record_line(ln);
                        entry.has_native_fence |= range_has_fence(toks, i + 2, call_close);
                    }
                }
            }
            // Rust JS emitters: `eval_js("...CustomEvent('ch'...")` / `execute_javascript(...)`
            if is_punct(toks, i + 1, b'(')
                && (lower.contains("eval_js") || lower.contains("execute_javascript"))
            {
                let call_close = skip_balanced(toks, i + 1, b'(', b')');
                let ln = toks[i].line;
                for k in (i + 2)..call_close {
                    if let Some(s) = as_str(toks, k) {
                        for ev in extract_custom_event_names_from_string(s) {
                            let entry = acc.entry(ev).or_default();
                            entry.emitters.insert(format!("{rel}:{ln}"));
                            entry.record_line(ln);
                        }
                    }
                }
            }
        }
        // 2. `match` arm `"<channel>" => ...` inside a function whose name mentions cef/bridge/ipc/query/handler
        if let Some(ch) = as_str(toks, i) {
            if is_punct(toks, i + 1, b'=') && is_punct(toks, i + 2, b'>') && !ch.is_empty() {
                if let Some(sc) = innermost_scope(&scopes, i) {
                    let fn_lower = sc.name.to_ascii_lowercase();
                    if fn_lower.contains("cef")
                        || fn_lower.contains("bridge")
                        || fn_lower.contains("ipc")
                        || fn_lower.contains("query")
                        || fn_lower.contains("message")
                        || fn_lower.contains("handler")
                    {
                        let ln = toks[i].line;
                        let arm_end = if is_punct(toks, i + 3, b'{') {
                            skip_balanced(toks, i + 3, b'{', b'}')
                        } else {
                            let mut k = i + 3;
                            while k < sc.close_after && !is_punct(toks, k, b',') {
                                k += 1;
                            }
                            k
                        };
                        let entry = acc.entry(ch.to_string()).or_default();
                        entry.receivers.insert(format!("{rel}:{ln}"));
                        entry.record_line(ln);
                        entry.has_native_fence |= range_has_fence(toks, i + 3, arm_end);
                        for k in (i + 3)..arm_end {
                            if matches!(as_ident(toks, k), Some("await" | "spawn" | "remove_data"))
                            {
                                entry.native_async_op = true;
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
}

pub fn extract_bridge_pairs_from_sources(
    entries: &[(&str, &str)],
) -> BTreeMap<EntityKey, EntitySig> {
    let mut parsed: Vec<(String, FileLang, Vec<StructToken<'_>>)> = Vec::new();
    for &(rel, text) in entries {
        if let Some(lang) = detect_file_lang(rel) {
            let style = match lang {
                FileLang::JsTs => LangStyle::CStyle,
                FileLang::Swift | FileLang::Rust => LangStyle::RustSwift,
            };
            parsed.push((rel.to_string(), lang, lexer::lex_structural(text, style)));
        }
    }
    let consts = ConstTable::build(&parsed);
    let mut acc: BTreeMap<String, BridgeAcc> = BTreeMap::new();
    for (rel, lang, toks) in &parsed {
        match lang {
            FileLang::JsTs => scan_js_bridges(rel, toks, &consts, &mut acc),
            FileLang::Swift => scan_swift_bridges(rel, toks, &mut acc),
            FileLang::Rust => scan_rust_bridges(rel, toks, &mut acc),
        }
    }
    let mut out = BTreeMap::new();
    for (ch, b) in acc {
        let has_emitter = !b.emitters.is_empty();
        let has_receiver = !b.receivers.is_empty();
        let kind = match (has_emitter, has_receiver) {
            (true, true) => "bridge_pair",
            (true, false) => "bridge_unpaired_emitter",
            (false, true) => "bridge_unpaired_receiver",
            (false, false) => continue,
        };
        let mut variants = Vec::new();
        if has_emitter {
            variants.push("emitter".to_string());
        }
        if has_receiver {
            variants.push("receiver".to_string());
        }
        if b.native_async_op {
            variants.push("native_async".to_string());
        }
        if b.has_native_fence {
            variants.push("native_fenced".to_string());
        }
        out.insert(
            EntityKey {
                rel_path: "bridge_pair".to_string(),
                symbol: ch.clone(),
            },
            EntitySig {
                kind: kind.to_string(),
                line: b.first_line.unwrap_or(1),
                variants,
                race: None,
                bridge: Some(BridgeMeta {
                    channel: ch,
                    has_emitter,
                    has_receiver,
                    emitters: b.emitters.into_iter().collect(),
                    receivers: b.receivers.into_iter().collect(),
                    js_timeout_ms: b.js_timeout_ms,
                    has_native_fence: b.has_native_fence,
                    native_async_op: b.native_async_op,
                }),
                metrics: None,
            },
        );
    }
    out
}

fn extract_bridge_pairs_universe(
    name: &str,
    files: &[PathBuf],
    source_bytes: &BTreeMap<PathBuf, Vec<u8>>,
    root: &Path,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) -> Result<(), String> {
    let mut owned: Vec<(String, &str)> = Vec::new();
    for path in files {
        let rel = normalize_rel_path(path, root);
        if detect_file_lang(&rel).is_none() {
            continue;
        }
        let bytes = source_bytes
            .get(path)
            .ok_or_else(|| format!("universe {name}: missing cached source {}", path.display()))?;
        let text = std::str::from_utf8(bytes)
            .map_err(|e| format!("universe {name}: invalid UTF-8 in {}: {e}", path.display()))?;
        owned.push((rel, text));
    }
    let refs: Vec<(&str, &str)> = owned.iter().map(|(r, t)| (r.as_str(), *t)).collect();
    *out = extract_bridge_pairs_from_sources(&refs);
    Ok(())
}

// ---------------------------------------------------------------------------
// Generic Law v2.3 extractors: `files` metrics, `exported_symbols`, `pattern_matches`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(source language classification for generic extractors)
enum GenericLang {
    TsJs,
    Rust,
    Swift,
    Python,
    Go,
    Other,
}

impl GenericLang {
    fn from_path(path: &Path) -> Self {
        let lower = path
            .file_name()
            .and_then(|s| s.to_str())
            .map(|s| s.to_ascii_lowercase())
            .unwrap_or_default();
        if [".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs", ".mts", ".cts"]
            .iter()
            .any(|ext| lower.ends_with(ext))
        {
            Self::TsJs
        } else if lower.ends_with(".rs") {
            Self::Rust
        } else if lower.ends_with(".swift") {
            Self::Swift
        } else if lower.ends_with(".py") {
            Self::Python
        } else if lower.ends_with(".go") {
            Self::Go
        } else {
            Self::Other
        }
    }
}

struct ExportedItem {
    symbol: String,
    kind: &'static str,
    start_line: usize,
    end_line: usize,
    is_function: bool,
    state_hooks: usize,
}

fn is_state_hook_ident(id: &str) -> bool {
    matches!(
        id,
        "useState"
            | "useReducer"
            | "useEffect"
            | "useLayoutEffect"
            | "useRef"
            | "useMemo"
            | "useCallback"
            | "State"
            | "StateObject"
            | "ObservedObject"
    )
}

fn count_hooks_in_tokens(toks: &[StructToken<'_>], start: usize, end: usize) -> usize {
    let mut count = 0usize;
    let limit = end.min(toks.len());
    for i in start..limit {
        if let Some(id) = as_ident(toks, i) {
            if (matches!(
                id,
                "useState"
                    | "useReducer"
                    | "useEffect"
                    | "useLayoutEffect"
                    | "useRef"
                    | "useMemo"
                    | "useCallback"
            ) && is_punct(toks, i + 1, b'('))
                || (i > start
                    && is_punct(toks, i - 1, b'@')
                    && matches!(id, "State" | "StateObject" | "ObservedObject"))
            {
                count += 1;
            }
        }
    }
    count
}

fn end_line_of_tok_range(
    toks: &[StructToken<'_>],
    start: usize,
    end_excl: usize,
    fallback: usize,
) -> usize {
    if end_excl > start && end_excl <= toks.len() {
        toks[end_excl - 1].line.max(fallback)
    } else {
        fallback
    }
}

fn scan_stmt_end(toks: &[StructToken<'_>], start: usize) -> usize {
    let n = toks.len();
    let mut i = start;
    while i < n {
        if is_punct(toks, i, b'{') {
            return skip_balanced(toks, i, b'{', b'}');
        }
        if is_punct(toks, i, b';') {
            return i + 1;
        }
        if i > start
            && toks[i].line > toks[i - 1].line
            && matches!(
                as_ident(toks, i),
                Some(
                    "export"
                        | "import"
                        | "function"
                        | "class"
                        | "interface"
                        | "type"
                        | "enum"
                        | "const"
                        | "let"
                        | "var"
                )
            )
        {
            return i;
        }
        i += 1;
    }
    n
}

fn scan_ts_js_exports(toks: &[StructToken<'_>]) -> (Vec<ExportedItem>, usize, usize) {
    let n = toks.len();
    let mut items = Vec::new();
    let mut total_functions = 0usize;
    let total_hooks = count_hooks_in_tokens(toks, 0, n);
    let mut brace_depth = 0usize;
    let mut i = 0usize;

    while i < n {
        if is_ident(toks, i, "function") || (is_punct(toks, i, b'=') && is_punct(toks, i + 1, b'>'))
        {
            total_functions += 1;
        }

        if brace_depth == 0 && is_ident(toks, i, "export") {
            let start_line = toks[i].line;
            let mut k = i + 1;
            let mut is_default = false;
            if is_ident(toks, k, "default") {
                is_default = true;
                k += 1;
            }
            if is_ident(toks, k, "declare") {
                k += 1;
            }
            if is_ident(toks, k, "abstract") || is_ident(toks, k, "async") {
                k += 1;
            }
            if is_ident(toks, k, "type") && is_punct(toks, k + 1, b'{') {
                k += 1;
            }

            // `export { Foo, Bar as Baz }`
            if is_punct(toks, k, b'{') {
                let end = skip_balanced(toks, k, b'{', b'}');
                let mut j = k + 1;
                while j < end.saturating_sub(1) {
                    if let Some(first_name) = as_ident(toks, j) {
                        if first_name == "type" {
                            j += 1;
                            continue;
                        }
                        let mut exported_name = first_name;
                        if is_ident(toks, j + 1, "as") {
                            if let Some(alias) = as_ident(toks, j + 2) {
                                exported_name = alias;
                                j += 3;
                            } else {
                                j += 1;
                            }
                        } else {
                            j += 1;
                        }
                        let end_line = end_line_of_tok_range(toks, i, end, start_line);
                        items.push(ExportedItem {
                            symbol: exported_name.to_string(),
                            kind: "ts_reexport",
                            start_line,
                            end_line,
                            is_function: false,
                            state_hooks: 0,
                        });
                    } else {
                        j += 1;
                    }
                }
                i = end;
                continue;
            }

            // `export const enum Name`
            if is_ident(toks, k, "const") && is_ident(toks, k + 1, "enum") {
                k += 1;
            }

            if let Some(kw) = as_ident(toks, k) {
                let matched_kind = match kw {
                    "function" => Some(("ts_export_fn", true)),
                    "class" => Some(("ts_export_class", false)),
                    "const" | "let" | "var" => Some(("ts_export_const", false)),
                    "type" => Some(("ts_export_type", false)),
                    "interface" => Some(("ts_export_interface", false)),
                    "enum" => Some(("ts_export_enum", false)),
                    _ => None,
                };
                if let Some((kind_tag, mut is_fn)) = matched_kind {
                    let sym_name = if let Some(id) = as_ident(toks, k + 1) {
                        id.to_string()
                    } else if is_default {
                        "default".to_string()
                    } else {
                        String::new()
                    };
                    if !sym_name.is_empty() {
                        let end = scan_stmt_end(toks, k + 1);
                        if !is_fn {
                            // Detect exported arrow component/function (`export const Foo = (...) => {`)
                            for j in (k + 1)..end.min(k + 24) {
                                if is_punct(toks, j, b'=') && is_punct(toks, j + 1, b'>') {
                                    is_fn = true;
                                    break;
                                }
                            }
                        }
                        let end_line = end_line_of_tok_range(toks, i, end, start_line);
                        let hooks = count_hooks_in_tokens(toks, i, end);
                        items.push(ExportedItem {
                            symbol: sym_name,
                            kind: kind_tag,
                            start_line,
                            end_line,
                            is_function: is_fn,
                            state_hooks: hooks,
                        });
                    }
                } else if is_default {
                    let end = scan_stmt_end(toks, k);
                    let end_line = end_line_of_tok_range(toks, i, end, start_line);
                    items.push(ExportedItem {
                        symbol: kw.to_string(),
                        kind: "ts_export_default",
                        start_line,
                        end_line,
                        is_function: false,
                        state_hooks: count_hooks_in_tokens(toks, i, end),
                    });
                }
            }
        }

        if is_punct(toks, i, b'{') {
            brace_depth += 1;
        } else if is_punct(toks, i, b'}') {
            brace_depth = brace_depth.saturating_sub(1);
        }
        i += 1;
    }

    (items, total_functions, total_hooks)
}

fn scan_rust_exports(toks: &[StructToken<'_>]) -> (Vec<ExportedItem>, usize, usize) {
    let n = toks.len();
    let mut items = Vec::new();
    let mut total_functions = 0usize;
    let mut i = 0usize;

    while i < n {
        if let Some(after_attr) = is_cfg_test_attr(toks, i) {
            i = skip_rust_item(toks, after_attr);
            continue;
        }
        if is_ident(toks, i, "fn") {
            total_functions += 1;
        }
        if is_ident(toks, i, "pub") {
            let start_line = toks[i].line;
            let mut k = i + 1;
            // Skip visibility restriction `pub(crate)` / `pub(super)` / `pub(in ...)`
            if is_punct(toks, k, b'(') {
                k = skip_balanced(toks, k, b'(', b')');
            }
            while matches!(as_ident(toks, k), Some("async" | "const" | "extern")) {
                k += 1;
                if matches!(toks.get(k).map(|t| &t.kind), Some(StructTokKind::Str(_))) {
                    k += 1;
                }
            }
            let kind_info = match as_ident(toks, k) {
                Some("fn") => Some(("rust_pub_fn", true)),
                Some("struct") => Some(("rust_pub_struct", false)),
                Some("enum") => Some(("rust_pub_enum", false)),
                Some("trait") => Some(("rust_pub_trait", false)),
                Some("type") => Some(("rust_pub_type", false)),
                Some("const") => Some(("rust_pub_const", false)),
                Some("static") => Some(("rust_pub_static", false)),
                Some("mod") => Some(("rust_pub_mod", false)),
                _ => None,
            };
            if let Some((kind_tag, is_fn)) = kind_info {
                if let Some(sym_name) = as_ident(toks, k + 1) {
                    let end = skip_rust_item(toks, k + 1);
                    let end_line = end_line_of_tok_range(toks, i, end, start_line);
                    items.push(ExportedItem {
                        symbol: sym_name.to_string(),
                        kind: kind_tag,
                        start_line,
                        end_line,
                        is_function: is_fn,
                        state_hooks: 0,
                    });
                }
            }
        }
        i += 1;
    }

    (items, total_functions, 0)
}

fn scan_swift_exports(toks: &[StructToken<'_>]) -> (Vec<ExportedItem>, usize, usize) {
    let n = toks.len();
    let mut items = Vec::new();
    let mut total_functions = 0usize;
    let total_hooks = count_hooks_in_tokens(toks, 0, n);
    let mut i = 0usize;

    while i < n {
        if is_ident(toks, i, "func") {
            total_functions += 1;
        }
        if matches!(as_ident(toks, i), Some("public" | "open")) {
            let start_line = toks[i].line;
            let mut k = i + 1;
            while k < n {
                if is_punct(toks, k, b'@') {
                    k += 2;
                    continue;
                }
                if matches!(
                    as_ident(toks, k),
                    Some(
                        "final"
                            | "indirect"
                            | "static"
                            | "override"
                            | "mutating"
                            | "nonisolated"
                            | "async"
                    )
                ) {
                    k += 1;
                    continue;
                }
                if is_ident(toks, k, "class")
                    && matches!(as_ident(toks, k + 1), Some("func" | "var" | "let"))
                {
                    k += 1;
                    continue;
                }
                break;
            }
            let kind_info = match as_ident(toks, k) {
                Some("func") => Some(("swift_pub_func", true)),
                Some("class") => Some(("swift_pub_class", false)),
                Some("struct") => Some(("swift_pub_struct", false)),
                Some("enum") => Some(("swift_pub_enum", false)),
                Some("protocol") => Some(("swift_pub_protocol", false)),
                Some("actor") => Some(("swift_pub_actor", false)),
                Some("typealias") => Some(("swift_pub_typealias", false)),
                Some("var") | Some("let") => Some(("swift_pub_prop", false)),
                _ => None,
            };
            if let Some((kind_tag, is_fn)) = kind_info {
                if let Some(sym_name) = as_ident(toks, k + 1) {
                    let end = scan_stmt_end(toks, k + 1);
                    let end_line = end_line_of_tok_range(toks, i, end, start_line);
                    let hooks = count_hooks_in_tokens(toks, i, end);
                    items.push(ExportedItem {
                        symbol: sym_name.to_string(),
                        kind: kind_tag,
                        start_line,
                        end_line,
                        is_function: is_fn,
                        state_hooks: hooks,
                    });
                }
            }
        }
        i += 1;
    }

    (items, total_functions, total_hooks)
}

fn scan_go_exports(toks: &[StructToken<'_>]) -> (Vec<ExportedItem>, usize, usize) {
    let n = toks.len();
    let mut items = Vec::new();
    let mut total_functions = 0usize;
    let mut brace_depth = 0usize;
    let mut i = 0usize;

    while i < n {
        if is_ident(toks, i, "func") {
            total_functions += 1;
        }
        if brace_depth == 0 {
            if is_ident(toks, i, "func") {
                let start_line = toks[i].line;
                let mut k = i + 1;
                if is_punct(toks, k, b'(') {
                    k = skip_balanced(toks, k, b'(', b')');
                }
                if let Some(name) = as_ident(toks, k) {
                    if name.bytes().next().is_some_and(|b| b.is_ascii_uppercase()) {
                        let end = scan_stmt_end(toks, k + 1);
                        let end_line = end_line_of_tok_range(toks, i, end, start_line);
                        items.push(ExportedItem {
                            symbol: name.to_string(),
                            kind: "go_export_func",
                            start_line,
                            end_line,
                            is_function: true,
                            state_hooks: 0,
                        });
                    }
                }
            } else if matches!(as_ident(toks, i), Some("type" | "var" | "const")) {
                let kw = as_ident(toks, i).unwrap();
                let start_line = toks[i].line;
                let kind_tag = match kw {
                    "type" => "go_export_type",
                    "const" => "go_export_const",
                    _ => "go_export_var",
                };
                if is_punct(toks, i + 1, b'(') {
                    let end = skip_balanced(toks, i + 1, b'(', b')');
                    let mut last_line = 0usize;
                    for j in (i + 2)..end.saturating_sub(1) {
                        if toks[j].line != last_line {
                            last_line = toks[j].line;
                            if let Some(name) = as_ident(toks, j) {
                                if name.bytes().next().is_some_and(|b| b.is_ascii_uppercase()) {
                                    items.push(ExportedItem {
                                        symbol: name.to_string(),
                                        kind: kind_tag,
                                        start_line: toks[j].line,
                                        end_line: toks[j].line,
                                        is_function: false,
                                        state_hooks: 0,
                                    });
                                }
                            }
                        }
                    }
                } else if let Some(name) = as_ident(toks, i + 1) {
                    if name.bytes().next().is_some_and(|b| b.is_ascii_uppercase()) {
                        let end = scan_stmt_end(toks, i + 2);
                        let end_line = end_line_of_tok_range(toks, i, end, start_line);
                        items.push(ExportedItem {
                            symbol: name.to_string(),
                            kind: kind_tag,
                            start_line,
                            end_line,
                            is_function: false,
                            state_hooks: 0,
                        });
                    }
                }
            }
        }
        if is_punct(toks, i, b'{') {
            brace_depth += 1;
        } else if is_punct(toks, i, b'}') {
            brace_depth = brace_depth.saturating_sub(1);
        }
        i += 1;
    }

    (items, total_functions, 0)
}

fn scan_python_exports(src: &str) -> (Vec<ExportedItem>, usize, usize) {
    let lines: Vec<&str> = src.lines().collect();
    let mut items = Vec::new();
    let mut total_functions = 0usize;
    let mut in_triple: Option<&str> = None;

    for (idx, raw) in lines.iter().enumerate() {
        let trimmed = raw.trim();
        if let Some(delim) = in_triple {
            if trimmed.contains(delim) {
                in_triple = None;
            }
            continue;
        }
        if trimmed.starts_with('#') || trimmed.is_empty() {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("\"\"\"") {
            if !rest.contains("\"\"\"") {
                in_triple = Some("\"\"\"");
            }
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("'''") {
            if !rest.contains("'''") {
                in_triple = Some("'''");
            }
            continue;
        }

        if trimmed.starts_with("def ") || trimmed.starts_with("async def ") {
            total_functions += 1;
        }

        // Top-level (zero leading indentation) public `def` / `async def` / `class`
        if raw.starts_with(' ') || raw.starts_with('\t') {
            continue;
        }
        let decl = if let Some(rest) = raw.strip_prefix("async def ") {
            Some(("py_export_fn", true, rest))
        } else if let Some(rest) = raw.strip_prefix("def ") {
            Some(("py_export_fn", true, rest))
        } else {
            raw.strip_prefix("class ")
                .map(|rest| ("py_export_class", false, rest))
        };
        if let Some((kind_tag, is_fn, rest)) = decl {
            let sym_end = rest
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            let sym = &rest[..sym_end];
            if !sym.is_empty() && !sym.starts_with('_') {
                let start_line = idx + 1;
                let mut end_line = start_line;
                for (j, next_line) in lines.iter().enumerate().skip(idx + 1) {
                    let nt = next_line.trim();
                    if nt.is_empty() || nt.starts_with('#') {
                        continue;
                    }
                    if next_line.starts_with(' ') || next_line.starts_with('\t') {
                        end_line = j + 1;
                    } else {
                        break;
                    }
                }
                items.push(ExportedItem {
                    symbol: sym.to_string(),
                    kind: kind_tag,
                    start_line,
                    end_line,
                    is_function: is_fn,
                    state_hooks: 0,
                });
            }
        }
    }

    (items, total_functions, 0)
}

fn scan_generic_file(path: &Path, text: &str) -> (Vec<ExportedItem>, EntityMetrics) {
    let total_lines = if text.is_empty() {
        0
    } else {
        text.lines().count()
    };
    let lang = GenericLang::from_path(path);
    let (items, total_functions, total_hooks) = match lang {
        GenericLang::TsJs => {
            let toks = lexer::lex_structural(text, LangStyle::CStyle);
            scan_ts_js_exports(&toks)
        }
        GenericLang::Rust => {
            let toks = lexer::lex_structural(text, LangStyle::RustSwift);
            scan_rust_exports(&toks)
        }
        GenericLang::Swift => {
            let toks = lexer::lex_structural(text, LangStyle::RustSwift);
            scan_swift_exports(&toks)
        }
        GenericLang::Go => {
            let toks = lexer::lex_structural(text, LangStyle::CStyle);
            scan_go_exports(&toks)
        }
        GenericLang::Python => scan_python_exports(text),
        GenericLang::Other => (Vec::new(), 0, 0),
    };
    let metrics = EntityMetrics {
        lines: total_lines,
        exports: items.len(),
        functions: total_functions,
        state_hooks: total_hooks,
    };
    (items, metrics)
}

pub fn compute_file_metrics(path: &Path, text: &str) -> EntityMetrics {
    let _ = is_state_hook_ident;
    scan_generic_file(path, text).1
}

pub fn extract_exported_symbols_file(
    rel: &str,
    path: &Path,
    text: &str,
    pattern: Option<&Pattern>,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) {
    let (items, file_metrics) = scan_generic_file(path, text);
    for item in items {
        if let Some(pat) = pattern {
            if !pat.is_match(&item.symbol) {
                continue;
            }
        }
        let span_lines = item.end_line.saturating_sub(item.start_line) + 1;
        out.insert(
            EntityKey {
                rel_path: rel.to_string(),
                symbol: item.symbol,
            },
            EntitySig::with_metrics(
                item.kind,
                item.start_line,
                EntityMetrics {
                    lines: span_lines,
                    exports: file_metrics.exports,
                    functions: usize::from(item.is_function),
                    state_hooks: item.state_hooks,
                },
            ),
        );
    }
}

/// Strip comments while preserving exact 1-based line structure and string literals,
/// so structural `pattern_matches` (e.g. routes, tool registrations) match real code
/// and ignore commented-out declarations.
fn strip_comments_preserving_lines(src: &str, style: LangStyle) -> String {
    let b = src.as_bytes();
    let n = b.len();
    let mut out = String::with_capacity(n);
    let mut i = 0usize;

    while i < n {
        let c = b[i];
        // Line comments
        if style == LangStyle::Hash && c == b'#' {
            while i < n && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if matches!(style, LangStyle::CStyle | LangStyle::RustSwift)
            && c == b'/'
            && i + 1 < n
            && b[i + 1] == b'/'
        {
            while i < n && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if style == LangStyle::SqlLean && c == b'-' && i + 1 < n && b[i + 1] == b'-' {
            while i < n && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comments
        if matches!(
            style,
            LangStyle::CStyle | LangStyle::RustSwift | LangStyle::SqlLean
        ) && c == b'/'
            && i + 1 < n
            && b[i + 1] == b'*'
        {
            i += 2;
            let mut depth = 1usize;
            while i < n && depth > 0 {
                if b[i] == b'\n' {
                    out.push('\n');
                    i += 1;
                } else if style == LangStyle::RustSwift
                    && b[i] == b'/'
                    && i + 1 < n
                    && b[i + 1] == b'*'
                {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'*' && i + 1 < n && b[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        // Quoted strings (copied verbatim so patterns like `router.get("/api")` match)
        if c == b'"' || (style == LangStyle::CStyle && c == b'`') || c == b'\'' {
            if c == b'\'' && style == LangStyle::RustSwift {
                let is_char_lit =
                    (i + 1 < n && b[i + 1] == b'\\') || (i + 2 < n && b[i + 2] == b'\'');
                if !is_char_lit {
                    out.push('\'');
                    i += 1;
                    continue;
                }
            }
            let q = c;
            let start = i;
            i += 1;
            while i < n {
                if b[i] == b'\\' && i + 1 < n {
                    i += 2;
                    continue;
                }
                if b[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push_str(&src[start..i]);
            continue;
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

pub fn extract_pattern_matches_file(
    rel: &str,
    path: &Path,
    text: &str,
    pattern: &Pattern,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) {
    let style = LangStyle::from_path(path);
    let cleaned = strip_comments_preserving_lines(text, style);
    let file_metrics = compute_file_metrics(path, text);

    for (idx, line) in cleaned.lines().enumerate() {
        if let Some((start, end)) = pattern.find(line) {
            let lineno = idx + 1;
            let matched = line[start..end].trim();
            let mut compact = String::with_capacity(matched.len().min(64));
            let mut prev_ws = false;
            for ch in matched.chars() {
                if ch.is_whitespace() {
                    if !prev_ws {
                        compact.push(' ');
                        prev_ws = true;
                    }
                } else {
                    compact.push(ch);
                    prev_ws = false;
                }
                if compact.len() >= 64 {
                    break;
                }
            }
            let symbol = if compact.is_empty() {
                format!("match@L{lineno}")
            } else {
                format!("{compact}@L{lineno}")
            };
            out.insert(
                EntityKey {
                    rel_path: rel.to_string(),
                    symbol,
                },
                EntitySig::with_metrics("pattern_match", lineno, file_metrics),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_rust_enums_and_stateful_structs_ignoring_comments_and_tests() {
        let src = r#"
// enum FakeCommentEnum { A, B }
/* enum FakeBlockEnum { X, Y } */

pub enum LeaseState {
    Idle,
    Acquired { holder: u64 },
    Revoked(String),
}

pub struct PureConfig {
    pub cap: usize,
}

pub struct Ledger {
    pub count: usize,
}

impl Ledger {
    pub fn advance(&mut self) {
        self.count += 1;
    }
}

pub struct AtomicGate {
    armed: std::sync::atomic::AtomicBool,
}

#[cfg(test)]
mod tests {
    enum TestOnlyEnum { One, Two }
}
"#;
        let mut out = BTreeMap::new();
        extract_rust_file("src/lease.rs", src, &mut out);

        assert!(out.contains_key(&EntityKey {
            rel_path: "src/lease.rs".into(),
            symbol: "LeaseState".into(),
        }));
        assert_eq!(
            out[&EntityKey {
                rel_path: "src/lease.rs".into(),
                symbol: "LeaseState".into(),
            }]
                .variants,
            vec!["Idle", "Acquired", "Revoked"]
        );
        assert!(out.contains_key(&EntityKey {
            rel_path: "src/lease.rs".into(),
            symbol: "Ledger".into(),
        }));
        assert!(out.contains_key(&EntityKey {
            rel_path: "src/lease.rs".into(),
            symbol: "AtomicGate".into(),
        }));
        assert!(!out.keys().any(|k| k.symbol == "PureConfig"));
        assert!(!out.keys().any(|k| k.symbol == "FakeCommentEnum"));
        assert!(!out.keys().any(|k| k.symbol == "FakeBlockEnum"));
        assert!(!out.keys().any(|k| k.symbol == "TestOnlyEnum"));
    }

    #[test]
    fn extracts_ts_enums_unions_and_coupled_booleans() {
        let src = r#"
// type FakeUnion = "a" | "b";
export type JobStatus = "queued" | "running" | "done";
export enum Mode { Fast, Safe }
export function Panel() {
    const [tab, setTab] = useState<"chat" | "files">("chat");
    const [a, setA] = useState(false);
    const [b, setB] = useState(false);
    const [c, setC] = useState(true);
    const [d, setD] = useState<boolean>(false);
    const [e, setE] = useState(false);
    return null;
}
"#;
        let mut out = BTreeMap::new();
        extract_ts_file("ui/panel.tsx", src, &mut out);

        assert_eq!(
            out[&EntityKey {
                rel_path: "ui/panel.tsx".into(),
                symbol: "JobStatus".into(),
            }]
                .variants,
            vec!["queued", "running", "done"]
        );
        assert_eq!(
            out[&EntityKey {
                rel_path: "ui/panel.tsx".into(),
                symbol: "Mode".into(),
            }]
                .variants,
            vec!["Fast", "Safe"]
        );
        assert_eq!(
            out[&EntityKey {
                rel_path: "ui/panel.tsx".into(),
                symbol: "Panel.tab".into(),
            }]
                .variants,
            vec!["chat", "files"]
        );
        assert_eq!(
            out[&EntityKey {
                rel_path: "ui/panel.tsx".into(),
                symbol: "Panel::coupled_booleans".into(),
            }]
                .variants,
            vec!["a", "b", "c", "d", "e"]
        );
        assert!(!out.keys().any(|k| k.symbol == "FakeUnion"));
    }

    #[test]
    fn extracts_swift_and_sql_state_machines() {
        let swift = r#"
// enum CommentOnly { case x, y }
public enum VoiceState: Equatable {
    case idle
    case listening(level: Double), transcribing
    case failed(String)
}
"#;
        let mut swift_out = BTreeMap::new();
        extract_swift_file("ios/Voice.swift", swift, &mut swift_out);
        assert_eq!(
            swift_out[&EntityKey {
                rel_path: "ios/Voice.swift".into(),
                symbol: "VoiceState".into(),
            }]
                .variants,
            vec!["idle", "listening", "transcribing", "failed"]
        );

        let ts_sql = r#"
const schema = `
  CREATE TABLE jobs (
    id TEXT PRIMARY KEY,
    status TEXT NOT NULL CHECK (status IN ('queued', 'running', 'failed'))
  );
`;
const q1 = `UPDATE runs SET phase = 'init' WHERE id = ?`;
const q2 = `UPDATE runs SET phase = 'settled' WHERE id = ?`;
"#;
        let mut sql_out = BTreeMap::new();
        extract_sql_file(
            "cloud/db.ts",
            Path::new("cloud/db.ts"),
            ts_sql,
            &mut sql_out,
        );
        assert_eq!(
            sql_out[&EntityKey {
                rel_path: "cloud/db.ts".into(),
                symbol: "sql_check.status".into(),
            }]
                .variants,
            vec!["queued", "running", "failed"]
        );
        assert_eq!(
            sql_out[&EntityKey {
                rel_path: "cloud/db.ts".into(),
                symbol: "runs.phase".into(),
            }]
                .variants,
            vec!["init", "settled"]
        );
    }

    #[test]
    fn extracts_files_with_per_file_metrics_across_languages() {
        let ts = r#"
// export function CommentedOut() {}
export function AlphaCard() {
  const [open, setOpen] = useState(false);
  return open;
}
export const helper = (x: number) => x + 1;
export { AlphaCard as PrimaryCard };
"#;
        let rs = r#"
pub struct Engine { x: usize }
pub fn run(e: &Engine) -> usize { e.x }
fn private_helper() {}
#[cfg(test)]
mod tests {
    pub fn test_only_fn() {}
}
"#;
        let swift = r#"
public struct StatusView {
    @State var visible = true
    public func render() {}
}
"#;
        let py = r#"
# def commented_fn(): pass
def compute_rollup(items):
    return len(items)

def _private_helper():
    return 0

class ReportBuilder:
    def build(self):
        return {}
"#;
        let go = r#"
package service

type Server struct{}
func NewServer() *Server { return &Server{} }
func (s *Server) Handle() {}
func internalHelper() {}
"#;

        let m_ts = compute_file_metrics(Path::new("ui/alpha.tsx"), ts);
        assert_eq!(m_ts.exports, 3);
        assert_eq!(m_ts.functions, 2);
        assert_eq!(m_ts.state_hooks, 1);
        assert!(m_ts.lines >= 7);

        let m_rs = compute_file_metrics(Path::new("src/engine.rs"), rs);
        assert_eq!(m_rs.exports, 2); // Engine + run (test_only_fn ignored!)
        assert_eq!(m_rs.functions, 2); // run + private_helper

        let m_sw = compute_file_metrics(Path::new("ios/StatusView.swift"), swift);
        assert_eq!(m_sw.exports, 2); // StatusView + render
        assert_eq!(m_sw.functions, 1);
        assert_eq!(m_sw.state_hooks, 1);

        let m_py = compute_file_metrics(Path::new("py/rollup.py"), py);
        assert_eq!(m_py.exports, 2); // compute_rollup + ReportBuilder
        assert_eq!(m_py.functions, 3);

        let m_go = compute_file_metrics(Path::new("go/server.go"), go);
        assert_eq!(m_go.exports, 3); // Server + NewServer + Handle
        assert_eq!(m_go.functions, 3);
    }

    #[test]
    fn extracts_exported_symbols_across_six_languages_with_optional_matching() {
        let mut all = BTreeMap::new();
        extract_exported_symbols_file(
            "ui/rollup.ts",
            Path::new("ui/rollup.ts"),
            "export function computeRollup() {\n  return 1;\n}\nexport const otherVal = 2;\n",
            None,
            &mut all,
        );
        extract_exported_symbols_file(
            "src/rollup.rs",
            Path::new("src/rollup.rs"),
            "pub fn build_rollup() -> i32 { 1 }\npub struct Config;\n",
            None,
            &mut all,
        );
        extract_exported_symbols_file(
            "ios/Rollup.swift",
            Path::new("ios/Rollup.swift"),
            "public final class RollupCalculator {}\n",
            None,
            &mut all,
        );
        extract_exported_symbols_file(
            "py/rollup.py",
            Path::new("py/rollup.py"),
            "def aggregate_rollup(xs):\n    return sum(xs)\ndef _ignored():\n    pass\n",
            None,
            &mut all,
        );
        extract_exported_symbols_file(
            "go/rollup.go",
            Path::new("go/rollup.go"),
            "package r\nfunc ComputeRollup() int { return 1 }\nfunc localOnly() {}\n",
            None,
            &mut all,
        );
        assert_eq!(all.len(), 7);

        let pat = Pattern::compile("(Rollup|rollup)").unwrap();
        let mut filtered = BTreeMap::new();
        extract_exported_symbols_file(
            "ui/rollup.ts",
            Path::new("ui/rollup.ts"),
            "export function computeRollup() {\n  return 1;\n}\nexport const otherVal = 2;\n",
            Some(&pat),
            &mut filtered,
        );
        assert_eq!(filtered.len(), 1);
        let sig = &filtered[&EntityKey {
            rel_path: "ui/rollup.ts".into(),
            symbol: "computeRollup".into(),
        }];
        let m = sig.metrics.unwrap();
        assert_eq!(m.lines, 3);
        assert_eq!(m.exports, 2); // enclosing file has 2 exports
    }

    #[test]
    fn extracts_pattern_matches_for_routes_and_tools_ignoring_comments() {
        let src = r#"
// router.get("/commented-out", noop);
/*
 * router.post("/also-commented", noop);
 */
router.get("/api/users", listUsers);
router.post("/api/orders", createOrder);
"#;
        let pat = Pattern::compile(r#"router\.(get|post)\("[^"]+""#).unwrap();
        let mut out = BTreeMap::new();
        extract_pattern_matches_file(
            "api/routes.ts",
            Path::new("api/routes.ts"),
            src,
            &pat,
            &mut out,
        );
        assert_eq!(out.len(), 2);
        let keys: Vec<String> = out.keys().map(|k| k.canonical_id()).collect();
        assert!(keys
            .iter()
            .any(|k| k.contains("/api/users") && k.contains("@L6")));
        assert!(keys
            .iter()
            .any(|k| k.contains("/api/orders") && k.contains("@L7")));
    }

    #[test]
    fn extract_universe_with_options_enforces_non_vacuity_unless_allow_empty() {
        let root = Path::new("/tmp");
        let p = PathBuf::from("/tmp/src/a.ts");
        let mut bytes = BTreeMap::new();
        bytes.insert(p.clone(), b"const x = 1;\n".to_vec());
        let pat = Pattern::compile("NoSuchSymbol").unwrap();

        let err = extract_universe_with_options(
            "syms",
            ExtractorKind::ExportedSymbols,
            Some(&pat),
            false,
            std::slice::from_ref(&p),
            &bytes,
            root,
        )
        .unwrap_err();
        assert!(err.contains("vacuous"), "{err}");

        let ok = extract_universe_with_options(
            "syms",
            ExtractorKind::ExportedSymbols,
            Some(&pat),
            true,
            &[p],
            &bytes,
            root,
        )
        .unwrap();
        assert!(ok.entities.is_empty());
    }
}
