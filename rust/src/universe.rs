//! Deterministic, comment- and string-safe closed-world universe extractors for
//! Law v2.1 (`universe <name> = extract <kind> from <sources>`).
//!
//! Pure Rust, zero external crates, O(N) linear scan over `lexer::lex_structural`.
//! Produces a canonically sorted `BTreeMap<EntityKey, EntitySig>` and a
//! deterministic SHA-256 universe digest.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::lexer::{self, LangStyle, StructTokKind, StructToken};
use crate::sha256::sha256_hex;

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(universe extractor kind tag)
pub enum ExtractorKind {
    Files,
    RustStateMachines,
    TsStateMachines,
    SwiftStateMachines,
    SqlStatusMachines,
}

impl ExtractorKind {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "files" => Some(Self::Files),
            "rust_state_machines" => Some(Self::RustStateMachines),
            "ts_state_machines" => Some(Self::TsStateMachines),
            "swift_state_machines" => Some(Self::SwiftStateMachines),
            "sql_status_machines" => Some(Self::SqlStatusMachines),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Files => "files",
            Self::RustStateMachines => "rust_state_machines",
            Self::TsStateMachines => "ts_state_machines",
            Self::SwiftStateMachines => "swift_state_machines",
            Self::SqlStatusMachines => "sql_status_machines",
        }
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
        } else {
            format!("{}::{}", self.rel_path, self.symbol)
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct EntitySig {
    pub kind: String,
    pub line: usize,
    pub variants: Vec<String>,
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
        lines.push(format!(
            "{}|{}|{}|{}",
            k.rel_path,
            k.symbol,
            sig.kind,
            sig.variants.join(",")
        ));
    }
    sha256_hex(lines.join("\n").as_bytes())
}

pub fn normalize_rel_path(path: &Path, root: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    rel.to_string_lossy().replace('\\', "/")
}

/// Extract a deterministic closed-world universe from resolved source files.
/// Enforces Axiom A1 (non-vacuous universe): fails if `|U| == 0`.
pub fn extract_universe(
    name: &str,
    kind: ExtractorKind,
    files: &[PathBuf],
    source_bytes: &BTreeMap<PathBuf, Vec<u8>>,
    root: &Path,
) -> Result<ExtractedUniverse, String> {
    let mut entities: BTreeMap<EntityKey, EntitySig> = BTreeMap::new();

    for path in files {
        let rel = normalize_rel_path(path, root);
        if kind == ExtractorKind::Files {
            entities.insert(
                EntityKey {
                    rel_path: rel.clone(),
                    symbol: rel,
                },
                EntitySig {
                    kind: "file".into(),
                    line: 1,
                    variants: Vec::new(),
                },
            );
            continue;
        }
        let bytes = source_bytes
            .get(path)
            .ok_or_else(|| format!("universe {name}: missing cached source {}", path.display()))?;
        let text = std::str::from_utf8(bytes)
            .map_err(|e| format!("universe {name}: invalid UTF-8 in {}: {e}", path.display()))?;

        match kind {
            ExtractorKind::Files => unreachable!(),
            ExtractorKind::RustStateMachines => extract_rust_file(&rel, text, &mut entities),
            ExtractorKind::TsStateMachines => extract_ts_file(&rel, text, &mut entities),
            ExtractorKind::SwiftStateMachines => extract_swift_file(&rel, text, &mut entities),
            ExtractorKind::SqlStatusMachines => extract_sql_file(&rel, path, text, &mut entities),
        }
    }

    if entities.is_empty() {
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

fn impl_block_has_mut_self(toks: &[StructToken<'_>], open_brace: usize, close_after: usize) -> bool {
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
            while k < body_end && !is_punct(toks, k, b'(') && !is_punct(toks, k, b'{') && !is_punct(toks, k, b';') {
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
                            EntitySig {
                                kind: "rust_enum".into(),
                                line,
                                variants,
                            },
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
                EntitySig {
                    kind: "rust_stateful_struct".into(),
                    line,
                    variants: Vec::new(),
                },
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
                    scope_stack.push((brace_depth + 1, fname.to_string(), toks[i].line, Vec::new()));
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
                            EntitySig {
                                kind: "ts_coupled_booleans".into(),
                                line: scope_line,
                                variants: bool_hooks,
                            },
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
                            EntitySig {
                                kind: "ts_enum".into(),
                                line,
                                variants,
                            },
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
                            EntitySig {
                                kind: "ts_string_union".into(),
                                line,
                                variants,
                            },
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
                                            EntitySig {
                                                kind: "ts_use_state_union".into(),
                                                line,
                                                variants,
                                            },
                                        );
                                    }
                                }
                            }
                            k = gen_end;
                        }
                        if is_punct(&toks, k, b'(') {
                            if matches!(as_ident(&toks, k + 1), Some("true" | "false"))
                                && is_punct(&toks, k + 2, b')')
                            {
                                is_bool_state = true;
                            }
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
                            EntitySig {
                                kind: "ts_use_reducer".into(),
                                line,
                                variants: Vec::new(),
                            },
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
            loop {
                let Some(cname) = as_ident(toks, i) else {
                    break;
                };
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
                            EntitySig {
                                kind: "swift_enum".into(),
                                line,
                                variants: cases,
                            },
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
                            EntitySig {
                                kind: "swift_stateful_type".into(),
                                line,
                                variants: Vec::new(),
                            },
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
                    for j in (i + 6)..end.saturating_sub(1) {
                        if let StructTokKind::Str(s) = &toks[j].kind {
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
                            EntitySig {
                                kind: "sql_type_enum".into(),
                                line: base_line + toks[i].line - 1,
                                variants,
                            },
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
                        for j in (k + 3)..in_end.saturating_sub(1) {
                            if let StructTokKind::Str(s) = &toks[j].kind {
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
                                EntitySig {
                                    kind: "sql_check_enum".into(),
                                    line: base_line + toks[i].line - 1,
                                    variants,
                                },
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
                                        let entry = update_vals
                                            .entry(key)
                                            .or_insert_with(|| (base_line + toks[i].line - 1, BTreeSet::new()));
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
                if upper.contains("CHECK") || upper.contains("CREATE TYPE") || upper.contains("UPDATE ") {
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
                EntitySig {
                    kind: "sql_status_transitions".into(),
                    line,
                    variants: vals.into_iter().collect(),
                },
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
        extract_sql_file("cloud/db.ts", Path::new("cloud/db.ts"), ts_sql, &mut sql_out);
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
}
