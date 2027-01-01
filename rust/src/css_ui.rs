//! Pure-Rust, zero-dependency static CSS & UI structural defect extractors for Law v2.
//!
//! Provides three first-class `extract <kind> from <sources>` extractors:
//! - `css_cascade_clobbers`: equal-specificity `(0, 1, 0)` cascade clobbers verified via
//!   TSX/JSX/HTML `className`/`class` co-occurrence or CSS modifier-before-base ordering.
//! - `css_blanket_important`: `!important` sizing/spacing/typography overrides on shared
//!   UI primitive selectors (`[role="dialog"]`, `[role="menu"]`, `[data-kit=`, `[data-kit-face]`,
//!   `[data-overlay-`), excluding `prefers-reduced-motion` and `.sr-only`/`.visually-hidden`.
//! - `css_inflated_mobile_icons`: mobile `@media (max-width <= 820px)` icon-only / close /
//!   stop / compact action buttons declaring painted box size `>= 40px` without being
//!   explicitly borderless/transparent (never flagging `::before`/`::after` hit expansion).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::universe::{normalize_rel_path, EntityKey, EntityMetrics, EntitySig};

fn css_file_metrics(text: &str) -> EntityMetrics {
    let lines = if text.is_empty() {
        0
    } else {
        text.as_bytes().iter().filter(|&&c| c == b'\n').count()
            + usize::from(!text.ends_with('\n'))
    };
    EntityMetrics {
        lines,
        exports: 0,
        functions: 0,
        state_hooks: 0,
    }
}

// ---------------------------------------------------------------------------
// Comment- & string-safe O(N) CSS parser
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct CssDecl {
    prop: String,
    value: String,
    important: bool,
    line: usize,
}

#[derive(Clone, Debug)]
struct CssRule {
    selectors: Vec<String>,
    decls: Vec<CssDecl>,
    line: usize,
    media_ctx: String,
    in_reduced_motion: bool,
    in_mobile_media: bool,
}

#[derive(Clone)]
struct MediaFrame {
    normalized_query: String,
    is_reduced_motion: bool,
    is_mobile: bool,
}

fn is_css_file(path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .map(|e| e.eq_ignore_ascii_case("css"))
        .unwrap_or(false)
}

fn is_markup_file(path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .map(|e| {
            matches!(
                e.to_ascii_lowercase().as_str(),
                "tsx" | "jsx" | "html" | "htm" | "vue" | "svelte"
            )
        })
        .unwrap_or(false)
}

/// Strip `/* ... */` CSS comments while preserving strings and exact newline counts.
fn strip_css_comments(src: &str) -> String {
    if !src.contains("/*") {
        return src.to_string();
    }
    let b = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut chunk_start = 0usize;
    let mut in_quote: Option<u8> = None;

    while i < b.len() {
        let c = b[i];
        if let Some(q) = in_quote {
            if c == b'\\' && i + 1 < b.len() {
                i += 2;
                continue;
            }
            if c == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }

        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            out.push_str(&src[chunk_start..i]);
            i += 2;
            out.push(' ');
            while i < b.len() {
                if b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/' {
                    i += 2;
                    break;
                }
                if b[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            chunk_start = i;
            continue;
        }

        if c == b'"' || c == b'\'' {
            in_quote = Some(c);
        }
        i += 1;
    }

    out.push_str(&src[chunk_start..]);
    out
}

fn normalize_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_ws = true;
    for ch in s.chars() {
        if ch.is_whitespace() {
            if !prev_ws {
                out.push(' ');
                prev_ws = true;
            }
        } else {
            out.push(ch);
            prev_ws = false;
        }
    }
    if out.ends_with(' ') {
        out.pop();
    }
    out
}

fn compact_selector(sel: &str, max_len: usize) -> String {
    let norm = normalize_ws(sel);
    if norm.len() <= max_len {
        return norm;
    }
    let mut cut = max_len.saturating_sub(3);
    while cut > 0 && !norm.is_char_boundary(cut) {
        cut -= 1;
    }
    format!("{}...", &norm[..cut])
}

/// Split a string by `delim` only at nesting depth 0 (outside `()`, `[]`, and quotes).
fn split_top_level(s: &str, delim: u8) -> Vec<String> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut in_quote: Option<u8> = None;

    while i < b.len() {
        let c = b[i];
        if let Some(q) = in_quote {
            if c == b'\\' && i + 1 < b.len() {
                i += 2;
                continue;
            }
            if c == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        match c {
            b'"' | b'\'' => in_quote = Some(c),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            _ if c == delim && paren == 0 && bracket == 0 => {
                let part = s[start..i].trim();
                if !part.is_empty() {
                    out.push(part.to_string());
                }
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        out.push(tail.to_string());
    }
    out
}

/// Split value into top-level whitespace-delimited tokens (preserving `(...)` calls intact).
fn split_top_level_ws(s: &str) -> Vec<String> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut paren = 0usize;
    let mut in_quote: Option<u8> = None;
    let mut start: Option<usize> = None;

    while i < b.len() {
        let c = b[i];
        if let Some(q) = in_quote {
            if c == b'\\' && i + 1 < b.len() {
                i += 2;
                continue;
            }
            if c == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if c == b'"' || c == b'\'' {
            if start.is_none() {
                start = Some(i);
            }
            in_quote = Some(c);
            i += 1;
            continue;
        }
        if c == b'(' {
            if start.is_none() {
                start = Some(i);
            }
            paren += 1;
            i += 1;
            continue;
        }
        if c == b')' {
            paren = paren.saturating_sub(1);
            i += 1;
            continue;
        }
        if c.is_ascii_whitespace() && paren == 0 {
            if let Some(st) = start.take() {
                out.push(s[st..i].to_string());
            }
        } else if start.is_none() {
            start = Some(i);
        }
        i += 1;
    }
    if let Some(st) = start {
        out.push(s[st..].to_string());
    }
    out
}

fn parse_px_value(raw: &str) -> Option<f64> {
    let s = raw.trim().to_ascii_lowercase();
    if let Some(num_str) = s.strip_suffix("px") {
        return num_str.trim().parse::<f64>().ok().filter(|v| v.is_finite());
    }
    if let Some(num_str) = s.strip_suffix("rem") {
        return num_str
            .trim()
            .parse::<f64>()
            .ok()
            .filter(|v| v.is_finite())
            .map(|v| v * 16.0);
    }
    None
}

fn format_px(v: f64) -> String {
    if (v - v.round()).abs() < 1e-6 {
        format!("{}", v.round() as i64)
    } else {
        let mut s = format!("{v:.2}");
        while s.ends_with('0') {
            s.pop();
        }
        if s.ends_with('.') {
            s.pop();
        }
        s
    }
}

/// Detect whether a `@media` query targets mobile viewports (`max-width <= 820px` or `width <= 820px`).
fn is_mobile_media_query(query: &str) -> bool {
    let lower = query.to_ascii_lowercase();
    // Look for `max-width: <val>`
    let mut search = lower.as_str();
    while let Some(idx) = search.find("max-width") {
        let rest = &search[idx + "max-width".len()..];
        let trimmed = rest.trim_start();
        if let Some(after_colon) = trimmed.strip_prefix(':') {
            let val_part = after_colon
                .split([')', ',', ';'])
                .next()
                .unwrap_or("")
                .trim();
            if let Some(px) = parse_px_value(val_part) {
                if px <= 820.0 {
                    return true;
                }
            }
        }
        search = rest;
    }

    // Also support CSS Media Queries Level 4 range syntax: `width <= 820px` or `width < 821px`
    let mut search2 = lower.as_str();
    while let Some(idx) = search2.find("width") {
        let before_ok = idx == 0
            || !search2.as_bytes()[idx - 1].is_ascii_alphanumeric()
                && search2.as_bytes()[idx - 1] != b'-';
        let rest = &search2[idx + "width".len()..];
        if before_ok {
            let trimmed = rest.trim_start();
            if let Some(after_op) = trimmed
                .strip_prefix("<=")
                .or_else(|| trimmed.strip_prefix('<'))
            {
                let val_part = after_op
                    .split([')', ',', ';'])
                    .next()
                    .unwrap_or("")
                    .trim();
                if let Some(px) = parse_px_value(val_part) {
                    if px <= 820.0 {
                        return true;
                    }
                }
            }
        }
        search2 = rest;
    }

    false
}

fn find_matching_brace(b: &[u8], open_idx: usize) -> usize {
    let mut i = open_idx + 1;
    let mut depth = 1usize;
    let mut in_quote: Option<u8> = None;
    while i < b.len() {
        let c = b[i];
        if let Some(q) = in_quote {
            if c == b'\\' && i + 1 < b.len() {
                i += 2;
                continue;
            }
            if c == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        match c {
            b'"' | b'\'' => in_quote = Some(c),
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
        i += 1;
    }
    b.len()
}

fn count_newlines(bytes: &[u8]) -> usize {
    bytes.iter().filter(|&&c| c == b'\n').count()
}

fn parse_declarations(body: &str, start_line: usize) -> Vec<CssDecl> {
    let b = body.as_bytes();
    let mut decls = Vec::new();
    let mut i = 0usize;
    let mut line = start_line;

    while i < b.len() {
        // Skip whitespace and stray semicolons
        while i < b.len() && (b[i].is_ascii_whitespace() || b[i] == b';') {
            if b[i] == b'\n' {
                line += 1;
            }
            i += 1;
        }
        if i >= b.len() {
            break;
        }

        let stmt_start = i;
        let stmt_line = line;
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut in_quote: Option<u8> = None;
        let mut hit_nested_block = false;

        while i < b.len() {
            let c = b[i];
            if c == b'\n' {
                line += 1;
            }
            if let Some(q) = in_quote {
                if c == b'\\' && i + 1 < b.len() {
                    if b[i + 1] == b'\n' {
                        line += 1;
                    }
                    i += 2;
                    continue;
                }
                if c == q {
                    in_quote = None;
                }
                i += 1;
                continue;
            }
            match c {
                b'"' | b'\'' => in_quote = Some(c),
                b'(' => paren += 1,
                b')' => paren = paren.saturating_sub(1),
                b'[' => bracket += 1,
                b']' => bracket = bracket.saturating_sub(1),
                b';' if paren == 0 && bracket == 0 => {
                    break;
                }
                b'{' if paren == 0 && bracket == 0 => {
                    // Skip nested block (CSS nesting or nested at-rule) safely
                    let close = find_matching_brace(b, i);
                    line += count_newlines(&b[i + 1..close.min(b.len())]);
                    i = (close + 1).min(b.len());
                    hit_nested_block = true;
                    break;
                }
                _ => {}
            }
            i += 1;
        }

        if hit_nested_block {
            continue;
        }

        let raw = body[stmt_start..i].trim();
        if i < b.len() && b[i] == b';' {
            i += 1;
        }
        if raw.is_empty() {
            continue;
        }
        let Some((prop_raw, val_raw)) = raw.split_once(':') else {
            continue;
        };
        let prop = prop_raw.trim().to_ascii_lowercase();
        if prop.is_empty() || prop.starts_with("--") {
            continue;
        }
        let (clean_val, important) = split_important(val_raw.trim());
        decls.push(CssDecl {
            prop,
            value: normalize_ws(clean_val),
            important,
            line: stmt_line,
        });
    }

    decls
}

fn split_important(val: &str) -> (&str, bool) {
    let trimmed = val.trim_end();
    let lower = trimmed.to_ascii_lowercase();
    if let Some(before_imp) = lower.strip_suffix("important") {
        let before_trim = before_imp.trim_end();
        if let Some(idx) = before_trim.strip_suffix('!').map(|s| s.len()) {
            return (trimmed[..idx].trim_end(), true);
        }
    }
    (trimmed, false)
}

fn parse_css_rules(src: &str) -> Vec<CssRule> {
    let cleaned = strip_css_comments(src);
    let mut rules = Vec::new();
    let mut media_stack: Vec<MediaFrame> = Vec::new();
    parse_css_block(&cleaned, 1, &mut media_stack, &mut rules);
    rules
}

fn parse_css_block(
    block: &str,
    start_line: usize,
    media_stack: &mut Vec<MediaFrame>,
    out: &mut Vec<CssRule>,
) {
    let b = block.as_bytes();
    let mut i = 0usize;
    let mut line = start_line;

    while i < b.len() {
        while i < b.len() && b[i].is_ascii_whitespace() {
            if b[i] == b'\n' {
                line += 1;
            }
            i += 1;
        }
        if i >= b.len() {
            break;
        }

        let prelude_start = i;
        let prelude_line = line;
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut in_quote: Option<u8> = None;
        let mut ended_with_brace = false;

        while i < b.len() {
            let c = b[i];
            if c == b'\n' {
                line += 1;
            }
            if let Some(q) = in_quote {
                if c == b'\\' && i + 1 < b.len() {
                    if b[i + 1] == b'\n' {
                        line += 1;
                    }
                    i += 2;
                    continue;
                }
                if c == q {
                    in_quote = None;
                }
                i += 1;
                continue;
            }
            match c {
                b'"' | b'\'' => in_quote = Some(c),
                b'(' => paren += 1,
                b')' => paren = paren.saturating_sub(1),
                b'[' => bracket += 1,
                b']' => bracket = bracket.saturating_sub(1),
                b'{' if paren == 0 && bracket == 0 => {
                    ended_with_brace = true;
                    break;
                }
                b';' if paren == 0 && bracket == 0 => {
                    break;
                }
                _ => {}
            }
            i += 1;
        }

        let prelude = block[prelude_start..i].trim();
        if !ended_with_brace {
            if i < b.len() && b[i] == b';' {
                i += 1;
            }
            continue;
        }

        let open_brace = i;
        let body_start_line = line;
        let close_brace = find_matching_brace(b, open_brace);
        let body = &block[open_brace + 1..close_brace.min(b.len())];
        line += count_newlines(body.as_bytes());
        i = (close_brace + 1).min(b.len());

        if prelude.is_empty() {
            continue;
        }

        if let Some(at_rest) = prelude.strip_prefix('@') {
            let at_name_end = at_rest
                .find(|c: char| c.is_whitespace() || c == '(')
                .unwrap_or(at_rest.len());
            let at_name = at_rest[..at_name_end].to_ascii_lowercase();
            let at_query = at_rest[at_name_end..].trim();

            if at_name == "media" {
                let norm_q = normalize_ws(&at_query.to_ascii_lowercase());
                let is_rm = norm_q.contains("prefers-reduced-motion");
                let is_mob = is_mobile_media_query(&norm_q);
                media_stack.push(MediaFrame {
                    normalized_query: norm_q,
                    is_reduced_motion: is_rm,
                    is_mobile: is_mob,
                });
                parse_css_block(body, body_start_line, media_stack, out);
                media_stack.pop();
            } else if matches!(
                at_name.as_str(),
                "supports" | "layer" | "container" | "scope" | "document"
            ) {
                parse_css_block(body, body_start_line, media_stack, out);
            }
            // Skip `@keyframes`, `@-webkit-keyframes`, `@font-face`, `@page`, `@property`, etc.
            continue;
        }

        let selectors = split_top_level(prelude, b',');
        if selectors.is_empty() {
            continue;
        }
        let decls = parse_declarations(body, body_start_line);
        if decls.is_empty() {
            continue;
        }

        let media_ctx = if media_stack.is_empty() {
            String::new()
        } else {
            media_stack
                .iter()
                .map(|m| m.normalized_query.as_str())
                .collect::<Vec<_>>()
                .join(" && ")
        };
        let in_reduced_motion = media_stack.iter().any(|m| m.is_reduced_motion);
        let in_mobile_media = media_stack.iter().any(|m| m.is_mobile);

        out.push(CssRule {
            selectors,
            decls,
            line: prelude_line,
            media_ctx,
            in_reduced_motion,
            in_mobile_media,
        });
    }
}

// ---------------------------------------------------------------------------
// Exact CSS Specificity (Selectors Level 4)
// ---------------------------------------------------------------------------

fn is_css_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'-' || b == b'_' || b >= 0x80
}

fn add_spec(a: (u32, u32, u32), b: (u32, u32, u32)) -> (u32, u32, u32) {
    (a.0 + b.0, a.1 + b.1, a.2 + b.2)
}

/// Compute exact CSS specificity `(id, class_attr_pseudo_class, type_pseudo_element)`.
pub fn css_specificity(selector: &str) -> (u32, u32, u32) {
    let s = selector.trim();
    let b = s.as_bytes();
    let mut i = 0usize;
    let mut spec = (0u32, 0u32, 0u32);

    while i < b.len() {
        let c = b[i];
        if c.is_ascii_whitespace() || matches!(c, b'>' | b'+' | b'~' | b'|') {
            i += 1;
            continue;
        }
        if c == b'*' {
            i += 1;
            continue;
        }
        if c == b'#' {
            i += 1;
            while i < b.len() && is_css_ident_char(b[i]) {
                i += 1;
            }
            spec.0 += 1;
            continue;
        }
        if c == b'.' {
            i += 1;
            while i < b.len() && is_css_ident_char(b[i]) {
                i += 1;
            }
            spec.1 += 1;
            continue;
        }
        if c == b'[' {
            // Skip attribute selector `[...]` respecting quotes
            i += 1;
            let mut in_q: Option<u8> = None;
            while i < b.len() {
                let ch = b[i];
                if let Some(q) = in_q {
                    if ch == b'\\' && i + 1 < b.len() {
                        i += 2;
                        continue;
                    }
                    if ch == q {
                        in_q = None;
                    }
                    i += 1;
                    continue;
                }
                if ch == b'"' || ch == b'\'' {
                    in_q = Some(ch);
                } else if ch == b']' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            spec.1 += 1;
            continue;
        }
        if c == b':' {
            let is_double = i + 1 < b.len() && b[i + 1] == b':';
            i += if is_double { 2 } else { 1 };
            let name_start = i;
            while i < b.len() && is_css_ident_char(b[i]) {
                i += 1;
            }
            let pname = s[name_start..i].to_ascii_lowercase();
            let mut arg_inner: Option<&str> = None;
            if i < b.len() && b[i] == b'(' {
                let arg_start = i + 1;
                let mut depth = 1usize;
                let mut in_q: Option<u8> = None;
                i += 1;
                while i < b.len() && depth > 0 {
                    let ch = b[i];
                    if let Some(q) = in_q {
                        if ch == b'\\' && i + 1 < b.len() {
                            i += 2;
                            continue;
                        }
                        if ch == q {
                            in_q = None;
                        }
                        i += 1;
                        continue;
                    }
                    match ch {
                        b'"' | b'\'' => in_q = Some(ch),
                        b'(' => depth += 1,
                        b')' => depth -= 1,
                        _ => {}
                    }
                    i += 1;
                }
                let arg_end = i.saturating_sub(1);
                if arg_end >= arg_start {
                    arg_inner = Some(&s[arg_start..arg_end]);
                }
            }

            if is_double
                || matches!(
                    pname.as_str(),
                    "before" | "after" | "first-line" | "first-letter"
                )
            {
                spec.2 += 1;
            } else if pname == "where" {
                // `:where(...)` contributes 0 specificity
            } else if matches!(pname.as_str(), "is" | "not" | "has" | "matches" | "-webkit-any") {
                if let Some(inner) = arg_inner {
                    let best = split_top_level(inner, b',')
                        .into_iter()
                        .map(|part| css_specificity(&part))
                        .max()
                        .unwrap_or((0, 0, 0));
                    spec = add_spec(spec, best);
                }
            } else {
                spec.1 += 1;
            }
            continue;
        }
        if is_css_ident_char(c) {
            while i < b.len() && is_css_ident_char(b[i]) {
                i += 1;
            }
            spec.2 += 1;
            continue;
        }
        i += 1;
    }

    spec
}

/// If `selector` is strictly a single class selector `.foo-bar` with specificity `(0, 1, 0)`,
/// return `Some("foo-bar")`.
fn single_class_name(selector: &str) -> Option<&str> {
    let s = selector.trim();
    let rest = s.strip_prefix('.')?;
    if rest.is_empty() {
        return None;
    }
    if rest
        .bytes()
        .all(|c| c.is_ascii_alphanumeric() || c == b'-' || c == b'_')
        && css_specificity(s) == (0, 1, 0)
    {
        Some(rest)
    } else {
        None
    }
}

/// Extract all simple class names referenced in a compound selector (e.g. `.a.b` -> `{"a", "b"}`).
fn extract_compound_classes(selector: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let b = selector.as_bytes();
    let mut i = 0usize;
    let mut in_bracket = 0usize;
    let mut in_quote: Option<u8> = None;

    while i < b.len() {
        let c = b[i];
        if let Some(q) = in_quote {
            if c == b'\\' && i + 1 < b.len() {
                i += 2;
                continue;
            }
            if c == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        match c {
            b'"' | b'\'' => in_quote = Some(c),
            b'[' => in_bracket += 1,
            b']' => in_bracket = in_bracket.saturating_sub(1),
            b'.' if in_bracket == 0 => {
                i += 1;
                let start = i;
                while i < b.len()
                    && (b[i].is_ascii_alphanumeric() || b[i] == b'-' || b[i] == b'_')
                {
                    i += 1;
                }
                if i > start {
                    out.insert(selector[start..i].to_string());
                }
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    out
}

// ---------------------------------------------------------------------------
// Markup `className` / `class` ordered co-occurrence scanner (TSX/JSX/HTML)
// ---------------------------------------------------------------------------

fn is_valid_class_token(tok: &str) -> bool {
    let b = tok.as_bytes();
    if b.is_empty() {
        return false;
    }
    if !(b[0].is_ascii_alphabetic() || b[0] == b'_' || b[0] == b'-') {
        return false;
    }
    b.iter()
        .all(|&c| c.is_ascii_alphanumeric() || c == b'-' || c == b'_')
}

fn push_class_tokens(raw: &str, out: &mut Vec<String>) {
    for tok in raw.split_whitespace() {
        if is_valid_class_token(tok) {
            out.push(tok.to_string());
        }
    }
}

/// Strip `// ...`, `/* ... */`, and `<!-- ... -->` comments from markup while respecting strings.
fn strip_markup_comments(src: &str) -> String {
    if !src.contains("//") && !src.contains("/*") && !src.contains("<!--") {
        return src.to_string();
    }
    let b = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut chunk_start = 0usize;
    let mut in_quote: Option<u8> = None;

    while i < b.len() {
        let c = b[i];
        if let Some(q) = in_quote {
            if c == b'\\' && i + 1 < b.len() {
                i += 2;
                continue;
            }
            if c == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }

        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            out.push_str(&src[chunk_start..i]);
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            chunk_start = i;
            continue;
        }
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            out.push_str(&src[chunk_start..i]);
            i += 2;
            out.push(' ');
            while i < b.len() {
                if b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/' {
                    i += 2;
                    break;
                }
                if b[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            chunk_start = i;
            continue;
        }
        if c == b'<' && b[i..].starts_with(b"<!--") {
            out.push_str(&src[chunk_start..i]);
            i += 4;
            out.push(' ');
            while i < b.len() {
                if b[i..].starts_with(b"-->") {
                    i += 3;
                    break;
                }
                if b[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            chunk_start = i;
            continue;
        }
        if matches!(c, b'"' | b'\'' | b'`') {
            in_quote = Some(c);
        }
        i += 1;
    }
    out.push_str(&src[chunk_start..]);
    out
}

/// Extract ordered `(base, modifier)` class co-occurrence pairs from `className="..."`,
/// `class="..."`, `className={'...'}`, and ``className={`base ${cond ? 'mod' : ''}`}``.
fn extract_markup_class_pairs(src: &str, pairs: &mut BTreeSet<(String, String)>) {
    if !src.contains("class") {
        return;
    }
    let cleaned = strip_markup_comments(src);
    let b = cleaned.as_bytes();
    let mut i = 0usize;

    while i < b.len() {
        if b[i] != b'c' {
            i += 1;
            continue;
        }
        // Match `className` or `class` preceded by a non-identifier boundary
        let attr_len = if b[i..].starts_with(b"className") {
            9usize
        } else if b[i..].starts_with(b"class") {
            5usize
        } else {
            i += 1;
            continue;
        };

        let left_ok = i == 0 || !is_css_ident_char(b[i - 1]);
        let after = i + attr_len;
        if !left_ok || after >= b.len() || is_css_ident_char(b[after]) {
            i += 1;
            continue;
        }

        let mut j = after;
        while j < b.len() && b[j].is_ascii_whitespace() {
            j += 1;
        }
        if j >= b.len() || b[j] != b'=' {
            i = after;
            continue;
        }
        j += 1;
        while j < b.len() && b[j].is_ascii_whitespace() {
            j += 1;
        }
        if j >= b.len() {
            break;
        }

        if b[j] == b'"' || b[j] == b'\'' {
            let q = b[j];
            j += 1;
            let start = j;
            while j < b.len() && b[j] != q {
                if b[j] == b'\\' && j + 1 < b.len() {
                    j += 2;
                    continue;
                }
                j += 1;
            }
            let content = &cleaned[start..j.min(b.len())];
            let mut toks = Vec::new();
            push_class_tokens(content, &mut toks);
            record_ordered_pairs(&toks, &[], pairs);
            i = (j + 1).min(b.len());
            continue;
        }

        if b[j] == b'{' {
            let close = find_matching_brace(b, j);
            let expr_body = &cleaned[j + 1..close.min(b.len())].trim();
            extract_jsx_class_expr(expr_body, pairs);
            i = (close + 1).min(b.len());
            continue;
        }

        i = after;
    }
}

fn record_ordered_pairs(
    static_toks: &[String],
    dynamic_toks: &[String],
    pairs: &mut BTreeSet<(String, String)>,
) {
    for a_idx in 0..static_toks.len() {
        for b_idx in (a_idx + 1)..static_toks.len() {
            if static_toks[a_idx] != static_toks[b_idx] {
                pairs.insert((static_toks[a_idx].clone(), static_toks[b_idx].clone()));
            }
        }
        for dyn_tok in dynamic_toks {
            if &static_toks[a_idx] != dyn_tok {
                pairs.insert((static_toks[a_idx].clone(), dyn_tok.clone()));
            }
        }
    }
}

fn extract_jsx_class_expr(expr: &str, pairs: &mut BTreeSet<(String, String)>) {
    let eb = expr.as_bytes();
    if eb.len() >= 2 && ((eb[0] == b'"' && eb[eb.len() - 1] == b'"') || (eb[0] == b'\'' && eb[eb.len() - 1] == b'\'')) {
        let mut toks = Vec::new();
        push_class_tokens(&expr[1..eb.len() - 1], &mut toks);
        record_ordered_pairs(&toks, &[], pairs);
        return;
    }
    if eb.len() >= 2 && eb[0] == b'`' && eb[eb.len() - 1] == b'`' {
        let inner = &expr[1..eb.len() - 1];
        let ib = inner.as_bytes();
        let mut static_toks = Vec::new();
        let mut dyn_toks = Vec::new();
        let mut i = 0usize;
        let mut seg_start = 0usize;

        while i < ib.len() {
            if ib[i] == b'\\' && i + 1 < ib.len() {
                i += 2;
                continue;
            }
            if ib[i] == b'$' && i + 1 < ib.len() && ib[i + 1] == b'{' {
                push_class_tokens(&inner[seg_start..i], &mut static_toks);
                let close = find_matching_brace(ib, i + 1);
                let interp = &inner[i + 2..close.min(ib.len())];
                extract_quoted_class_literals(interp, &mut dyn_toks);
                i = (close + 1).min(ib.len());
                seg_start = i;
                continue;
            }
            i += 1;
        }
        if seg_start < inner.len() {
            push_class_tokens(&inner[seg_start..], &mut static_toks);
        }
        record_ordered_pairs(&static_toks, &dyn_toks, pairs);
    }
}

fn extract_quoted_class_literals(expr: &str, out: &mut Vec<String>) {
    let b = expr.as_bytes();
    let mut i = 0usize;
    while i < b.len() {
        if b[i] == b'"' || b[i] == b'\'' {
            let q = b[i];
            i += 1;
            let st = i;
            while i < b.len() && b[i] != q {
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 2;
                    continue;
                }
                i += 1;
            }
            push_class_tokens(&expr[st..i.min(b.len())], out);
            i = (i + 1).min(b.len());
            continue;
        }
        i += 1;
    }
}

// ---------------------------------------------------------------------------
// 1. `css_cascade_clobbers`
// ---------------------------------------------------------------------------

fn is_clobber_tracked_prop(prop: &str) -> bool {
    matches!(
        prop,
        "align-items"
            | "justify-content"
            | "display"
            | "flex-direction"
            | "padding"
            | "height"
            | "max-height"
            | "min-height"
            | "width"
            | "max-width"
            | "border"
            | "background"
            | "color"
            | "text-align"
            | "overflow"
    )
}

fn is_modifier_suffix(suffix: &str) -> bool {
    matches!(
        suffix,
        "active"
            | "open"
            | "closed"
            | "compact"
            | "dense"
            | "expanded"
            | "collapsed"
            | "disabled"
            | "selected"
            | "checked"
            | "focused"
            | "error"
            | "fail"
            | "failed"
            | "success"
            | "warn"
            | "warning"
            | "danger"
            | "info"
            | "primary"
            | "secondary"
            | "ghost"
            | "muted"
            | "subtle"
            | "dark"
            | "light"
            | "mobile"
            | "desktop"
            | "inline"
            | "stacked"
            | "vertical"
            | "horizontal"
            | "wide"
            | "narrow"
            | "small"
            | "sm"
            | "lg"
            | "large"
            | "mini"
            | "full"
            | "flat"
            | "raised"
            | "bordered"
            | "borderless"
            | "sticky"
            | "fixed"
            | "hidden"
            | "visible"
            | "loading"
            | "empty"
            | "readonly"
    )
}

#[derive(Clone)]
struct ClassPropEntry {
    line: usize,
    value: String,
    important: bool,
}

pub fn extract_css_cascade_clobbers_universe(
    name: &str,
    files: &[PathBuf],
    source_bytes: &BTreeMap<PathBuf, Vec<u8>>,
    root: &Path,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) -> Result<(), String> {
    let mut markup_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    let mut has_markup_files = false;
    let mut css_files: Vec<&PathBuf> = Vec::new();

    for path in files {
        if is_css_file(path) {
            css_files.push(path);
        } else if is_markup_file(path) {
            has_markup_files = true;
            let bytes = source_bytes.get(path).ok_or_else(|| {
                format!("universe {name}: missing cached source {}", path.display())
            })?;
            let text = std::str::from_utf8(bytes).map_err(|e| {
                format!("universe {name}: invalid UTF-8 in {}: {e}", path.display())
            })?;
            extract_markup_class_pairs(text, &mut markup_pairs);
        }
    }

    for path in css_files {
        let rel = normalize_rel_path(path, root);
        let bytes = source_bytes.get(path).ok_or_else(|| {
            format!("universe {name}: missing cached source {}", path.display())
        })?;
        let text = std::str::from_utf8(bytes).map_err(|e| {
            format!("universe {name}: invalid UTF-8 in {}: {e}", path.display())
        })?;
        let file_metrics = css_file_metrics(text);
        let rules = parse_css_rules(text);

        // Group single-class `(0, 1, 0)` declarations by `(media_ctx, prop)` -> `class -> last entry`
        // Also track higher-specificity compound disambiguators `(media_ctx, prop)` -> list of class sets
        let mut by_ctx_prop: BTreeMap<(String, String), BTreeMap<String, ClassPropEntry>> =
            BTreeMap::new();
        let mut disambiguators: BTreeMap<(String, String), Vec<BTreeSet<String>>> = BTreeMap::new();

        for rule in &rules {
            for sel in &rule.selectors {
                if let Some(cls) = single_class_name(sel) {
                    for decl in &rule.decls {
                        if !is_clobber_tracked_prop(&decl.prop) {
                            continue;
                        }
                        let map = by_ctx_prop
                            .entry((rule.media_ctx.clone(), decl.prop.clone()))
                            .or_default();
                        map.insert(
                            cls.to_string(),
                            ClassPropEntry {
                                line: rule.line,
                                value: decl.value.clone(),
                                important: decl.important,
                            },
                        );
                    }
                } else if css_specificity(sel) > (0, 1, 0) {
                    let classes = extract_compound_classes(sel);
                    if classes.len() >= 2 {
                        for decl in &rule.decls {
                            if !is_clobber_tracked_prop(&decl.prop) {
                                continue;
                            }
                            disambiguators
                                .entry((rule.media_ctx.clone(), decl.prop.clone()))
                                .or_default()
                                .push(classes.clone());
                        }
                    }
                }
            }
        }

        for ((media_ctx, prop), class_map) in &by_ctx_prop {
            let disambig_sets = disambiguators.get(&(media_ctx.clone(), prop.clone()));
            let has_disambiguator = |a: &str, b: &str| -> bool {
                disambig_sets.is_some_and(|sets| {
                    sets.iter().any(|set| set.contains(a) && set.contains(b))
                })
            };

            let mut checked: BTreeSet<(String, String)> = BTreeSet::new();

            // Case A: Markup-verified ordered co-occurrence `className="... base ... modifier ..."`
            // where `.modifier` appears EARLIER in CSS than `.base` (so `.base` clobbers `.modifier`).
            for (base_cls, mod_cls) in &markup_pairs {
                let (Some(mod_entry), Some(base_entry)) =
                    (class_map.get(mod_cls), class_map.get(base_cls))
                else {
                    continue;
                };
                if mod_entry.line < base_entry.line
                    && !mod_entry.important
                    && mod_entry.value != base_entry.value
                    && !has_disambiguator(base_cls, mod_cls)
                    && checked.insert((mod_cls.clone(), base_cls.clone()))
                {
                    let symbol = format!(
                        "{rel}:L{}:.{mod_cls}<-.{base_cls}({prop})",
                        mod_entry.line
                    );
                    out.insert(
                        EntityKey {
                            rel_path: rel.clone(),
                            symbol,
                        },
                        EntitySig::with_metrics("css_cascade_clobber", mod_entry.line, file_metrics),
                    );
                }
            }

            // Case B: O(C log C) exact `base--mod` / `base-<mod_suffix>` modifier-before-base
            // (also catch explicit BEM `base--mod` before `base` even when markup files are present).
            for (mod_cls, mod_entry) in class_map {
                if mod_entry.important {
                    continue;
                }
                let mut candidates: Vec<&str> = Vec::new();
                if let Some((base, rem)) = mod_cls.rsplit_once("--") {
                    if !base.is_empty() && !rem.is_empty() {
                        candidates.push(base);
                    }
                }
                if !has_markup_files {
                    if let Some((base, suffix)) = mod_cls.rsplit_once('-') {
                        if base.contains('-') && is_modifier_suffix(suffix) {
                            candidates.push(base);
                        }
                    }
                }
                for base_cls in candidates {
                    let Some(base_entry) = class_map.get(base_cls) else {
                        continue;
                    };
                    if mod_entry.line < base_entry.line
                        && mod_entry.value != base_entry.value
                        && !has_disambiguator(base_cls, mod_cls)
                        && checked.insert((mod_cls.clone(), base_cls.to_string()))
                    {
                        let symbol = format!(
                            "{rel}:L{}:.{mod_cls}<-.{base_cls}({prop})",
                            mod_entry.line
                        );
                        out.insert(
                            EntityKey {
                                rel_path: rel.clone(),
                                symbol,
                            },
                            EntitySig::with_metrics(
                                "css_cascade_clobber",
                                mod_entry.line,
                                file_metrics,
                            ),
                        );
                    }
                }
            }
        }
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// 2. `css_blanket_important`
// ---------------------------------------------------------------------------

fn selector_has_class(sel: &str, class_name: &str) -> bool {
    let needle = format!(".{class_name}");
    let mut rest = sel;
    while let Some(idx) = rest.find(&needle) {
        let after = idx + needle.len();
        let right_ok = after >= rest.len() || !is_css_ident_char(rest.as_bytes()[after]);
        if right_ok {
            return true;
        }
        rest = &rest[after..];
    }
    false
}

fn is_a11y_utility_selector(sel: &str) -> bool {
    selector_has_class(sel, "sr-only") || selector_has_class(sel, "visually-hidden")
}

fn is_blanket_ui_selector(sel: &str) -> bool {
    if is_a11y_utility_selector(sel) {
        return false;
    }
    let lower = sel.to_ascii_lowercase();
    lower.contains("[role=\"dialog\"]")
        || lower.contains("[role='dialog']")
        || lower.contains("[role=\"menu\"]")
        || lower.contains("[role='menu']")
        || lower.contains("[data-kit=")
        || lower.contains("[data-kit-face]")
        || lower.contains("[data-kit-face=")
        || lower.contains("[data-overlay-")
}

fn is_blanket_important_prop(prop: &str) -> bool {
    matches!(
        prop,
        "width"
            | "height"
            | "min-width"
            | "min-height"
            | "max-height"
            | "font-size"
            | "padding"
            | "padding-top"
            | "padding-right"
            | "padding-bottom"
            | "padding-left"
            | "padding-inline"
            | "padding-block"
            | "margin"
            | "margin-top"
            | "margin-right"
            | "margin-bottom"
            | "margin-left"
            | "margin-inline"
            | "margin-block"
    )
}

pub fn extract_css_blanket_important_universe(
    name: &str,
    files: &[PathBuf],
    source_bytes: &BTreeMap<PathBuf, Vec<u8>>,
    root: &Path,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) -> Result<(), String> {
    for path in files {
        if !is_css_file(path) {
            continue;
        }
        let rel = normalize_rel_path(path, root);
        let bytes = source_bytes.get(path).ok_or_else(|| {
            format!("universe {name}: missing cached source {}", path.display())
        })?;
        let text = std::str::from_utf8(bytes).map_err(|e| {
            format!("universe {name}: invalid UTF-8 in {}: {e}", path.display())
        })?;
        let file_metrics = css_file_metrics(text);
        let rules = parse_css_rules(text);

        for rule in &rules {
            if rule.in_reduced_motion {
                continue;
            }
            let Some(matching_sel) = rule.selectors.iter().find(|s| is_blanket_ui_selector(s))
            else {
                continue;
            };
            let compact = compact_selector(matching_sel, 56);
            for decl in &rule.decls {
                if !decl.important || !is_blanket_important_prop(&decl.prop) {
                    continue;
                }
                let symbol = format!("{rel}:L{}:{compact}({} !important)", decl.line, decl.prop);
                out.insert(
                    EntityKey {
                        rel_path: rel.clone(),
                        symbol,
                    },
                    EntitySig::with_metrics("css_blanket_important", decl.line, file_metrics),
                );
            }
        }
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// 3. `css_inflated_mobile_icons`
// ---------------------------------------------------------------------------

fn is_pseudo_hit_expansion(sel: &str) -> bool {
    let lower = sel.to_ascii_lowercase();
    lower.contains("::before")
        || lower.contains("::after")
        || lower.contains(":before")
        || lower.contains(":after")
}

fn is_mobile_icon_button_selector(sel: &str) -> bool {
    if is_pseudo_hit_expansion(sel) {
        return false;
    }
    let lower = sel.to_ascii_lowercase();
    lower.contains("icon-btn")
        || lower.contains("icon-button")
        || lower.contains("stop-btn")
        || lower.contains("close-btn")
        || lower.contains("close-button")
        || lower.contains("[data-icon-only=\"true\"]")
        || lower.contains("[data-icon-only='true']")
        || lower.contains("action-icon")
}

fn is_interactive_pseudo_state(sel: &str) -> bool {
    let lower = sel.to_ascii_lowercase();
    lower.contains(":hover")
        || lower.contains(":active")
        || lower.contains(":focus")
        || lower.contains(":disabled")
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PaintVis {
    Unspecified,
    Transparent,
    Visible,
}

#[derive(Clone, Copy, Debug)]
struct PaintState {
    border: PaintVis,
    background: PaintVis,
}

impl Default for PaintState {
    fn default() -> Self {
        Self {
            border: PaintVis::Unspecified,
            background: PaintVis::Unspecified,
        }
    }
}

fn is_transparent_bg_value(val: &str) -> bool {
    let lower = val.trim().to_ascii_lowercase();
    if matches!(lower.as_str(), "transparent" | "none" | "initial" | "unset") {
        return true;
    }
    let compact: String = lower.chars().filter(|c| !c.is_whitespace()).collect();
    compact == "rgba(0,0,0,0)" || compact == "rgb(0,0,0,0)" || compact == "rgb(000/0)"
}

fn is_borderless_value(prop: &str, val: &str) -> bool {
    let lower = val.trim().to_ascii_lowercase();
    match prop {
        "border" | "border-top" | "border-right" | "border-bottom" | "border-left" => {
            if matches!(lower.as_str(), "0" | "0px" | "none" | "transparent" | "hidden") {
                return true;
            }
            let toks = split_top_level_ws(&lower);
            toks.iter().any(|t| {
                matches!(
                    t.as_str(),
                    "0" | "0px" | "none" | "hidden" | "transparent"
                )
            })
        }
        "border-width" => matches!(lower.as_str(), "0" | "0px"),
        "border-style" => matches!(lower.as_str(), "none" | "hidden"),
        "border-color" => is_transparent_bg_value(&lower),
        _ => false,
    }
}

fn apply_decls_to_paint(decls: &[CssDecl], state: &mut PaintState) {
    for d in decls {
        match d.prop.as_str() {
            "border" | "border-width" | "border-style" | "border-color" => {
                if is_borderless_value(&d.prop, &d.value) {
                    state.border = PaintVis::Transparent;
                } else {
                    state.border = PaintVis::Visible;
                }
            }
            "background" | "background-color" => {
                if is_transparent_bg_value(&d.value) {
                    state.background = PaintVis::Transparent;
                } else {
                    state.background = PaintVis::Visible;
                }
            }
            _ => {}
        }
    }
}

fn max_box_size_px(decls: &[CssDecl]) -> Option<f64> {
    let mut best: Option<f64> = None;
    for d in decls {
        if matches!(
            d.prop.as_str(),
            "width" | "min-width" | "height" | "min-height"
        ) {
            if let Some(px) = parse_px_value(&d.value) {
                best = Some(match best {
                    Some(prev) => prev.max(px),
                    None => px,
                });
            }
        }
    }
    best
}

pub fn extract_css_inflated_mobile_icons_universe(
    name: &str,
    files: &[PathBuf],
    source_bytes: &BTreeMap<PathBuf, Vec<u8>>,
    root: &Path,
    out: &mut BTreeMap<EntityKey, EntitySig>,
) -> Result<(), String> {
    for path in files {
        if !is_css_file(path) {
            continue;
        }
        let rel = normalize_rel_path(path, root);
        let bytes = source_bytes.get(path).ok_or_else(|| {
            format!("universe {name}: missing cached source {}", path.display())
        })?;
        let text = std::str::from_utf8(bytes).map_err(|e| {
            format!("universe {name}: invalid UTF-8 in {}: {e}", path.display())
        })?;
        let file_metrics = css_file_metrics(text);
        let rules = parse_css_rules(text);

        // First pass: collect top-level base paint state per class name & per normalized selector
        let mut base_class_paint: BTreeMap<String, PaintState> = BTreeMap::new();
        let mut base_sel_paint: BTreeMap<String, PaintState> = BTreeMap::new();
        for rule in &rules {
            if !rule.media_ctx.is_empty() {
                continue;
            }
            for sel in &rule.selectors {
                if is_pseudo_hit_expansion(sel) || is_interactive_pseudo_state(sel) {
                    continue;
                }
                let norm = normalize_ws(sel);
                apply_decls_to_paint(&rule.decls, base_sel_paint.entry(norm).or_default());
                if let Some(cls) = single_class_name(sel) {
                    apply_decls_to_paint(
                        &rule.decls,
                        base_class_paint.entry(cls.to_string()).or_default(),
                    );
                }
            }
        }

        // Second pass: inspect mobile `@media (max-width <= 820px)` rules
        for rule in &rules {
            if !rule.in_mobile_media {
                continue;
            }
            let Some(max_px) = max_box_size_px(&rule.decls) else {
                continue;
            };
            if max_px < 40.0 {
                continue;
            }

            for sel in &rule.selectors {
                if !is_mobile_icon_button_selector(sel) {
                    continue;
                }
                let lower_sel = sel.to_ascii_lowercase();
                let targets_kit_face = lower_sel.contains("[data-kit-face]");

                let mut effective = PaintState::default();
                let norm = normalize_ws(sel);
                if let Some(&st) = base_sel_paint.get(&norm) {
                    effective = st;
                }
                // Merge base state from any icon/close/stop class token in the selector
                for cls in extract_compound_classes(sel) {
                    if let Some(&st) = base_class_paint.get(&cls) {
                        if st.border != PaintVis::Unspecified {
                            effective.border = st.border;
                        }
                        if st.background != PaintVis::Unspecified {
                            effective.background = st.background;
                        }
                    }
                }
                apply_decls_to_paint(&rule.decls, &mut effective);

                let explicitly_borderless_transparent = effective.border == PaintVis::Transparent
                    && effective.background == PaintVis::Transparent;
                let has_visible_paint =
                    effective.border == PaintVis::Visible || effective.background == PaintVis::Visible;

                let is_inflated = if targets_kit_face {
                    !explicitly_borderless_transparent
                } else {
                    has_visible_paint
                };

                if is_inflated {
                    let compact = compact_selector(sel, 56);
                    let px_str = format_px(max_px);
                    let symbol = format!("{rel}:L{}:{compact}({px_str}px)", rule.line);
                    out.insert(
                        EntityKey {
                            rel_path: rel.clone(),
                            symbol,
                        },
                        EntitySig::with_metrics("css_inflated_mobile_icon", rule.line, file_metrics),
                    );
                }
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contract;
    use crate::ratchet;
    use std::fs;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn make_temp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("law_css_ui_{tag}_{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn computes_exact_css_specificity() {
        assert_eq!(css_specificity(".mahi-opt-a-nowbar-row"), (0, 1, 0));
        assert_eq!(
            css_specificity(".mahi-opt-a-nowbar-row.mahi-opt-a-build-fail-row"),
            (0, 2, 0)
        );
        assert_eq!(
            css_specificity("#root .card[data-open=\"true\"]:hover::before"),
            (1, 3, 1)
        );
        assert_eq!(
            css_specificity(":where([role=\"dialog\"]) button"),
            (0, 0, 1)
        );
        assert_eq!(
            css_specificity(":is([role=\"dialog\"], form.plain) input"),
            (0, 1, 2)
        );
    }

    #[test]
    fn catches_mahi_cascade_clobber_and_passes_when_fixed() {
        let tmp = make_temp_dir("cascade_clobber");
        let repo = tmp.join("repo");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("ui")).unwrap();
        fs::create_dir_all(&specs).unwrap();

        // Exact Mahi defect: `.mahi-opt-a-build-fail-row` before `.mahi-opt-a-nowbar-row`
        fs::write(
            repo.join("ui/views.css"),
            r#"
/* Commented clobber must be ignored:
.mahi-opt-a-build-fail-row { align-items: stretch; }
*/
.mahi-opt-a-build-fail-row {
  flex-direction: column;
  align-items: stretch;
  padding: 8px 12px;
}
.mahi-opt-a-nowbar-row {
  display: flex;
  align-items: center;
  padding: 6px 12px;
}
"#,
        )
        .unwrap();
        fs::write(
            repo.join("ui/run-strip-panels.tsx"),
            r#"
export function FailRow() {
  return <div className="mahi-opt-a-nowbar-row mahi-opt-a-build-fail-row" />;
}
"#,
        )
        .unwrap();

        let law_path = specs.join("css_clobbers.law");
        fs::write(
            &law_path,
            r#"law CssClobbersTest
abi contract

sources ui = "ui/*.css" | "ui/*.tsx"

universe clobbers = extract css_cascade_clobbers from ui

singularity zero_clobbers on clobbers
    max_count 0

ratchet clobber_budget = universe_size(clobbers) == 0
reject clobber_budget: universe_size(clobbers) = 1
"#,
        )
        .unwrap();

        // Must fail and report deterministic match IDs for align-items & padding
        let err = contract::verify(&law_path, Some(&repo), None, None, false).unwrap_err();
        assert!(
            err.contains("ui/views.css:L5:.mahi-opt-a-build-fail-row<-.mahi-opt-a-nowbar-row(align-items)"),
            "unexpected error: {err}"
        );
        assert!(
            err.contains("ui/views.css:L5:.mahi-opt-a-build-fail-row<-.mahi-opt-a-nowbar-row(padding)"),
            "unexpected error: {err}"
        );

        // Fix 1: compound selector `.mahi-opt-a-nowbar-row.mahi-opt-a-build-fail-row` (specificity 0,2,0)
        fs::write(
            repo.join("ui/views.css"),
            r#"
.mahi-opt-a-nowbar-row.mahi-opt-a-build-fail-row {
  flex-direction: column;
  align-items: stretch;
  padding: 8px 12px;
}
.mahi-opt-a-nowbar-row {
  display: flex;
  align-items: center;
  padding: 6px 12px;
}
"#,
        )
        .unwrap();
        let ok1 = contract::verify(&law_path, Some(&repo), None, None, false).unwrap();
        assert_eq!(ok1.as_obj().unwrap()["implementation"].as_str(), Some("verified"));

        // Fix 2: declare `.mahi-opt-a-build-fail-row` AFTER `.mahi-opt-a-nowbar-row`
        fs::write(
            repo.join("ui/views.css"),
            r#"
.mahi-opt-a-nowbar-row {
  display: flex;
  align-items: center;
  padding: 6px 12px;
}
.mahi-opt-a-build-fail-row {
  flex-direction: column;
  align-items: stretch;
  padding: 8px 12px;
}
"#,
        )
        .unwrap();
        let ok2 = contract::verify(&law_path, Some(&repo), None, None, false).unwrap();
        assert_eq!(ok2.as_obj().unwrap()["implementation"].as_str(), Some("verified"));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn catches_cascade_clobbers_in_template_literals_and_css_only_bem() {
        let tmp = make_temp_dir("cascade_bem");
        let repo = tmp.join("repo");
        fs::create_dir_all(repo.join("ui")).unwrap();

        // Template literal co-occurrence + BEM modifier-before-base
        fs::write(
            repo.join("ui/styles.css"),
            r#"
.mahi-card--compact {
  padding: 4px;
}
.mahi-card {
  padding: 12px;
}
.mahi-row-special {
  display: block;
}
.mahi-row-base {
  display: flex;
}
"#,
        )
        .unwrap();
        fs::write(
            repo.join("ui/comp.tsx"),
            r#"
export const Comp = ({ special }: { special: boolean }) => (
  <div className={`mahi-row-base ${special ? 'mahi-row-special' : 'mahi-row-other'}`} />
);
"#,
        )
        .unwrap();

        let css_path = fs::canonicalize(repo.join("ui/styles.css")).unwrap();
        let tsx_path = fs::canonicalize(repo.join("ui/comp.tsx")).unwrap();
        let canon_root = fs::canonicalize(&repo).unwrap();
        let mut bytes = BTreeMap::new();
        bytes.insert(css_path.clone(), fs::read(&css_path).unwrap());
        bytes.insert(tsx_path.clone(), fs::read(&tsx_path).unwrap());

        let mut out = BTreeMap::new();
        extract_css_cascade_clobbers_universe(
            "clobbers",
            &[css_path.clone(), tsx_path],
            &bytes,
            &canon_root,
            &mut out,
        )
        .unwrap();
        let ids: Vec<String> = out.keys().map(EntityKey::canonical_id).collect();
        assert!(
            ids.iter()
                .any(|id| id == "ui/styles.css:L2:.mahi-card--compact<-.mahi-card(padding)"),
            "expected BEM clobber in {ids:?}"
        );
        assert!(
            ids.iter()
                .any(|id| id == "ui/styles.css:L8:.mahi-row-special<-.mahi-row-base(display)"),
            "expected template-literal clobber in {ids:?}"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn catches_mahi_blanket_important_and_ignores_reduced_motion_and_sr_only() {
        let tmp = make_temp_dir("blanket_important");
        let repo = tmp.join("repo");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("ui")).unwrap();
        fs::create_dir_all(&specs).unwrap();

        fs::write(
            repo.join("ui/mahi-brand-theme.css"),
            r#"
@media (max-width: 639px) {
  [role="dialog"] [data-kit="Button"][data-icon-only="true"],
  [role="dialog"] [data-kit="Button"][data-icon-only="true"] [data-kit-face] {
    width: 44px !important;
    min-width: 44px !important;
    padding: 0 !important;
  }

  [role="dialog"] input {
    height: 44px !important;
    font-size: 16px !important;
  }
}

/* Legitimate reduced-motion & a11y utility rules must pass cleanly */
@media (prefers-reduced-motion: reduce) {
  [role="dialog"] [data-kit="Button"] {
    width: 44px !important;
    animation: none !important;
    transition: none !important;
  }
}

.sr-only {
  width: 1px !important;
  height: 1px !important;
  padding: 0 !important;
}

.visually-hidden {
  width: 1px !important;
  height: 1px !important;
}

/* Commented !important must be ignored:
[role="dialog"] [data-kit="Button"] { width: 44px !important; }
*/
"#,
        )
        .unwrap();

        let law_path = specs.join("blanket.law");
        fs::write(
            &law_path,
            r#"law BlanketImportantTest
abi contract

sources theme = "ui/mahi-brand-theme.css"

universe blanket = extract css_blanket_important from theme

singularity zero_blanket on blanket
    max_count 0
"#,
        )
        .unwrap();

        let err = contract::verify(&law_path, Some(&repo), None, None, false).unwrap_err();
        assert!(err.contains("width !important"), "err={err}");
        assert!(err.contains("min-width !important"), "err={err}");
        assert!(err.contains("padding !important"), "err={err}");
        assert!(err.contains("height !important"), "err={err}");
        assert!(err.contains("font-size !important"), "err={err}");
        assert!(!err.contains("sr-only"), "sr-only should be ignored: {err}");
        assert!(
            !err.contains("visually-hidden"),
            "visually-hidden should be ignored: {err}"
        );
        // Should report exactly 5 findings (width, min-width, padding, height, font-size)
        assert!(err.contains("count 5 exceeds max_count 0"), "err={err}");

        // Clean stylesheet with only reduced-motion & .sr-only must pass
        fs::write(
            repo.join("ui/mahi-brand-theme.css"),
            r#"
@media (prefers-reduced-motion: reduce) {
  [role="dialog"] [data-kit="Button"] {
    animation: none !important;
    transition: none !important;
    height: auto !important;
  }
}
.sr-only, .visually-hidden {
  width: 1px !important;
  height: 1px !important;
  padding: 0 !important;
}
"#,
        )
        .unwrap();
        let ok = contract::verify(&law_path, Some(&repo), None, None, false).unwrap();
        assert_eq!(ok.as_obj().unwrap()["implementation"].as_str(), Some("verified"));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn catches_inflated_mobile_icons_and_passes_borderless_pseudo_hit_target() {
        let tmp = make_temp_dir("mobile_icons");
        let repo = tmp.join("repo");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("ui")).unwrap();
        fs::create_dir_all(&specs).unwrap();

        // Inflated 44px bordered stop button + kit-face icon button
        fs::write(
            repo.join("ui/views.css"),
            r#"
.mahi-opt-a-stop-btn {
  border: 1px solid color-mix(in srgb, red 28%, transparent);
  background: color-mix(in srgb, red 9%, transparent);
  width: 28px;
  height: 28px;
}
.mahi-clean-icon-btn {
  border: 1px solid transparent;
  background: transparent;
  width: 28px;
  height: 28px;
}
@media (max-width: 639px), (pointer: coarse) {
  .mahi-opt-a-stop-btn {
    min-width: 44px;
    min-height: 44px;
    width: 44px;
    height: 44px;
  }
  .mahi-clean-icon-btn {
    width: 44px;
    height: 44px;
  }
}
"#,
        )
        .unwrap();

        let law_path = specs.join("mobile_icons.law");
        fs::write(
            &law_path,
            r#"law MobileIconsTest
abi contract

sources css = "ui/views.css"

universe inflated = extract css_inflated_mobile_icons from css

singularity zero_inflated on inflated
    max_count 0
"#,
        )
        .unwrap();

        let err = contract::verify(&law_path, Some(&repo), None, None, false).unwrap_err();
        assert!(
            err.contains("ui/views.css:L15:.mahi-opt-a-stop-btn(44px)"),
            "expected stop-btn finding: {err}"
        );
        assert!(
            !err.contains("mahi-clean-icon-btn"),
            "transparent/borderless icon-btn should not be flagged: {err}"
        );

        // Fixed: 28px borderless + `::before { inset: -8px }` hit expansion
        fs::write(
            repo.join("ui/views.css"),
            r#"
.mahi-opt-a-stop-btn {
  position: relative;
  border: 0;
  background: transparent;
  width: 28px;
  height: 28px;
}
@media (max-width: 639px), (pointer: coarse) {
  .mahi-opt-a-stop-btn {
    width: 28px;
    height: 28px;
  }
  .mahi-opt-a-stop-btn::before {
    content: "";
    position: absolute;
    inset: -8px;
    min-width: 44px;
    min-height: 44px;
  }
}
"#,
        )
        .unwrap();
        let ok = contract::verify(&law_path, Some(&repo), None, None, false).unwrap();
        assert_eq!(ok.as_obj().unwrap()["implementation"].as_str(), Some("verified"));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn integrates_with_brief_and_downward_ratchet() {
        let tmp = make_temp_dir("brief_ratchet");
        let repo = tmp.join("repo");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("ui")).unwrap();
        fs::create_dir_all(&specs).unwrap();

        fs::write(
            repo.join("ui/theme.css"),
            r#"
@media (max-width: 639px) {
  [role="dialog"] [data-kit="Button"][data-icon-only="true"] [data-kit-face] {
    width: 44px !important;
  }
}
"#,
        )
        .unwrap();

        let base_law = specs.join("ui_v1.law");
        fs::write(
            &base_law,
            r#"law UiHygieneV1
abi contract

sources css = "ui/*.css"

universe blanket  = extract css_blanket_important from css
universe inflated = extract css_inflated_mobile_icons from css

singularity cap_blanket on blanket
    max_count 4

singularity cap_inflated on inflated
    max_count 3

ratchet blanket_ceiling = universe_size(blanket) <= 4
reject blanket_ceiling: universe_size(blanket) = 5

ratchet inflated_ceiling = universe_size(inflated) <= 3
reject inflated_ceiling: universe_size(inflated) = 4
"#,
        )
        .unwrap();

        // `law brief` must render cleanly with LIVE STATUS: PASS
        let brief = contract::format_brief(&base_law, Some(&repo), None).unwrap();
        assert!(brief.contains("LIVE STATUS: PASS"), "brief={brief}");
        assert!(brief.contains("cap_blanket"), "brief={brief}");
        assert!(brief.contains("cap_inflated"), "brief={brief}");

        // `law ratchet` must tighten both singularity caps and ratchets down to live count 1
        let next_law = specs.join("ui_v2.law");
        let rep = ratchet::run(&base_law, &next_law, None, Some(&repo), None, false).unwrap();
        assert_eq!(rep.next_name, "UiHygieneV2");
        let emitted = fs::read_to_string(&next_law).unwrap();
        assert!(emitted.contains("max_count 1"), "emitted={emitted}");
        assert!(
            emitted.contains("ratchet blanket_ceiling = universe_size(blanket) <= 1"),
            "emitted={emitted}"
        );
        assert!(
            emitted.contains("ratchet inflated_ceiling = universe_size(inflated) <= 1"),
            "emitted={emitted}"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn negative_checks_prevent_false_positives_across_all_three_extractors() {
        let tmp = make_temp_dir("negatives");
        let repo = tmp.join("repo");
        let specs = tmp.join("specs");
        fs::create_dir_all(repo.join("ui")).unwrap();
        fs::create_dir_all(&specs).unwrap();

        // 1. Different media contexts, identical values, earlier !important, unrelated classes
        // 2. Non-blanket selector with !important + desktop-only 44px icon button
        fs::write(
            repo.join("ui/clean.css"),
            r#"
.mahi-row-compact {
  padding: 8px;
  color: red !important;
}
.mahi-row {
  padding: 8px;
  color: blue;
}
@media (max-width: 639px) {
  .mahi-row-compact {
    align-items: stretch;
  }
}
.mahi-row {
  align-items: center;
}
.mahi-panel-header {
  display: flex;
}
.mahi-panel-body {
  display: block;
}
.custom-local-chip {
  padding: 4px !important;
}
@media (min-width: 900px) {
  .mahi-desktop-icon-btn {
    border: 1px solid #333;
    width: 44px;
    height: 44px;
  }
}
"#,
        )
        .unwrap();

        let law_path = specs.join("clean.law");
        fs::write(
            &law_path,
            r#"law CssCleanNegativeTest
abi contract

sources css = "ui/clean.css"

universe clobbers = extract css_cascade_clobbers from css
universe blanket  = extract css_blanket_important from css
universe inflated = extract css_inflated_mobile_icons from css

singularity s1 on clobbers
    max_count 0
singularity s2 on blanket
    max_count 0
singularity s3 on inflated
    max_count 0
"#,
        )
        .unwrap();

        let ok = contract::verify(&law_path, Some(&repo), None, None, false).unwrap();
        assert_eq!(ok.as_obj().unwrap()["implementation"].as_str(), Some("verified"));

        let _ = fs::remove_dir_all(&tmp);
    }
}
