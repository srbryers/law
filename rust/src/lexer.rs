//! Comment- and string-safe multi-language lexer for Law v2 `forbid` rules:
//!   - `code_symbol`: exact identifier in executable code (ignores comments & strings)
//!   - `call`: function/macro/qualified call in executable code (`foo(`, `image::open(`, `my_macro!(`)
//!   - `string_lit`: decoded string literal content (case-insensitive; ignores comments)

use std::borrow::Cow;
use std::path::Path;

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(file-extension language comment style tag)
pub enum LangStyle {
    Hash,      // Python, Shell, TOML, YAML, Ruby, Law
    CStyle,    // JS, TS, C, C++, Go, WGSL, Metal, Java, Spock
    RustSwift, // Rust, Swift (nested /* /* */ */ block comments + Rust lifetimes)
    SqlLean,   // SQL, Lean (-- line comments, /* */ and nested /- -/ block comments)
    Tla,       // TLA+ (\* line comments, (* *) block comments)
}

impl LangStyle {
    pub fn from_path(path: &Path) -> Self {
        let lower = path
            .file_name()
            .and_then(|s| s.to_str())
            .map(|s| s.to_ascii_lowercase())
            .unwrap_or_default();
        if [
            ".py", ".sh", ".bash", ".zsh", ".toml", ".yaml", ".yml", ".rb", ".law",
        ]
        .iter()
        .any(|ext| lower.ends_with(ext))
        {
            Self::Hash
        } else if lower.ends_with(".rs") || lower.ends_with(".swift") {
            Self::RustSwift
        } else if lower.ends_with(".sql") || lower.ends_with(".lean") {
            Self::SqlLean
        } else if lower.ends_with(".tla") {
            Self::Tla
        } else {
            Self::CStyle
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq)]
// universal-law:stateless(lexer token classification tag)
pub enum LexKind {
    Ident,
    Call,
    StringLit,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct LexToken<'a> {
    pub line: usize,
    pub kind: LexKind,
    pub text: Cow<'a, str>,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_js_regex_prefix_kw(kw: &str) -> bool {
    matches!(
        kw,
        "return"
            | "throw"
            | "case"
            | "in"
            | "of"
            | "typeof"
            | "void"
            | "delete"
            | "yield"
            | "await"
            | "new"
            | "else"
            | "do"
    )
}

/// If `b[start] == b'/'` begins a valid JS/TS single-line regex literal `/pattern/flags`,
/// returns the byte index immediately after the closing `/flags`.
fn scan_js_regex(b: &[u8], start: usize) -> Option<usize> {
    let n = b.len();
    if start + 1 >= n || b[start] != b'/' || b[start + 1] == b'/' || b[start + 1] == b'*' {
        return None;
    }
    let mut i = start + 1;
    let mut in_class = false;
    while i < n {
        let ch = b[i];
        if ch == b'\n' || ch == b'\r' {
            return None;
        }
        if ch == b'\\' && i + 1 < n {
            if b[i + 1] == b'\n' || b[i + 1] == b'\r' {
                return None;
            }
            i += 2;
            continue;
        }
        if ch == b'[' {
            in_class = true;
            i += 1;
            continue;
        }
        if ch == b']' && in_class {
            in_class = false;
            i += 1;
            continue;
        }
        if ch == b'/' && !in_class {
            i += 1;
            while i < n && b[i].is_ascii_alphabetic() {
                i += 1;
            }
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Tokenize source text into executable identifiers, call targets, and string literals
/// while strictly stripping comments. Linear O(N) single pass with zero-copy borrowing.
pub fn lex_source<'a>(src: &'a str, style: LangStyle) -> Vec<LexToken<'a>> {
    let b = src.as_bytes();
    let n = b.len();
    let mut i = 0;
    let mut line = 1usize;
    let mut raw_tokens: Vec<(usize, RawTok<'a>)> = Vec::with_capacity(n / 8);

    #[derive(Clone, PartialEq, Eq)]
    enum RawTok<'a> {
        Ident(&'a str),
        Str(Cow<'a, str>),
        ColonColon,
        Dot,
        LParen,
        Bang,
        Other,
    }

    while i < n {
        let c = b[i];
        if c == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }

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
        if style == LangStyle::Tla && c == b'\\' && i + 1 < n && b[i + 1] == b'*' {
            while i < n && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Block comments (nested for Rust/Swift/Lean)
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
                    line += 1;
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
            continue;
        }
        if style == LangStyle::SqlLean && c == b'/' && i + 1 < n && b[i + 1] == b'-' {
            i += 2;
            let mut depth = 1usize;
            while i < n && depth > 0 {
                if b[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if b[i] == b'/' && i + 1 < n && b[i + 1] == b'-' {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'-' && i + 1 < n && b[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if style == LangStyle::Tla && c == b'(' && i + 1 < n && b[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i < n && depth > 0 {
                if b[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if b[i] == b'(' && i + 1 < n && b[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'*' && i + 1 < n && b[i + 1] == b')' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        // Rust raw string literals: r"..." or r#"..."#
        if style == LangStyle::RustSwift && c == b'r' {
            let mut j = i + 1;
            while j < n && b[j] == b'#' {
                j += 1;
            }
            if j < n && b[j] == b'"' {
                let hashes = j - (i + 1);
                let start_line = line;
                i = j + 1;
                let content_start = i;
                while i < n {
                    if b[i] == b'\n' {
                        line += 1;
                    }
                    if b[i] == b'"' {
                        let mut h = 0;
                        while h < hashes && i + 1 + h < n && b[i + 1 + h] == b'#' {
                            h += 1;
                        }
                        if h == hashes {
                            raw_tokens.push((
                                start_line,
                                RawTok::Str(Cow::Borrowed(&src[content_start..i])),
                            ));
                            i = i + 1 + hashes;
                            break;
                        }
                    }
                    i += 1;
                }
                continue;
            }
        }

        // Python triple-quoted strings
        if style == LangStyle::Hash
            && (c == b'"' || c == b'\'')
            && i + 2 < n
            && b[i + 1] == c
            && b[i + 2] == c
        {
            let q = c;
            let start_line = line;
            i += 3;
            let start = i;
            while i < n {
                if b[i] == b'\n' {
                    line += 1;
                }
                if b[i] == b'\\' && i + 1 < n {
                    i += 2;
                    continue;
                }
                if b[i] == q && i + 2 < n && b[i + 1] == q && b[i + 2] == q {
                    raw_tokens.push((start_line, RawTok::Str(Cow::Borrowed(&src[start..i]))));
                    i += 3;
                    break;
                }
                i += 1;
            }
            continue;
        }

        if style == LangStyle::CStyle && c == b'/' {
            let can_be_regex = match raw_tokens.last().map(|(_, t)| t) {
                None => true,
                Some(RawTok::LParen | RawTok::Other) => true,
                Some(RawTok::Ident(kw)) => is_js_regex_prefix_kw(kw),
                Some(RawTok::Str(_) | RawTok::Dot | RawTok::ColonColon | RawTok::Bang) => false,
            };
            if can_be_regex {
                if let Some(after_re) = scan_js_regex(b, i) {
                    i = after_re;
                    raw_tokens.push((line, RawTok::Other));
                    continue;
                }
            }
        }

        // Quoted strings ("...", `...`, and '...' except Rust lifetimes like `'a`)
        if c == b'"' || (style == LangStyle::CStyle && c == b'`') || c == b'\'' {
            if c == b'\'' && style == LangStyle::RustSwift {
                // Distinguish Rust char literal ('a', '\n') from lifetime ('a, 'static)
                let is_char_lit = if i + 1 < n && b[i + 1] == b'\\' {
                    // '\x' or '\u{...}'
                    true
                } else {
                    i + 2 < n && b[i + 2] == b'\''
                };
                if !is_char_lit {
                    // Lifetime token: skip `'ident`
                    i += 1;
                    while i < n && is_ident_cont(b[i]) {
                        i += 1;
                    }
                    raw_tokens.push((line, RawTok::Other));
                    continue;
                }
            }
            let q = c;
            let start_line = line;
            i += 1;
            let content_start = i;
            let mut has_escape = false;
            let mut end_pos = i;
            while i < n {
                if b[i] == b'\n' {
                    line += 1;
                }
                if b[i] == b'\\' && i + 1 < n {
                    has_escape = true;
                    i += 2;
                    continue;
                }
                if b[i] == q {
                    end_pos = i;
                    i += 1;
                    break;
                }
                i += 1;
                end_pos = i;
            }
            let content = if !has_escape {
                Cow::Borrowed(&src[content_start..end_pos])
            } else {
                let mut buf = String::with_capacity(end_pos - content_start);
                let mut k = content_start;
                while k < end_pos {
                    if b[k] == b'\\' && k + 1 < end_pos {
                        k += 1;
                        buf.push(match b[k] {
                            b'n' => '\n',
                            b't' => '\t',
                            b'r' => '\r',
                            b'"' => '"',
                            b'\'' => '\'',
                            b'\\' => '\\',
                            other => other as char,
                        });
                        k += 1;
                    } else if b[k] < 0x80 {
                        buf.push(b[k] as char);
                        k += 1;
                    } else {
                        let ch = src[k..end_pos].chars().next().unwrap();
                        buf.push(ch);
                        k += ch.len_utf8();
                    }
                }
                Cow::Owned(buf)
            };
            raw_tokens.push((start_line, RawTok::Str(content)));
            continue;
        }

        // Identifiers
        if is_ident_start(c) {
            let start = i;
            i += 1;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
            raw_tokens.push((line, RawTok::Ident(&src[start..i])));
            continue;
        }

        // Punctuation needed for call detection
        if c == b':' && i + 1 < n && b[i + 1] == b':' {
            raw_tokens.push((line, RawTok::ColonColon));
            i += 2;
            continue;
        }
        if c == b'.' {
            raw_tokens.push((line, RawTok::Dot));
            i += 1;
            continue;
        }
        if c == b'(' {
            raw_tokens.push((line, RawTok::LParen));
            i += 1;
            continue;
        }
        if c == b'!' {
            raw_tokens.push((line, RawTok::Bang));
            i += 1;
            continue;
        }
        i += 1;
        if !matches!(raw_tokens.last(), Some((_, RawTok::Other))) {
            raw_tokens.push((line, RawTok::Other));
        }
    }

    // Build final LexTokens with qualified call detection
    let mut out = Vec::with_capacity(raw_tokens.len());
    let len = raw_tokens.len();
    for idx in 0..len {
        let ln = raw_tokens[idx].0;
        match &raw_tokens[idx].1 {
            RawTok::Str(s) => out.push(LexToken {
                line: ln,
                kind: LexKind::StringLit,
                text: s.clone(),
            }),
            RawTok::Ident(ident) => {
                let ident = *ident;
                out.push(LexToken {
                    line: ln,
                    kind: LexKind::Ident,
                    text: Cow::Borrowed(ident),
                });
                // Check if followed by `(` or `!(` -> call / Rust macro call
                let is_macro = idx + 2 < len
                    && raw_tokens[idx + 1].1 == RawTok::Bang
                    && raw_tokens[idx + 2].1 == RawTok::LParen;
                let is_call = idx + 1 < len && raw_tokens[idx + 1].1 == RawTok::LParen;
                if is_call || is_macro {
                    let bare: Cow<'a, str> = if is_macro {
                        Cow::Owned(format!("{ident}!"))
                    } else {
                        Cow::Borrowed(ident)
                    };
                    out.push(LexToken {
                        line: ln,
                        kind: LexKind::Call,
                        text: bare.clone(),
                    });
                    // Collect qualified prefix like `image::open` or `std::fs::read` or `obj.eval`
                    if idx >= 2 {
                        let mut parts: Vec<&str> = Vec::new();
                        let mut k = idx;
                        while k >= 2 {
                            match (&raw_tokens[k - 1].1, &raw_tokens[k - 2].1) {
                                (RawTok::ColonColon, RawTok::Ident(prev)) => {
                                    parts.push("::");
                                    parts.push(*prev);
                                    k -= 2;
                                }
                                (RawTok::Dot, RawTok::Ident(prev)) => {
                                    parts.push(".");
                                    parts.push(*prev);
                                    k -= 2;
                                }
                                _ => break,
                            }
                        }
                        if !parts.is_empty() {
                            parts.reverse();
                            let mut qual = parts.concat();
                            qual.push_str(&bare);
                            out.push(LexToken {
                                line: ln,
                                kind: LexKind::Call,
                                text: Cow::Owned(qual),
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub enum StructTokKind<'a> {
    Ident(&'a str),
    Num(&'a str),
    Str(Cow<'a, str>),
    Punct(u8),
    ColonColon,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct StructToken<'a> {
    pub line: usize,
    pub kind: StructTokKind<'a>,
}

/// Comment- and string-safe structural tokenizer preserving identifiers, decoded strings,
/// and syntax punctuation (`{`, `}`, `(`, `)`, `[`, `]`, `<`, `>`, `,`, `;`, `:`, `=`, `|`, `&`, `#`, `@`, `.`, `::`).
/// Used by `universe` extractors to parse Rust, TypeScript, Swift, and SQL declarations deterministically.
pub fn lex_structural<'a>(src: &'a str, style: LangStyle) -> Vec<StructToken<'a>> {
    let b = src.as_bytes();
    let n = b.len();
    let mut i = 0;
    let mut line = 1usize;
    let mut out = Vec::with_capacity(n / 6);

    while i < n {
        let c = b[i];
        if c == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }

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
        if style == LangStyle::Tla && c == b'\\' && i + 1 < n && b[i + 1] == b'*' {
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
                    line += 1;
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
            continue;
        }
        if style == LangStyle::SqlLean && c == b'/' && i + 1 < n && b[i + 1] == b'-' {
            i += 2;
            let mut depth = 1usize;
            while i < n && depth > 0 {
                if b[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if b[i] == b'/' && i + 1 < n && b[i + 1] == b'-' {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'-' && i + 1 < n && b[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if style == LangStyle::Tla && c == b'(' && i + 1 < n && b[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i < n && depth > 0 {
                if b[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if b[i] == b'(' && i + 1 < n && b[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'*' && i + 1 < n && b[i + 1] == b')' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        // Rust raw string literals: r"..." or r#"..."#
        if style == LangStyle::RustSwift && c == b'r' {
            let mut j = i + 1;
            while j < n && b[j] == b'#' {
                j += 1;
            }
            if j < n && b[j] == b'"' {
                let hashes = j - (i + 1);
                let start_line = line;
                i = j + 1;
                let content_start = i;
                while i < n {
                    if b[i] == b'\n' {
                        line += 1;
                    }
                    if b[i] == b'"' {
                        let mut h = 0;
                        while h < hashes && i + 1 + h < n && b[i + 1 + h] == b'#' {
                            h += 1;
                        }
                        if h == hashes {
                            out.push(StructToken {
                                line: start_line,
                                kind: StructTokKind::Str(Cow::Borrowed(&src[content_start..i])),
                            });
                            i = i + 1 + hashes;
                            break;
                        }
                    }
                    i += 1;
                }
                continue;
            }
        }

        if style == LangStyle::CStyle && c == b'/' {
            let can_be_regex = match out.last().map(|t| &t.kind) {
                None => true,
                Some(StructTokKind::Ident(kw)) => is_js_regex_prefix_kw(kw),
                Some(StructTokKind::Punct(p)) => !matches!(p, b')' | b']'),
                Some(StructTokKind::Num(_) | StructTokKind::Str(_) | StructTokKind::ColonColon) => {
                    false
                }
            };
            if can_be_regex {
                if let Some(after_re) = scan_js_regex(b, i) {
                    i = after_re;
                    continue;
                }
            }
        }

        // Quoted strings ("...", `...`, '...')
        if c == b'"' || (style == LangStyle::CStyle && c == b'`') || c == b'\'' {
            if c == b'\'' && style == LangStyle::RustSwift {
                let is_char_lit = if i + 1 < n && b[i + 1] == b'\\' {
                    true
                } else {
                    i + 2 < n && b[i + 2] == b'\''
                };
                if !is_char_lit {
                    i += 1;
                    while i < n && is_ident_cont(b[i]) {
                        i += 1;
                    }
                    continue;
                }
            }
            let q = c;
            let start_line = line;
            i += 1;
            let content_start = i;
            let mut has_escape = false;
            let mut end_pos = i;
            while i < n {
                if b[i] == b'\n' {
                    line += 1;
                }
                if style == LangStyle::SqlLean
                    && q == b'\''
                    && b[i] == b'\''
                    && i + 1 < n
                    && b[i + 1] == b'\''
                {
                    has_escape = true;
                    i += 2;
                    continue;
                }
                if b[i] == b'\\' && i + 1 < n && style != LangStyle::SqlLean {
                    has_escape = true;
                    i += 2;
                    continue;
                }
                if b[i] == q {
                    end_pos = i;
                    i += 1;
                    break;
                }
                i += 1;
                end_pos = i;
            }
            let content = if !has_escape {
                Cow::Borrowed(&src[content_start..end_pos])
            } else {
                let mut buf = String::with_capacity(end_pos - content_start);
                let mut k = content_start;
                while k < end_pos {
                    if style == LangStyle::SqlLean
                        && q == b'\''
                        && b[k] == b'\''
                        && k + 1 < end_pos
                        && b[k + 1] == b'\''
                    {
                        buf.push('\'');
                        k += 2;
                    } else if b[k] == b'\\' && k + 1 < end_pos && style != LangStyle::SqlLean {
                        k += 1;
                        buf.push(match b[k] {
                            b'n' => '\n',
                            b't' => '\t',
                            b'r' => '\r',
                            b'"' => '"',
                            b'\'' => '\'',
                            b'\\' => '\\',
                            other => other as char,
                        });
                        k += 1;
                    } else if b[k] < 0x80 {
                        buf.push(b[k] as char);
                        k += 1;
                    } else {
                        let ch = src[k..end_pos].chars().next().unwrap();
                        buf.push(ch);
                        k += ch.len_utf8();
                    }
                }
                Cow::Owned(buf)
            };
            out.push(StructToken {
                line: start_line,
                kind: StructTokKind::Str(content),
            });
            continue;
        }

        // Numeric literals (preserving `_` separators and optional fractional part)
        if c.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < n && (b[i].is_ascii_digit() || b[i] == b'_') {
                i += 1;
            }
            if i + 1 < n && b[i] == b'.' && b[i + 1].is_ascii_digit() {
                i += 1;
                while i < n && (b[i].is_ascii_digit() || b[i] == b'_') {
                    i += 1;
                }
            }
            out.push(StructToken {
                line,
                kind: StructTokKind::Num(&src[start..i]),
            });
            continue;
        }

        // Identifiers
        if is_ident_start(c) {
            let start = i;
            i += 1;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
            out.push(StructToken {
                line,
                kind: StructTokKind::Ident(&src[start..i]),
            });
            continue;
        }

        if c == b':' && i + 1 < n && b[i + 1] == b':' {
            out.push(StructToken {
                line,
                kind: StructTokKind::ColonColon,
            });
            i += 2;
            continue;
        }

        if matches!(
            c,
            b'{' | b'}'
                | b'('
                | b')'
                | b'['
                | b']'
                | b'<'
                | b'>'
                | b','
                | b';'
                | b':'
                | b'='
                | b'|'
                | b'&'
                | b'#'
                | b'@'
                | b'.'
                | b'!'
                | b'+'
        ) {
            out.push(StructToken {
                line,
                kind: StructTokKind::Punct(c),
            });
        }
        i += 1;
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ignores_comments_and_catches_code_calls_and_strings() {
        let code = r#"
// Never use MASK or image::open("english_oak") in comments!
/* /* nested comment with MASK and eval() */ */
pub fn run() {
    let s = "English_Oak";
    let _ = image::open("foo.png");
    let m = MASK;
    let _ = my_macro!("stub");
}
"#;
        let toks = lex_source(code, LangStyle::RustSwift);
        let idents: Vec<&str> = toks
            .iter()
            .filter(|t| t.kind == LexKind::Ident)
            .map(|t| t.text.as_ref())
            .collect();
        let calls: Vec<&str> = toks
            .iter()
            .filter(|t| t.kind == LexKind::Call)
            .map(|t| t.text.as_ref())
            .collect();
        let strs: Vec<&str> = toks
            .iter()
            .filter(|t| t.kind == LexKind::StringLit)
            .map(|t| t.text.as_ref())
            .collect();

        assert!(idents.contains(&"MASK"));
        assert!(!idents.contains(&"eval"));
        assert!(calls.contains(&"image::open"));
        assert!(calls.contains(&"my_macro!"));
        assert!(!calls.contains(&"eval"));
        assert!(strs.contains(&"English_Oak"));
        // Line numbers must be in executable code, not comment line 2
        let mask_tok = toks
            .iter()
            .find(|t| t.kind == LexKind::Ident && t.text == "MASK")
            .unwrap();
        assert_eq!(mask_tok.line, 7);
    }

    #[test]
    fn js_regex_with_quotes_does_not_corrupt_lexing() {
        let code = r#"
export function redact(s: string) {
  return s.replace(/\/Users\/[^/\s"'`]+/g, '/Users/[user]');
}
export function trigger() {
  window.setTimeout(() => location.replace('/'), 650);
}
"#;
        let toks = lex_structural(code, LangStyle::CStyle);
        assert!(toks
            .iter()
            .any(|t| matches!(t.kind, StructTokKind::Ident("setTimeout"))));
        assert!(toks
            .iter()
            .any(|t| matches!(t.kind, StructTokKind::Num("650"))));
    }
}
