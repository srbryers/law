//! Zero-dependency, linear-time Thompson NFA regular expression engine for Law v2.3.
//!
//! Supports literals, `.`, `^`, `$`, `\b`, `\d`/`\D`, `\w`/`\W`, `\s`/`\S`,
//! character classes `[a-z0-9_]` / `[^...]`, grouping `(...)` / `(?:...)`,
//! alternation `|`, and quantifiers `*`, `+`, `?`, `{m}`, `{m,}`, `{m,n}`.
//! Guaranteed ReDoS-free: no backtracking, bounded epsilon closure, zero `unsafe`.

const MAX_PATTERN_BYTES: usize = 1024;
const MAX_REPEAT_BOUND: usize = 64;
const MAX_INSTS: usize = 2048;

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
enum ClassAtom {
    Char(char),
    Range(char, char),
    Digit,
    NotDigit,
    Word,
    NotWord,
    Space,
    NotSpace,
}

impl ClassAtom {
    fn matches(&self, ch: char) -> bool {
        match *self {
            ClassAtom::Char(c) => ch == c,
            ClassAtom::Range(a, b) => ch >= a && ch <= b,
            ClassAtom::Digit => ch.is_ascii_digit(),
            ClassAtom::NotDigit => !ch.is_ascii_digit(),
            ClassAtom::Word => is_word_char(ch),
            ClassAtom::NotWord => !is_word_char(ch),
            ClassAtom::Space => ch.is_ascii_whitespace(),
            ClassAtom::NotSpace => !ch.is_ascii_whitespace(),
        }
    }
}

fn is_word_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
enum CharMatcher {
    AnyNoNewline,
    Exact(char),
    Class {
        negated: bool,
        items: Vec<ClassAtom>,
    },
}

impl CharMatcher {
    fn matches(&self, ch: char) -> bool {
        match self {
            CharMatcher::AnyNoNewline => ch != '\n' && ch != '\r',
            CharMatcher::Exact(c) => ch == *c,
            CharMatcher::Class { negated, items } => {
                let hit = items.iter().any(|a| a.matches(ch));
                if *negated {
                    !hit
                } else {
                    hit
                }
            }
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
enum Ast {
    Empty,
    Matcher(CharMatcher),
    StartAnchor,
    EndAnchor,
    WordBoundary,
    Concat(Vec<Ast>),
    Alt(Vec<Ast>),
    Repeat {
        inner: Box<Ast>,
        min: usize,
        max: Option<usize>,
    },
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += 1;
        Some(ch)
    }

    fn parse_alt(&mut self) -> Result<Ast, String> {
        let mut branches = vec![self.parse_concat()?];
        while self.peek() == Some('|') {
            self.bump();
            branches.push(self.parse_concat()?);
        }
        if branches.len() == 1 {
            Ok(branches.pop().unwrap())
        } else {
            Ok(Ast::Alt(branches))
        }
    }

    fn parse_concat(&mut self) -> Result<Ast, String> {
        let mut items = Vec::new();
        while let Some(ch) = self.peek() {
            if ch == ')' || ch == '|' {
                break;
            }
            items.push(self.parse_quantified()?);
        }
        match items.len() {
            0 => Ok(Ast::Empty),
            1 => Ok(items.pop().unwrap()),
            _ => Ok(Ast::Concat(items)),
        }
    }

    fn parse_quantified(&mut self) -> Result<Ast, String> {
        let mut node = self.parse_atom()?;
        while let Some(ch) = self.peek() {
            let (min, max) = match ch {
                '*' => {
                    self.bump();
                    (0, None)
                }
                '+' => {
                    self.bump();
                    (1, None)
                }
                '?' => {
                    self.bump();
                    (0, Some(1))
                }
                '{' => {
                    if let Some(bounds) = self.try_parse_brace_quantifier()? {
                        bounds
                    } else {
                        break;
                    }
                }
                _ => break,
            };
            // Accept optional non-greedy `?` modifier after quantifier
            if self.peek() == Some('?') {
                self.bump();
            }
            node = Ast::Repeat {
                inner: Box::new(node),
                min,
                max,
            };
        }
        Ok(node)
    }

    fn try_parse_brace_quantifier(&mut self) -> Result<Option<(usize, Option<usize>)>, String> {
        let save = self.pos;
        self.bump(); // '{'
        let Some(min) = self.parse_uint() else {
            self.pos = save;
            return Ok(None);
        };
        if min > MAX_REPEAT_BOUND {
            return Err(format!(
                "regex repetition count {min} exceeds limit {MAX_REPEAT_BOUND}"
            ));
        }
        match self.peek() {
            Some('}') => {
                self.bump();
                Ok(Some((min, Some(min))))
            }
            Some(',') => {
                self.bump();
                if self.peek() == Some('}') {
                    self.bump();
                    return Ok(Some((min, None)));
                }
                let Some(max) = self.parse_uint() else {
                    self.pos = save;
                    return Ok(None);
                };
                if self.peek() != Some('}') {
                    self.pos = save;
                    return Ok(None);
                }
                self.bump();
                if max > MAX_REPEAT_BOUND {
                    return Err(format!(
                        "regex repetition upper bound {max} exceeds limit {MAX_REPEAT_BOUND}"
                    ));
                }
                if max < min {
                    return Err(format!("invalid regex repetition {{{min},{max}}}"));
                }
                Ok(Some((min, Some(max))))
            }
            _ => {
                self.pos = save;
                Ok(None)
            }
        }
    }

    fn parse_uint(&mut self) -> Option<usize> {
        let start = self.pos;
        let mut val: usize = 0;
        while let Some(c) = self.peek() {
            if let Some(d) = c.to_digit(10) {
                self.bump();
                val = val.saturating_mul(10).saturating_add(d as usize);
            } else {
                break;
            }
        }
        if self.pos == start {
            None
        } else {
            Some(val)
        }
    }

    fn parse_atom(&mut self) -> Result<Ast, String> {
        let ch = self
            .bump()
            .ok_or_else(|| "unexpected end of regex".to_string())?;
        match ch {
            '*' | '+' | '?' => Err(format!("dangling quantifier '{ch}' in regex")),
            '.' => Ok(Ast::Matcher(CharMatcher::AnyNoNewline)),
            '^' => Ok(Ast::StartAnchor),
            '$' => Ok(Ast::EndAnchor),
            '(' => {
                // Support optional non-capturing `(?:...)`
                if self.peek() == Some('?') && self.chars.get(self.pos + 1) == Some(&':') {
                    self.pos += 2;
                }
                let inner = self.parse_alt()?;
                if self.bump() != Some(')') {
                    return Err("unclosed '(' in regex".into());
                }
                Ok(inner)
            }
            '[' => self.parse_class(),
            '\\' => self.parse_escape_atom(),
            other => Ok(Ast::Matcher(CharMatcher::Exact(other))),
        }
    }

    fn parse_escape_atom(&mut self) -> Result<Ast, String> {
        let esc = self
            .bump()
            .ok_or_else(|| "trailing '\\' in regex".to_string())?;
        match esc {
            'b' => Ok(Ast::WordBoundary),
            'd' => Ok(Ast::Matcher(CharMatcher::Class {
                negated: false,
                items: vec![ClassAtom::Digit],
            })),
            'D' => Ok(Ast::Matcher(CharMatcher::Class {
                negated: false,
                items: vec![ClassAtom::NotDigit],
            })),
            'w' => Ok(Ast::Matcher(CharMatcher::Class {
                negated: false,
                items: vec![ClassAtom::Word],
            })),
            'W' => Ok(Ast::Matcher(CharMatcher::Class {
                negated: false,
                items: vec![ClassAtom::NotWord],
            })),
            's' => Ok(Ast::Matcher(CharMatcher::Class {
                negated: false,
                items: vec![ClassAtom::Space],
            })),
            'S' => Ok(Ast::Matcher(CharMatcher::Class {
                negated: false,
                items: vec![ClassAtom::NotSpace],
            })),
            'n' => Ok(Ast::Matcher(CharMatcher::Exact('\n'))),
            'r' => Ok(Ast::Matcher(CharMatcher::Exact('\r'))),
            't' => Ok(Ast::Matcher(CharMatcher::Exact('\t'))),
            other => Ok(Ast::Matcher(CharMatcher::Exact(other))),
        }
    }

    fn parse_class_item(&mut self) -> Result<ClassAtom, String> {
        let ch = self
            .bump()
            .ok_or_else(|| "unterminated '[' in regex".to_string())?;
        if ch == '\\' {
            let esc = self
                .bump()
                .ok_or_else(|| "trailing '\\' in character class".to_string())?;
            return Ok(match esc {
                'd' => ClassAtom::Digit,
                'D' => ClassAtom::NotDigit,
                'w' => ClassAtom::Word,
                'W' => ClassAtom::NotWord,
                's' => ClassAtom::Space,
                'S' => ClassAtom::NotSpace,
                'n' => ClassAtom::Char('\n'),
                'r' => ClassAtom::Char('\r'),
                't' => ClassAtom::Char('\t'),
                other => ClassAtom::Char(other),
            });
        }
        Ok(ClassAtom::Char(ch))
    }

    fn parse_class(&mut self) -> Result<Ast, String> {
        let negated = if self.peek() == Some('^') {
            self.bump();
            true
        } else {
            false
        };
        let mut items = Vec::new();
        let mut first = true;
        while let Some(ch) = self.peek() {
            if ch == ']' && !first {
                self.bump();
                return Ok(Ast::Matcher(CharMatcher::Class { negated, items }));
            }
            first = false;
            let atom = self.parse_class_item()?;
            if let ClassAtom::Char(start_c) = atom {
                if self.peek() == Some('-') && self.chars.get(self.pos + 1) != Some(&']') {
                    self.bump(); // '-'
                    let end_atom = self.parse_class_item()?;
                    match end_atom {
                        ClassAtom::Char(end_c) => {
                            if end_c < start_c {
                                return Err(format!(
                                    "invalid regex character range '{start_c}-{end_c}'"
                                ));
                            }
                            items.push(ClassAtom::Range(start_c, end_c));
                        }
                        other => {
                            items.push(ClassAtom::Char(start_c));
                            items.push(ClassAtom::Char('-'));
                            items.push(other);
                        }
                    }
                    continue;
                }
            }
            items.push(atom);
        }
        Err("unterminated '[' in regex".into())
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
enum Inst {
    Consume(CharMatcher),
    StartAnchor,
    EndAnchor,
    WordBoundary,
    Jump(usize),
    Split(usize, usize),
    Match,
}

struct Compiler {
    insts: Vec<Inst>,
}

impl Compiler {
    fn emit(&mut self, inst: Inst) -> Result<usize, String> {
        if self.insts.len() >= MAX_INSTS {
            return Err("regex compiled program exceeds maximum instruction limit".into());
        }
        let idx = self.insts.len();
        self.insts.push(inst);
        Ok(idx)
    }

    fn compile(&mut self, ast: &Ast) -> Result<(), String> {
        match ast {
            Ast::Empty => Ok(()),
            Ast::Matcher(m) => {
                self.emit(Inst::Consume(m.clone()))?;
                Ok(())
            }
            Ast::StartAnchor => {
                self.emit(Inst::StartAnchor)?;
                Ok(())
            }
            Ast::EndAnchor => {
                self.emit(Inst::EndAnchor)?;
                Ok(())
            }
            Ast::WordBoundary => {
                self.emit(Inst::WordBoundary)?;
                Ok(())
            }
            Ast::Concat(items) => {
                for item in items {
                    self.compile(item)?;
                }
                Ok(())
            }
            Ast::Alt(branches) => {
                if branches.is_empty() {
                    return Ok(());
                }
                let mut end_jumps = Vec::with_capacity(branches.len());
                for (i, br) in branches.iter().enumerate() {
                    let is_last = i + 1 == branches.len();
                    if is_last {
                        self.compile(br)?;
                    } else {
                        let split_idx = self.emit(Inst::Split(0, 0))?;
                        let left_start = self.insts.len();
                        self.compile(br)?;
                        let jmp_idx = self.emit(Inst::Jump(0))?;
                        end_jumps.push(jmp_idx);
                        let right_start = self.insts.len();
                        self.insts[split_idx] = Inst::Split(left_start, right_start);
                    }
                }
                let end = self.insts.len();
                for j in end_jumps {
                    self.insts[j] = Inst::Jump(end);
                }
                Ok(())
            }
            Ast::Repeat { inner, min, max } => {
                for _ in 0..*min {
                    self.compile(inner)?;
                }
                match max {
                    Some(mx) => {
                        for _ in *min..*mx {
                            let split_idx = self.emit(Inst::Split(0, 0))?;
                            let body_start = self.insts.len();
                            self.compile(inner)?;
                            let after = self.insts.len();
                            self.insts[split_idx] = Inst::Split(body_start, after);
                        }
                    }
                    None => {
                        let split_idx = self.emit(Inst::Split(0, 0))?;
                        let body_start = self.insts.len();
                        self.compile(inner)?;
                        self.emit(Inst::Jump(split_idx))?;
                        let after = self.insts.len();
                        self.insts[split_idx] = Inst::Split(body_start, after);
                    }
                }
                Ok(())
            }
        }
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct Pattern {
    insts: Vec<Inst>,
    anchored_start: bool,
}

impl Pattern {
    pub fn compile(raw: &str) -> Result<Self, String> {
        if raw.is_empty() {
            return Err("matching pattern cannot be empty".into());
        }
        if raw.len() > MAX_PATTERN_BYTES {
            return Err(format!(
                "matching pattern exceeds {MAX_PATTERN_BYTES} bytes"
            ));
        }
        let mut parser = Parser {
            chars: raw.chars().collect(),
            pos: 0,
        };
        let ast = parser.parse_alt()?;
        if parser.pos != parser.chars.len() {
            return Err(format!(
                "unexpected character '{}' in regex at position {}",
                parser.chars[parser.pos], parser.pos
            ));
        }
        let anchored_start = starts_with_anchor(&ast);
        let mut compiler = Compiler { insts: Vec::new() };
        compiler.compile(&ast)?;
        compiler.emit(Inst::Match)?;
        Ok(Self {
            insts: compiler.insts,
            anchored_start,
        })
    }

    pub fn is_match(&self, text: &str) -> bool {
        self.find(text).is_some()
    }

    /// Returns the byte range `(start, end)` of the leftmost-longest match in `text`.
    pub fn find(&self, text: &str) -> Option<(usize, usize)> {
        let chars: Vec<(usize, char)> = text.char_indices().collect();
        let n = chars.len();
        let max_start = if self.anchored_start { 0 } else { n };
        let mut curr = Vec::with_capacity(self.insts.len());
        let mut next = Vec::with_capacity(self.insts.len());
        let mut visited = vec![false; self.insts.len()];

        for start in 0..=max_start {
            curr.clear();
            visited.fill(false);
            let mut best_end: Option<usize> = None;
            self.add_state(0, start, &chars, &mut curr, &mut visited, &mut best_end);

            let mut idx = start;
            while idx < n && !curr.is_empty() {
                let ch = chars[idx].1;
                next.clear();
                visited.fill(false);
                for &pc in &curr {
                    if let Inst::Consume(ref matcher) = self.insts[pc] {
                        if matcher.matches(ch) {
                            self.add_state(
                                pc + 1,
                                idx + 1,
                                &chars,
                                &mut next,
                                &mut visited,
                                &mut best_end,
                            );
                        }
                    }
                }
                std::mem::swap(&mut curr, &mut next);
                idx += 1;
            }

            if let Some(end_char_idx) = best_end {
                let start_byte = if start < n {
                    chars[start].0
                } else {
                    text.len()
                };
                let end_byte = if end_char_idx < n {
                    chars[end_char_idx].0
                } else {
                    text.len()
                };
                return Some((start_byte, end_byte));
            }
        }
        None
    }

    fn add_state(
        &self,
        pc: usize,
        pos: usize,
        chars: &[(usize, char)],
        states: &mut Vec<usize>,
        visited: &mut [bool],
        best_end: &mut Option<usize>,
    ) {
        let mut stack = vec![pc];
        while let Some(cur) = stack.pop() {
            if cur >= self.insts.len() || visited[cur] {
                continue;
            }
            visited[cur] = true;
            match &self.insts[cur] {
                Inst::Match => {
                    *best_end = Some(best_end.map_or(pos, |prev| prev.max(pos)));
                }
                Inst::Jump(target) => stack.push(*target),
                Inst::Split(a, b) => {
                    stack.push(*b);
                    stack.push(*a);
                }
                Inst::StartAnchor => {
                    if pos == 0 {
                        stack.push(cur + 1);
                    }
                }
                Inst::EndAnchor => {
                    if pos == chars.len() {
                        stack.push(cur + 1);
                    }
                }
                Inst::WordBoundary => {
                    let left_word = pos > 0 && is_word_char(chars[pos - 1].1);
                    let right_word = pos < chars.len() && is_word_char(chars[pos].1);
                    if left_word != right_word {
                        stack.push(cur + 1);
                    }
                }
                Inst::Consume(_) => {
                    states.push(cur);
                }
            }
        }
    }
}

fn starts_with_anchor(ast: &Ast) -> bool {
    match ast {
        Ast::StartAnchor => true,
        Ast::Concat(items) => items.first().is_some_and(starts_with_anchor),
        Ast::Alt(branches) => !branches.is_empty() && branches.iter().all(starts_with_anchor),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_anchors_alternation_classes_and_quantifiers() {
        let p = Pattern::compile(r"^(get|compute|build)[A-Z][a-zA-Z0-9_]+$").unwrap();
        assert!(p.is_match("computeRollup"));
        assert!(p.is_match("buildWidget_1"));
        assert!(!p.is_match("build_Widget_1"));
        assert!(!p.is_match("helperComputeRollup"));
        assert!(!p.is_match("get"));

        let route =
            Pattern::compile(r#"\brouter\.(get|post|put|delete)\s*\(\s*["']/[a-z0-9_/-]+["']"#)
                .unwrap();
        let line = r#"  router.post("/api/v1/orders", handleOrder);"#;
        let (s, e) = route.find(line).unwrap();
        assert_eq!(&line[s..e], r#"router.post("/api/v1/orders""#);
        assert!(!route.is_match("myrouter.patch('/x')"));

        let rep = Pattern::compile(r"^v\d{1,3}\.\d+$").unwrap();
        assert!(rep.is_match("v2.3"));
        assert!(rep.is_match("v100.0"));
        assert!(!rep.is_match("v1234.0"));
    }

    #[test]
    fn rejects_malformed_patterns_and_handles_nested_stars_in_linear_time() {
        assert!(Pattern::compile("").is_err());
        assert!(Pattern::compile("(unclosed").is_err());
        assert!(Pattern::compile("[z-a]").is_err());
        assert!(Pattern::compile("*bad").is_err());

        // Pathological backtracking regex for naive engines completes instantly in Thompson NFA
        let evil = Pattern::compile(r"^(a+)+$").unwrap();
        let input = format!("{}b", "a".repeat(40));
        assert!(!evil.is_match(&input));
    }
}
