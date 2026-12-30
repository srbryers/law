//! Strict RFC 8259 JSON parser and deterministic serializer.
//! Rejects duplicate object keys, non-finite numbers, and trailing garbage.

use std::collections::{BTreeMap, BTreeSet};

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct SmallMap<K, V>(Vec<(K, V)>);

impl<K: Ord, V> SmallMap<K, V> {
    pub fn new() -> Self {
        Self(Vec::new())
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn get<Q: Ord + ?Sized>(&self, k: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        self.0
            .binary_search_by(|(ek, _)| ek.borrow().cmp(k))
            .ok()
            .map(|idx| &self.0[idx].1)
    }
    pub fn contains_key<Q: Ord + ?Sized>(&self, k: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        self.get(k).is_some()
    }
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        match self.0.binary_search_by(|(ek, _)| ek.cmp(&k)) {
            Ok(idx) => Some(std::mem::replace(&mut self.0[idx].1, v)),
            Err(idx) => {
                self.0.insert(idx, (k, v));
                None
            }
        }
    }
    pub fn retain(&mut self, mut f: impl FnMut(&K, &mut V) -> bool) {
        self.0.retain_mut(|(k, v)| f(k, v));
    }
    pub fn extend(&mut self, other: impl IntoIterator<Item = (K, V)>) {
        for (k, v) in other {
            self.insert(k, v);
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.0.iter().map(|(k, v)| (k, v))
    }
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.0.iter().map(|(k, _)| k)
    }
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.0.iter().map(|(_, v)| v)
    }
    pub fn entry(&mut self, k: K) -> SmallEntry<'_, K, V> {
        match self.0.binary_search_by(|(ek, _)| ek.cmp(&k)) {
            Ok(idx) => SmallEntry::Occupied(&mut self.0[idx].1),
            Err(idx) => SmallEntry::Vacant {
                vec: &mut self.0,
                idx,
                key: k,
            },
        }
    }
}

pub enum SmallEntry<'a, K, V> {
    Occupied(&'a mut V),
    Vacant {
        vec: &'a mut Vec<(K, V)>,
        idx: usize,
        key: K,
    },
}

impl<'a, K, V> SmallEntry<'a, K, V> {
    pub fn or_insert(self, v: V) -> &'a mut V {
        match self {
            SmallEntry::Occupied(r) => r,
            SmallEntry::Vacant { vec, idx, key } => {
                vec.insert(idx, (key, v));
                &mut vec[idx].1
            }
        }
    }
    pub fn or_insert_with(self, f: impl FnOnce() -> V) -> &'a mut V {
        match self {
            SmallEntry::Occupied(r) => r,
            SmallEntry::Vacant { vec, idx, key } => {
                vec.insert(idx, (key, f()));
                &mut vec[idx].1
            }
        }
    }
}

impl<K: Ord, V> IntoIterator for SmallMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, K: Ord, V> IntoIterator for &'a SmallMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::iter::Map<std::slice::Iter<'a, (K, V)>, fn(&'a (K, V)) -> (&'a K, &'a V)>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(k, v)| (k, v))
    }
}

impl<K: Ord + std::borrow::Borrow<Q>, Q: Ord + ?Sized, V> std::ops::Index<&Q> for SmallMap<K, V> {
    type Output = V;
    fn index(&self, k: &Q) -> &V {
        self.get(k).expect("missing SmallMap key")
    }
}

const REG_IDX: [u32; 32] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31,
];

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, PartialEq, Eq)]
pub struct Regs<T>([Option<T>; 32]);

impl<T> Regs<T> {
    pub fn new() -> Self {
        Self(std::array::from_fn(|_| None))
    }

    pub fn clear(&mut self) {
        for slot in &mut self.0 {
            *slot = None;
        }
    }

    pub fn len(&self) -> usize {
        self.0.iter().filter(|v| v.is_some()).count()
    }

    pub fn get(&self, r: &u32) -> Option<&T> {
        self.0.get(*r as usize).and_then(Option::as_ref)
    }

    pub fn insert(&mut self, r: u32, v: T) -> Option<T> {
        self.0[r as usize].replace(v)
    }

    pub fn remove(&mut self, r: &u32) -> Option<T> {
        self.0.get_mut(*r as usize).and_then(Option::take)
    }

    pub fn contains_key(&self, r: &u32) -> bool {
        self.get(r).is_some()
    }

    pub fn retain(&mut self, mut f: impl FnMut(&u32, &mut T) -> bool) {
        for (i, slot) in self.0.iter_mut().enumerate() {
            if let Some(v) = slot {
                let k = i as u32;
                if !f(&k, v) {
                    *slot = None;
                }
            }
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = (&'static u32, &T)> {
        self.0
            .iter()
            .enumerate()
            .filter_map(|(i, v)| v.as_ref().map(|x| (&REG_IDX[i], x)))
    }
}

pub struct RegsIter<'a, T> {
    inner: std::iter::Enumerate<std::slice::Iter<'a, Option<T>>>,
}

impl<'a, T> Iterator for RegsIter<'a, T> {
    type Item = (&'static u32, &'a T);
    fn next(&mut self) -> Option<Self::Item> {
        for (i, slot) in self.inner.by_ref() {
            if let Some(v) = slot {
                return Some((&REG_IDX[i], v));
            }
        }
        None
    }
}

pub struct RegsIntoIter<T> {
    inner: std::iter::Enumerate<std::array::IntoIter<Option<T>, 32>>,
}

impl<T> Iterator for RegsIntoIter<T> {
    type Item = (u32, T);
    fn next(&mut self) -> Option<Self::Item> {
        for (i, slot) in self.inner.by_ref() {
            if let Some(v) = slot {
                return Some((i as u32, v));
            }
        }
        None
    }
}

impl<T> IntoIterator for Regs<T> {
    type Item = (u32, T);
    type IntoIter = RegsIntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        RegsIntoIter {
            inner: self.0.into_iter().enumerate(),
        }
    }
}

impl<'a, T> IntoIterator for &'a Regs<T> {
    type Item = (&'static u32, &'a T);
    type IntoIter = RegsIter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        RegsIter {
            inner: self.0.iter().enumerate(),
        }
    }
}

impl<T> std::ops::Index<&u32> for Regs<T> {
    type Output = T;
    fn index(&self, r: &u32) -> &T {
        self.0[*r as usize].as_ref().expect("missing register")
    }
}

pub fn bset<T: Ord>(iter: impl IntoIterator<Item = T>) -> BTreeSet<T> {
    let mut s = BTreeSet::new();
    for item in iter {
        s.insert(item);
    }
    s
}

#[inline(never)]
pub fn s1(op: &str, a: &str) -> String {
    let mut s = String::with_capacity(op.len() + a.len() + 3);
    s.push('(');
    s.push_str(op);
    s.push(' ');
    s.push_str(a);
    s.push(')');
    s
}

#[inline(never)]
pub fn s2(op: &str, a: &str, b: &str) -> String {
    let mut s = String::with_capacity(op.len() + a.len() + b.len() + 4);
    s.push('(');
    s.push_str(op);
    s.push(' ');
    s.push_str(a);
    s.push(' ');
    s.push_str(b);
    s.push(')');
    s
}

#[inline(never)]
pub fn s3(op: &str, a: &str, b: &str, c: &str) -> String {
    let mut s = String::with_capacity(op.len() + a.len() + b.len() + c.len() + 5);
    s.push('(');
    s.push_str(op);
    s.push(' ');
    s.push_str(a);
    s.push(' ');
    s.push_str(b);
    s.push(' ');
    s.push_str(c);
    s.push(')');
    s
}

pub fn bmap<K: Ord, V>(iter: impl IntoIterator<Item = (K, V)>) -> BTreeMap<K, V> {
    let mut m = BTreeMap::new();
    for (k, v) in iter {
        m.insert(k, v);
    }
    m
}

#[derive(Debug, Clone, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i128),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    pub fn as_obj(&self) -> Option<&BTreeMap<String, Json>> {
        match self {
            Json::Obj(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn to_json_string(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out);
        out
    }

    fn write_to(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(i) => out.push_str(&format!("{i}")),
            Json::Num(n) => {
                if n.fract() == 0.0 && n.abs() < 9_007_199_254_740_992.0 {
                    out.push_str(&format!("{}", *n as i64));
                } else {
                    out.push_str(&format!("{}", n));
                }
            }
            Json::Str(s) => write_escaped_str(s, out),
            Json::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_to(out);
                }
                out.push(']');
            }
            Json::Obj(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_escaped_str(k, out);
                    out.push(':');
                    v.write_to(out);
                }
                out.push('}');
            }
        }
    }
}

fn write_escaped_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

pub fn parse_strict(input: &str) -> Result<Json, String> {
    let mut p = Parser {
        bytes: input.as_bytes(),
        pos: 0,
        depth: 0,
    };
    p.skip_ws();
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing garbage at byte {}", p.pos));
    }
    Ok(val)
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\n' | b'\r' | b'\t') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn expect(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("unexpected token at byte {}", self.pos))
        }
    }

    fn parse_value(&mut self) -> Result<Json, String> {
        self.depth += 1;
        if self.depth > 128 {
            return Err("JSON nesting depth exceeded".into());
        }
        self.skip_ws();
        let res = match self.peek() {
            Some(b'n') => {
                self.expect(b"null")?;
                Ok(Json::Null)
            }
            Some(b't') => {
                self.expect(b"true")?;
                Ok(Json::Bool(true))
            }
            Some(b'f') => {
                self.expect(b"false")?;
                Ok(Json::Bool(false))
            }
            Some(b'"') => self.parse_string().map(Json::Str),
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_object(),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(b) => Err(format!("unexpected byte '{}' at {}", b as char, self.pos)),
            None => Err("unexpected end of JSON".into()),
        };
        self.depth -= 1;
        res
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect(b"\"")?;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = self
                        .peek()
                        .ok_or_else(|| "unterminated escape".to_string())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                self.expect(b"\\u")?;
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err("invalid surrogate pair".into());
                                }
                                let cp = 0x10000
                                    + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                                let ch = char::from_u32(cp)
                                    .ok_or_else(|| "invalid unicode".to_string())?;
                                out.push(ch);
                            } else {
                                let ch = char::from_u32(code as u32)
                                    .ok_or_else(|| "invalid unicode".to_string())?;
                                out.push(ch);
                            }
                        }
                        _ => return Err(format!("invalid escape '\\{}'", esc as char)),
                    }
                }
                c if c < 0x20 => return Err("unescaped control character in JSON string".into()),
                _ => {
                    let start = self.pos - 1;
                    // Advance full UTF-8 char
                    let s = std::str::from_utf8(&self.bytes[start..])
                        .map_err(|_| "invalid UTF-8 in JSON string".to_string())?;
                    let ch = s.chars().next().unwrap();
                    self.pos = start + ch.len_utf8();
                    out.push(ch);
                }
            }
        }
        Err("unterminated JSON string".into())
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let slice = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| "truncated \\u escape".to_string())?;
        let s = std::str::from_utf8(slice).map_err(|_| "invalid hex escape".to_string())?;
        self.pos += 4;
        u16::from_str_radix(s, 16).map_err(|_| format!("invalid hex escape {s}"))
    }

    fn parse_number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid JSON number at byte {}", start)),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("missing fractional digits at byte {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("missing exponent digits at byte {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).unwrap();
        if !s.contains('.') && !s.contains('e') && !s.contains('E') {
            if let Ok(iv) = s.parse::<i128>() {
                return Ok(Json::Int(iv));
            }
        }
        let n: f64 = s.parse().map_err(|_| format!("invalid number {s}"))?;
        if !n.is_finite() {
            return Err(format!("non-finite number {s}"));
        }
        Ok(Json::Num(n))
    }

    fn parse_array(&mut self) -> Result<Json, String> {
        self.expect(b"[")?;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Arr(items));
                }
                _ => return Err(format!("expected ',' or ']' at byte {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self) -> Result<Json, String> {
        self.expect(b"{")?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            if map.contains_key(&key) {
                return Err(format!("duplicate JSON field {}", key));
            }
            self.skip_ws();
            self.expect(b":")?;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Obj(map));
                }
                _ => return Err(format!("expected ',' or '}}' at byte {}", self.pos)),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::parse_strict;

    #[test]
    fn rejects_duplicate_keys() {
        let err = parse_strict(r#"{"a": 1, "a": 2}"#).unwrap_err();
        assert!(err.contains("duplicate JSON field a"), "{err}");
    }
}
