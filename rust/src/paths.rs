//! Native Rust induction over Apple Silicon arm64 slice loops (`abi scan`).
//! Proofs operate directly on linked Mach-O instruction words via Z3 SMT-LIB2.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};

use crate::arm64::{bv, condition, extend, extract_function, instructions, neg, RET};
use crate::contract::parse_z3_info_version;
use crate::json::{self, Json};
use crate::sha256::sha256_hex;

const FP: &str = "(_ FloatingPoint 11 53)";
const FP_ONE: &str = "((_ to_fp 11 53) #x3ff0000000000000)";
const FP_POS_INF: &str = "(_ +oo 11 53)";
const FP_NEG_INF: &str = "(_ -oo 11 53)";
const MAX_I64: i128 = (1i128 << 63) - 1;
const MIN_I64: i128 = -(1i128 << 63);

pub(crate) fn signed(x: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((x as i64) << shift) >> shift
}

fn fp_of(x: &str) -> String {
    format!("((_ to_fp 11 53) {x})")
}

fn plus(a: &str, b: &str) -> String {
    format!("(fp.add RNE {a} {b})")
}

fn bv_add_signed(addr: &str, delta: i64) -> String {
    format!("(bvadd {addr} {})", bv(delta as u64, 64))
}

fn flags(a: &str, b: &str, sub: bool) -> (String, String, String, String) {
    let op = if sub { "bvsub" } else { "bvadd" };
    let v = format!("({op} {a} {b})");
    let wide = format!("({op} {} {})", extend(a, 1, true), extend(b, 1, true));
    let n = format!("(bvslt {v} {})", bv(0, 64));
    let z = format!("(= {v} {})", bv(0, 64));
    let c = if sub {
        crate::json::s2("bvuge", a, b)
    } else {
        crate::json::s2("bvult", &v, a)
    };
    let ov = format!("(distinct {wide} {})", extend(&v, 1, true));
    (n, z, c, ov)
}

fn compare(a: &str, b: &str) -> (String, String, String, String) {
    let lt = crate::json::s2("fp.lt", a, b);
    (
        lt.clone(),
        crate::json::s2("fp.eq", a, b),
        neg(&lt),
        format!("(or (fp.isNaN {a}) (fp.isNaN {b}))"),
    )
}

fn is_ident(s: &str) -> bool {
    let mut cs = s.chars();
    matches!(cs.next(), Some(c) if c.is_ascii_alphabetic())
        && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

#[derive(Clone)]
struct LoopState {
    x: crate::json::Regs<String>,
    d: crate::json::Regs<String>,
    q: crate::json::Regs<(String, String)>,
    flags: Option<(String, String, String, String)>,
    path: String,
    writes: Vec<(String, (String, String))>,
    loads: Vec<String>,
}

impl LoopState {
    fn new(x: crate::json::Regs<String>, d: crate::json::Regs<String>) -> Self {
        Self {
            x,
            d,
            q: crate::json::Regs::new(),
            flags: None,
            path: "true".into(),
            writes: Vec::new(),
            loads: Vec::new(),
        }
    }

    fn fork(&self, guard: &str, defs: &mut Vec<String>) -> Self {
        let mut s = self.clone();
        s.path = bind_def(defs, format!("(and {} {guard})", self.path), "Bool");
        s
    }
}

fn bind_def(defs: &mut Vec<String>, val: String, ty: &str) -> String {
    let k = format!("t{}", defs.len());
    defs.push(format!("(define-fun {k} () {ty} {val})"));
    k
}

fn bind_flags(
    defs: &mut Vec<String>,
    f: (String, String, String, String),
) -> (String, String, String, String) {
    (
        bind_def(defs, f.0, "Bool"),
        bind_def(defs, f.1, "Bool"),
        bind_def(defs, f.2, "Bool"),
        bind_def(defs, f.3, "Bool"),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExitAction {
    Step,
    Return,
}

type LoopWalkOut = (Vec<(ExitAction, LoopState)>, BTreeSet<usize>);

fn walk(
    words: &[u32],
    start: usize,
    header: usize,
    initial: LoopState,
    operands: &[&str],
    defs: &mut Vec<String>,
) -> Result<LoopWalkOut, String> {
    let mut todo: Vec<(usize, LoopState, BTreeSet<usize>)> =
        vec![(start, initial, BTreeSet::new())];
    let mut exits: Vec<(ExitAction, LoopState)> = Vec::new();
    let mut covered: BTreeSet<usize> = BTreeSet::new();

    while let Some((pc, mut s, mut seen)) = todo.pop() {
        if pc == header && !seen.is_empty() {
            exits.push((ExitAction::Step, s));
            continue;
        }
        if seen.contains(&pc) || pc >= words.len() || exits.len() + todo.len() >= 64 {
            return Err("uncut loop, fallthrough or path bound".into());
        }
        covered.insert(pc);
        seen.insert(pc);
        let w = words[pc];
        let rd = w & 31;
        let rn = (w >> 5) & 31;
        let rm = (w >> 16) & 31;
        let op_fc00 = w & 0xFFFF_FC00;
        let op_ffe0 = w & 0xFFFF_FFE0;
        let op_e0fc = w & 0xFFE0_FC00;
        let op_e0fc1f = w & 0xFFE0_FC1F;
        let op_e00c = w & 0xFFE0_0C00;
        let op_e00c10 = w & 0xFFE0_0C10;
        let op_c0 = w & 0xFFC0_0000;

        let get_x = |s: &LoopState, r: u32| -> Result<String, String> {
            s.x.get(&r)
                .cloned()
                .ok_or_else(|| format!("undefined register x{r}"))
        };
        let get_d = |s: &LoopState, r: u32| -> Result<String, String> {
            s.d.get(&r)
                .cloned()
                .ok_or_else(|| format!("undefined register d{r}"))
        };
        let put =
            |s: &mut LoopState, defs: &mut Vec<String>, r: u32, v: String| -> Result<(), String> {
                if r > 17 {
                    return Err("reserved register".into());
                }
                let b = bind_def(defs, v, "(_ BitVec 64)");
                s.x.insert(r, b);
                Ok(())
            };
        let putd =
            |s: &mut LoopState, defs: &mut Vec<String>, r: u32, v: String| -> Result<(), String> {
                if (8..16).contains(&r) {
                    return Err("preserved FP register".into());
                }
                let b = bind_def(defs, v, FP);
                s.d.insert(r, b);
                s.q.remove(&r);
                Ok(())
            };
        let do_read = |s: &mut LoopState, addr: String| -> Result<String, String> {
            if !s.writes.is_empty() {
                return Err("load after store requires alias reasoning".into());
            }
            s.loads.push(addr);
            let idx = s.loads.len() - 1;
            operands
                .get(idx)
                .map(|v| (*v).to_string())
                .ok_or_else(|| "extra load outside scan contract".to_string())
        };

        if w == RET {
            exits.push((ExitAction::Return, s));
            continue;
        }
        if (w & 0xFC00_0000) == 0x1400_0000 {
            let target = pc as i64 + signed(w & 0x3FF_FFFF, 26);
            if target < 0 {
                return Err("uncut loop, fallthrough or path bound".into());
            }
            todo.push((target as usize, s, seen));
            continue;
        }
        if (w & 0xFF00_0000) == 0xB400_0000 {
            let test = bind_def(
                defs,
                format!("(= {} {})", get_x(&s, rd)?, bv(0, 64)),
                "Bool",
            );
            let target = pc as i64 + signed((w >> 5) & 0x7FFFF, 19);
            if target < 0 {
                return Err("uncut loop, fallthrough or path bound".into());
            }
            let forked = s.fork(&test, defs);
            todo.push((target as usize, forked, seen.clone()));
            s.path = bind_def(defs, format!("(and {} {})", s.path, neg(&test)), "Bool");
        } else if (w & 0xFF00_0010) == 0x5400_0000 {
            let test = bind_def(defs, condition(rd & 15, s.flags.as_ref())?, "Bool");
            let target = pc as i64 + signed((w >> 5) & 0x7FFFF, 19);
            if target < 0 {
                return Err("uncut loop, fallthrough or path bound".into());
            }
            let forked = s.fork(&test, defs);
            todo.push((target as usize, forked, seen.clone()));
            s.path = bind_def(defs, format!("(and {} {})", s.path, neg(&test)), "Bool");
        } else if (w & 0xFFE0_FFE0) == 0xAA00_03E0 {
            let v = get_x(&s, rm)?;
            put(&mut s, defs, rd, v)?;
        } else if matches!(w & 0xFF80_0000, 0xD280_0000 | 0x9280_0000 | 0x5280_0000) {
            let shift = ((w >> 21) & 3) * 16;
            if (w >> 31) == 0 && shift >= 32 {
                return Err("invalid immediate".into());
            }
            let val = (((w >> 5) & 65535) as u64) << shift;
            let out = if (w >> 29) == 4 { !val } else { val };
            put(&mut s, defs, rd, bv(out, 64))?;
        } else if op_fc00 == 0xD37C_EC00 {
            let v = format!("(bvshl {} {})", get_x(&s, rn)?, bv(4, 64));
            put(&mut s, defs, rd, v)?;
        } else if matches!(op_c0, 0x9100_0000 | 0xD100_0000 | 0xF100_0000) {
            let a = get_x(&s, rn)?;
            let b = bv(((w >> 10) & 4095) as u64, 64);
            if (w >> 29) == 7 {
                s.flags = Some(bind_flags(defs, flags(&a, &b, true)));
            }
            if rd == 31 && (w >> 29) != 7 {
                return Err("stack update".into());
            }
            if rd != 31 {
                let op = if (w & 0x4000_0000) != 0 {
                    "bvsub"
                } else {
                    "bvadd"
                };
                put(&mut s, defs, rd, format!("({op} {a} {b})"))?;
            }
        } else if matches!(op_e0fc, 0xEB00_0000 | 0xAB00_0000 | 0x8B00_1000) {
            if op_e0fc == 0x8B00_1000 {
                let v = format!(
                    "(bvadd {} (bvshl {} {}))",
                    get_x(&s, rn)?,
                    get_x(&s, rm)?,
                    bv(4, 64)
                );
                put(&mut s, defs, rd, v)?;
            } else {
                let a = get_x(&s, rn)?;
                let b = get_x(&s, rm)?;
                let sub = (w & 0x4000_0000) != 0;
                s.flags = Some(bind_flags(defs, flags(&a, &b, sub)));
                if rd != 31 {
                    let op = if sub { "bvsub" } else { "bvadd" };
                    put(&mut s, defs, rd, format!("({op} {a} {b})"))?;
                }
            }
        } else if op_e00c == 0xDA80_0400 {
            // CSNEG
            let c = condition((w >> 12) & 15, s.flags.as_ref())?;
            let a = get_x(&s, rn)?;
            let b = get_x(&s, rm)?;
            put(&mut s, defs, rd, format!("(ite {c} {a} (bvneg {b}))"))?;
        } else if op_e00c == 0x1A80_0400 && rn == 31 && rm == 31 {
            let c = condition((w >> 12) & 15, s.flags.as_ref())?;
            put(
                &mut s,
                defs,
                rd,
                format!("(ite {c} {} {})", bv(0, 64), bv(1, 64)),
            )?;
        } else if op_ffe0 == 0x6F00_E400 {
            putd(&mut s, defs, rd, fp_of(&bv(0, 64)))?;
        } else if op_ffe0 == 0x1E6E_1000 {
            putd(&mut s, defs, rd, FP_ONE.into())?;
        } else if op_fc00 == 0x9E67_0000 {
            let a = get_x(&s, rn)?;
            putd(&mut s, defs, rd, fp_of(&a))?;
        } else if op_e0fc == 0x1E60_2800 {
            let a = get_d(&s, rn)?;
            let b = get_d(&s, rm)?;
            putd(&mut s, defs, rd, plus(&a, &b))?;
        } else if op_e0fc1f == 0x1E60_2000 {
            let a = get_d(&s, rn)?;
            let b = get_d(&s, rm)?;
            s.flags = Some(bind_flags(defs, compare(&a, &b)));
        } else if op_e00c10 == 0x1E60_0400 {
            // FCCMP
            let test = bind_def(defs, condition((w >> 12) & 15, s.flags.as_ref())?, "Bool");
            let a = get_d(&s, rn)?;
            let b = get_d(&s, rm)?;
            let cmp = compare(&a, &b);
            let f0 = format!(
                "(ite {test} {} {})",
                cmp.0,
                if (rd & 8) != 0 { "true" } else { "false" }
            );
            let f1 = format!(
                "(ite {test} {} {})",
                cmp.1,
                if (rd & 4) != 0 { "true" } else { "false" }
            );
            let f2 = format!(
                "(ite {test} {} {})",
                cmp.2,
                if (rd & 2) != 0 { "true" } else { "false" }
            );
            let f3 = format!(
                "(ite {test} {} {})",
                cmp.3,
                if (rd & 1) != 0 { "true" } else { "false" }
            );
            s.flags = Some(bind_flags(defs, (f0, f1, f2, f3)));
        } else if matches!(
            op_e00c,
            0xFC40_0400 | 0xF840_0400 | 0xF840_0000 | 0x3CC0_0400
        ) {
            let op = op_e00c;
            let delta = signed((w >> 12) & 511, 9);
            let addr = get_x(&s, rn)?;
            if op == 0xF840_0000 {
                let a = bind_def(defs, bv_add_signed(&addr, delta), "(_ BitVec 64)");
                let v = do_read(&mut s, a)?;
                put(&mut s, defs, rd, v)?;
            } else {
                if op == 0xFC40_0400 {
                    let v = do_read(&mut s, addr.clone())?;
                    putd(&mut s, defs, rd, fp_of(&v))?;
                } else if op == 0x3CC0_0400 {
                    let a = do_read(&mut s, addr.clone())?;
                    let addr8 = bind_def(defs, bv_add_signed(&addr, 8), "(_ BitVec 64)");
                    let b = do_read(&mut s, addr8)?;
                    putd(&mut s, defs, rd, fp_of(&a))?;
                    s.q.insert(rd, (a, b));
                } else {
                    if rd == rn {
                        return Err("overlapping writeback".into());
                    }
                    let v = do_read(&mut s, addr.clone())?;
                    put(&mut s, defs, rd, v)?;
                }
                put(&mut s, defs, rn, bv_add_signed(&addr, delta))?;
            }
        } else if op_c0 == 0xF940_0000 {
            let off = (8 * ((w >> 10) & 4095)) as i64;
            let addr = bind_def(defs, bv_add_signed(&get_x(&s, rn)?, off), "(_ BitVec 64)");
            let v = do_read(&mut s, addr)?;
            put(&mut s, defs, rd, v)?;
        } else if matches!(op_c0, 0x6D40_0000 | 0x6CC0_0000) {
            let delta = signed((w >> 15) & 127, 7) * 8;
            let post = op_c0 == 0x6CC0_0000;
            let base_reg = get_x(&s, rn)?;
            let addr = if post {
                base_reg
            } else {
                bind_def(defs, bv_add_signed(&base_reg, delta), "(_ BitVec 64)")
            };
            let other = (w >> 10) & 31;
            if rd == other {
                return Err("overlapping destinations".into());
            }
            let a = do_read(&mut s, addr.clone())?;
            let addr8 = bind_def(defs, bv_add_signed(&addr, 8), "(_ BitVec 64)");
            let b = do_read(&mut s, addr8)?;
            putd(&mut s, defs, rd, fp_of(&a))?;
            putd(&mut s, defs, other, fp_of(&b))?;
            if post {
                put(&mut s, defs, rn, bv_add_signed(&addr, delta))?;
            }
        } else if op_e0fc == 0x3CA0_7800 {
            let ptr = bind_def(
                defs,
                format!(
                    "(bvadd {} (bvshl {} {}))",
                    get_x(&s, rn)?,
                    get_x(&s, rm)?,
                    bv(4, 64)
                ),
                "(_ BitVec 64)",
            );
            let pair =
                s.q.get(&rd)
                    .cloned()
                    .ok_or_else(|| format!("undefined vector register q{rd}"))?;
            s.writes.push((ptr, pair));
        } else {
            return Err(format!(
                "unsupported loop instruction {w:08x} at +{}",
                4 * pc
            ));
        }

        todo.push((pc + 1, s, seen));
    }

    Ok((exits, covered))
}

struct Template {
    header: usize,
    first: u64,
    minimum: u64,
    mode: &'static str,
    inputs_decl: &'static str,
    post_decl: &'static str,
    functional_ctrl: (usize, u32),
    memory_ctrl: (usize, u32),
}

fn template_of(kind: &str) -> Result<Template, String> {
    match kind {
        "prefix_ge" => Ok(Template {
            header: 5,
            first: 0,
            minimum: 1,
            mode: "read",
            inputs_decl: "read (i64, f64)[] target f64",
            post_decl: "first inclusive prefix sum >= target else length",
            functional_ctrl: (8, 1),
            memory_ctrl: (5, 64),
        }),
        "adjacent_checked" => Ok(Template {
            header: 7,
            first: 1,
            minimum: 2,
            mode: "read",
            inputs_decl: "read (i64, f64)[] step i64",
            post_decl: "every consecutive timestamp equals previous + step without overflow",
            functional_ctrl: (12, 1),
            memory_ctrl: (7, 4096),
        }),
        "compact_distance" => Ok(Template {
            header: 11,
            first: 0,
            minimum: 1,
            mode: "compact",
            inputs_decl: "write (i64, i64)[] center i64",
            post_decl: "stable prefix where abs(first - center) <= 10000, return count",
            functional_ctrl: (16, 1),
            memory_ctrl: (19, 65536),
        }),
        "partition" => Ok(Template {
            header: 14,
            first: 1,
            minimum: 3,
            mode: "read",
            inputs_decl: "read (f64, f64)[]",
            post_decl:
                "at least three ordered inclusive ranges from -inf to +inf with unit adjacency",
            functional_ctrl: (18, 1),
            memory_ctrl: (15, 32),
        }),
        _ => Err("unknown induction rule".into()),
    }
}

struct ProofBundle {
    defs: Vec<String>,
    obligations: Vec<(String, String, String)>,
}

fn build_obligations(words: &[u32], kind: &str) -> Result<ProofBundle, String> {
    let tpl = template_of(kind)?;
    let mut defs: Vec<String> = Vec::new();
    let target = bind_def(&mut defs, fp_of("parameter"), FP);
    let addr = |j: &str| format!("(bvadd base (bvshl {j} {}))", bv(4, 64));
    let end = bind_def(&mut defs, addr("n"), "(_ BitVec 64)");
    let domain = bind_def(
        &mut defs,
        format!(
            "(and (distinct base {}) (= (bvand base {}) {}) (bvule n {}) (bvuge {end} base))",
            bv(0, 64),
            bv(7, 64),
            bv(0, 64),
            bv((1u64 << 59) - 1, 64)
        ),
        "Bool",
    );

    let invariant = |j: String, count: String, total: String| -> LoopState {
        let mut x = crate::json::Regs::new();
        let mut d = crate::json::Regs::new();
        match kind {
            "prefix_ge" => {
                x.insert(1, "n".into());
                x.insert(8, j.clone());
                x.insert(9, format!("(bvshl (bvsub n {j}) {})", bv(4, 64)));
                x.insert(10, format!("(bvadd {} {})", addr(&j), bv(8, 64)));
                d.insert(0, target.clone());
                d.insert(1, total);
            }
            "adjacent_checked" => {
                x.insert(0, bv(1, 64));
                x.insert(2, "parameter".into());
                x.insert(8, format!("(bvadd (bvsub n {j}) {})", bv(2, 64)));
                x.insert(9, addr(&j));
            }
            "compact_distance" => {
                x.insert(0, count);
                x.insert(1, "n".into());
                x.insert(2, "parameter".into());
                x.insert(8, "base".into());
                x.insert(9, bv(10001, 64));
                x.insert(10, format!("(bvsub n {j})"));
                x.insert(11, addr(&j));
                x.insert(12, addr(&j));
            }
            _ => {
                x.insert(0, bv(0, 64));
                x.insert(8, addr(&j));
                x.insert(9, end.clone());
                d.insert(0, total);
                d.insert(1, FP_ONE.into());
            }
        }
        LoopState::new(x, d)
    };

    let matches = |s: &LoopState, rf: &LoopState| -> Result<String, String> {
        let mut terms = Vec::new();
        for (r, v) in &rf.x {
            let got =
                s.x.get(r)
                    .ok_or_else(|| format!("missing x{r} in invariant"))?;
            terms.push(crate::json::s2("=", got, v));
        }
        for (r, v) in &rf.d {
            let got =
                s.d.get(r)
                    .ok_or_else(|| format!("missing d{r} in invariant"))?;
            terms.push(crate::json::s2("=", got, v));
        }
        Ok(format!("(and {})", terms.join(" ")))
    };

    let mut proof: Vec<(String, String, String)> = Vec::new();
    let mut seen: BTreeSet<usize> = BTreeSet::new();

    for entry in [true, false] {
        let pre = if entry {
            domain.clone()
        } else {
            bind_def(
                &mut defs,
                format!(
                    "(and {domain} (bvuge n {}) (bvuge i {}) (bvult i n) (bvule k i))",
                    bv(tpl.minimum, 64),
                    bv(tpl.first, 64)
                ),
                "Bool",
            )
        };

        let (initial, operands, addresses, go, ret, rf, write_perm): (
            LoopState,
            Vec<&str>,
            Vec<String>,
            String,
            String,
            LoopState,
            String,
        ) = if entry {
            let mut ix = crate::json::Regs::new();
            ix.insert(0, "base".into());
            ix.insert(1, "n".into());
            if kind == "compact_distance" || kind == "adjacent_checked" {
                ix.insert(2, "parameter".into());
            }
            let mut id = crate::json::Regs::new();
            if kind == "prefix_ge" {
                id.insert(0, target.clone());
            }
            let init = LoopState::new(ix, id);
            let operands = if kind == "partition" {
                vec!["first", "second"]
            } else {
                vec![]
            };
            let addresses = if kind == "partition" {
                vec!["base".into(), format!("(bvadd base {})", bv(8, 64))]
            } else {
                vec![]
            };
            let mut go = format!("(bvuge n {})", bv(tpl.minimum, 64));
            if kind == "partition" {
                go = format!(
                    "(and {go} (fp.eq {} {FP_NEG_INF}) (not (fp.isNaN {})))",
                    fp_of("first"),
                    fp_of("second")
                );
            }
            let ret = if kind == "prefix_ge" {
                "n".into()
            } else {
                bv((kind == "adjacent_checked") as u64, 64)
            };
            let total = if kind == "partition" {
                fp_of("second")
            } else {
                fp_of(&bv(0, 64))
            };
            let rf = invariant(bv(tpl.first, 64), bv(0, 64), total);
            (init, operands, addresses, go, ret, rf, "false".into())
        } else {
            let init = invariant("i".into(), "k".into(), "accumulator".into());
            let ip1 = format!("(bvadd i {})", bv(1, 64));
            let more = format!("(bvult {ip1} n)");
            match kind {
                "prefix_ge" => {
                    let total = bind_def(&mut defs, plus("accumulator", &fp_of("second")), FP);
                    let hit = bind_def(
                        &mut defs,
                        crate::json::s2("fp.geq", &total, &target),
                        "Bool",
                    );
                    let go = format!("(and {more} (not {hit}))");
                    let ret = format!("(ite {hit} i n)");
                    let rf = invariant(ip1, "k".into(), total);
                    (
                        init,
                        vec!["second"],
                        vec![format!("(bvadd {} {})", addr("i"), bv(8, 64))],
                        go,
                        ret,
                        rf,
                        "false".into(),
                    )
                }
                "adjacent_checked" => {
                    let good = bind_def(
                        &mut defs,
                        format!(
                            "(= (bvadd {} {}) {})",
                            extend("first", 1, true),
                            extend("parameter", 1, true),
                            extend("second", 1, true)
                        ),
                        "Bool",
                    );
                    let go = crate::json::s2("and", &more, &good);
                    let ret = format!("(ite {good} {} {})", bv(1, 64), bv(0, 64));
                    let rf = invariant(ip1, "k".into(), "accumulator".into());
                    let im1 = format!("(bvsub i {})", bv(1, 64));
                    (
                        init,
                        vec!["first", "second"],
                        vec![addr(&im1), addr("i")],
                        go,
                        ret,
                        rf,
                        "false".into(),
                    )
                }
                "compact_distance" => {
                    let delta = bind_def(
                        &mut defs,
                        format!(
                            "(bvsub {} {})",
                            extend("first", 1, true),
                            extend("parameter", 1, true)
                        ),
                        "(_ BitVec 65)",
                    );
                    let write = bind_def(
                        &mut defs,
                        format!(
                            "(and (bvsge {delta} (bvneg (_ bv10000 65))) (bvsle {delta} (_ bv10000 65)))"
                        ),
                        "Bool",
                    );
                    let ret = bind_def(
                        &mut defs,
                        format!("(ite {write} (bvadd k {}) k)", bv(1, 64)),
                        "(_ BitVec 64)",
                    );
                    let rf = invariant(ip1, ret.clone(), "accumulator".into());
                    let ai = addr("i");
                    (
                        init,
                        vec!["first", "second", "first"],
                        vec![ai.clone(), format!("(bvadd {ai} {})", bv(8, 64)), ai],
                        more,
                        ret,
                        rf,
                        write,
                    )
                }
                _ => {
                    let good = bind_def(
                        &mut defs,
                        format!(
                            "(and (fp.eq {} {}) (fp.leq {} {}))",
                            plus("accumulator", FP_ONE),
                            fp_of("first"),
                            fp_of("first"),
                            fp_of("second")
                        ),
                        "Bool",
                    );
                    let go = crate::json::s2("and", &more, &good);
                    let ret = format!(
                        "(ite (and {good} (fp.eq {} {FP_POS_INF})) {} {})",
                        fp_of("second"),
                        bv(1, 64),
                        bv(0, 64)
                    );
                    let rf = invariant(ip1, "k".into(), fp_of("second"));
                    let ai = addr("i");
                    (
                        init,
                        vec!["first", "second"],
                        vec![ai.clone(), format!("(bvadd {ai} {})", bv(8, 64))],
                        go,
                        ret,
                        rf,
                        "false".into(),
                    )
                }
            }
        };

        let (exits, covered) = walk(
            words,
            if entry { 0 } else { tpl.header },
            tpl.header,
            initial,
            &operands,
            &mut defs,
        )?;
        seen.extend(covered);
        let phase = if entry { "entry" } else { "step" };
        let all_paths = if exits.len() == 1 {
            exits[0].1.path.clone()
        } else {
            format!(
                "(or {})",
                exits
                    .iter()
                    .map(|(_, s)| s.path.as_str())
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        proof.push((format!("{phase} total"), pre.clone(), all_paths));

        for (j, (action, s)) in exits.iter().enumerate() {
            let guard = bind_def(&mut defs, format!("(and {pre} {})", s.path), "Bool");
            for (h, ptr) in s.loads.iter().enumerate() {
                let goal = format!(
                    "(and (= {ptr} {}) (bvuge {ptr} base) (bvule {ptr} (bvsub {end} {})) (bvuge {end} {}))",
                    addresses[h],
                    bv(8, 64),
                    bv(8, 64)
                );
                proof.push((format!("{phase} {j} load"), guard.clone(), goal));
            }
            let has_write = if s.writes.len() == 1 { "true" } else { "false" };
            proof.push((
                format!("{phase} {j} permission"),
                guard.clone(),
                crate::json::s2("=", has_write, &write_perm),
            ));
            if s.writes.len() > 1 {
                return Err("multiple stores".into());
            }
            if let Some((ptr, (v, u))) = s.writes.first() {
                let store_goal = format!(
                    "(and (= {ptr} {}) (bvule {ptr} {}) (bvuge {ptr} base) (bvule {ptr} (bvsub {end} {})) (bvuge {end} {}) (= {v} first) (= {u} second) (bvule (bvadd k {}) (bvadd i {})))",
                    addr("k"),
                    addr("i"),
                    bv(16, 64),
                    bv(16, 64),
                    bv(1, 64),
                    bv(1, 64)
                );
                proof.push((format!("{phase} {j} store"), guard.clone(), store_goal));
                let other_addr = addr("other_row");
                let frame_goal = format!(
                    "(=> (and (bvult other_row n) (distinct other_row k)) (or (bvule (bvadd {ptr} {}) {other_addr}) (bvule (bvadd {other_addr} {}) {ptr})))",
                    bv(16, 64),
                    bv(16, 64)
                );
                proof.push((format!("{phase} {j} frame"), guard.clone(), frame_goal));
            }
            if *action == ExitAction::Step {
                proof.push((format!("{phase} {j} continue"), guard.clone(), go.clone()));
                proof.push((
                    format!("{phase} {j} invariant"),
                    guard.clone(),
                    matches(s, &rf)?,
                ));
                if !entry {
                    proof.push((
                        format!("{phase} {j} rank"),
                        guard.clone(),
                        format!("(bvult (bvsub n (bvadd i {})) (bvsub n i))", bv(1, 64)),
                    ));
                } else {
                    proof.push((
                        format!("{phase} {j} initial rank"),
                        guard.clone(),
                        format!("(bvugt n {})", bv(tpl.first, 64)),
                    ));
                }
            } else {
                let x0 =
                    s.x.get(&0)
                        .ok_or_else(|| "missing x0 on exit".to_string())?;
                proof.push((
                    format!("{phase} {j} exit"),
                    guard.clone(),
                    format!("(and (not {go}) (= {x0} {ret}))"),
                ));
            }
        }
    }

    if seen.len() != words.len() {
        return Err("unaccounted loop instruction".into());
    }

    Ok(ProofBundle {
        defs,
        obligations: proof,
    })
}

fn parse_get_value_map(lines: &[String]) -> BTreeMap<String, Json> {
    let joined = lines.join(" ");
    let mut state = BTreeMap::new();
    for var in [
        "base",
        "n",
        "i",
        "k",
        "parameter",
        "first",
        "second",
        "accumulator",
        "other_row",
    ] {
        let needle = format!("({var} ");
        if let Some(pos) = joined.find(&needle) {
            let rest = &joined[pos + needle.len()..];
            // Read balanced s-expression or atom up to matching ')'
            let mut depth = 0i32;
            let mut end = rest.len();
            for (idx, ch) in rest.char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        if depth == 0 {
                            end = idx;
                            break;
                        }
                        depth -= 1;
                    }
                    _ => {}
                }
            }
            state.insert(var.to_string(), Json::Str(rest[..end].trim().to_string()));
        }
    }
    state
}

fn solve_obligations(
    defs: &[String],
    obligations: &[(String, String, String)],
) -> Result<(Option<Json>, String), String> {
    let mut child = Command::new("z3")
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn z3: {e}"))?;

    let mut stdin = child
        .stdin
        .take()
        .ok_or_else(|| "missing z3 stdin".to_string())?;
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| "missing z3 stdout".to_string())?;
    let mut stderr = child
        .stderr
        .take()
        .ok_or_else(|| "missing z3 stderr".to_string())?;
    let mut reader = BufReader::new(stdout);

    let mut header = String::from(
        "(set-logic QF_FPBV)\n\
         (set-option :timeout 6500)\n\
         (get-info :version)\n\
         (declare-const base (_ BitVec 64))\n\
         (declare-const n (_ BitVec 64))\n\
         (declare-const i (_ BitVec 64))\n\
         (declare-const k (_ BitVec 64))\n\
         (declare-const parameter (_ BitVec 64))\n\
         (declare-const first (_ BitVec 64))\n\
         (declare-const second (_ BitVec 64))\n\
         (declare-const accumulator (_ FloatingPoint 11 53))\n\
         (declare-const other_row (_ BitVec 64))\n",
    );
    for d in defs {
        header.push_str(d);
        header.push('\n');
    }
    stdin
        .write_all(header.as_bytes())
        .and_then(|_| stdin.flush())
        .map_err(|e| format!("failed to write z3 header: {e}"))?;

    let mut ver_line = String::new();
    let n_read = reader
        .read_line(&mut ver_line)
        .map_err(|e| format!("failed to read z3 version: {e}"))?;
    if n_read == 0 {
        let _ = child.wait();
        return Err("missing z3 version".into());
    }
    let ver = parse_z3_info_version(ver_line.trim());

    for (label, guard, goal) in obligations {
        let step = format!("(push)\n(assert (and {guard} (not {goal})))\n(check-sat)\n");
        stdin
            .write_all(step.as_bytes())
            .and_then(|_| stdin.flush())
            .map_err(|e| format!("failed to write z3 query: {e}"))?;
        let mut ans = String::new();
        let got = reader
            .read_line(&mut ans)
            .map_err(|e| format!("failed to read z3 answer: {e}"))?;
        if got == 0 {
            let _ = child.wait();
            return Err("incomplete loop solver response".into());
        }
        match ans.trim() {
            "unsat" => {
                stdin
                    .write_all(b"(pop)\n")
                    .map_err(|e| format!("failed to write z3 pop: {e}"))?;
            }
            "sat" => {
                stdin
                    .write_all(
                        b"(get-value (base n i k parameter first second accumulator other_row))\n(exit)\n",
                    )
                    .and_then(|_| stdin.flush())
                    .map_err(|e| format!("failed to request z3 model: {e}"))?;
                drop(stdin);
                let mut model_out = String::new();
                reader
                    .read_to_string(&mut model_out)
                    .map_err(|e| format!("failed to read z3 model: {e}"))?;
                let status = child
                    .wait()
                    .map_err(|e| format!("failed to wait on z3: {e}"))?;
                if !status.success() {
                    return Err(format!("z3 exited with status {status}"));
                }
                let wlines: Vec<String> = model_out.lines().map(String::from).collect();
                let mut out = BTreeMap::new();
                out.insert("failed".into(), Json::Str(label.clone()));
                out.insert("state".into(), Json::Obj(parse_get_value_map(&wlines)));
                return Ok((Some(Json::Obj(out)), ver));
            }
            _ => {
                drop(stdin);
                if child.wait().is_err() {
                    let _ = child.kill();
                }
                return Err(format!("inconclusive loop {label}"));
            }
        }
    }

    stdin
        .write_all(b"(exit)\n")
        .and_then(|_| stdin.flush())
        .map_err(|e| format!("failed to close z3 session: {e}"))?;
    drop(stdin);
    let mut err_text = String::new();
    stderr
        .read_to_string(&mut err_text)
        .map_err(|e| format!("failed to read z3 stderr: {e}"))?;
    let status = child
        .wait()
        .map_err(|e| format!("failed to wait on z3: {e}"))?;
    if !status.success() || !err_text.trim().is_empty() {
        return Err(format!("z3 error: {}", err_text.trim()));
    }
    Ok((None, ver))
}

fn parse_slice_int(v: &Json) -> Result<i128, String> {
    match v {
        Json::Int(x) if *x >= MIN_I64 && *x <= MAX_I64 => Ok(*x),
        _ => Err("invalid slice integer".into()),
    }
}

fn parse_slice_double(v: &Json) -> Result<f64, String> {
    let s = v
        .as_str()
        .ok_or_else(|| "invalid slice double".to_string())?;
    if s.len() != 16 || !s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err("invalid slice double".into());
    }
    let bits = u64::from_str_radix(s, 16).map_err(|_| "invalid slice double".to_string())?;
    Ok(f64::from_bits(bits))
}

pub struct ScanContract {
    pub name: String,
    pub machine: String,
    pub check: String,
}

impl ScanContract {
    pub fn parse(source: &str) -> Result<Self, String> {
        let lines: Vec<String> = source
            .lines()
            .map(|l| l.split('#').next().unwrap_or("").trim().to_string())
            .filter(|l| !l.is_empty())
            .collect();
        if lines.len() != 7 {
            return Err("invalid scan declarations".into());
        }
        let token = |i: usize, prefix: &str| -> Result<String, String> {
            lines[i]
                .strip_prefix(prefix)
                .and_then(|rest| rest.strip_prefix(' '))
                .filter(|s| is_ident(s))
                .map(String::from)
                .ok_or_else(|| format!("expected {prefix}"))
        };
        let name = token(0, "law")?;
        let machine = token(1, "machine arm64-macos")?;
        let check = token(2, "abi scan")?;
        let tpl = template_of(&check)?;
        let expected_tail = [
            format!("input {}", tpl.inputs_decl),
            format!("check {check} = {}", tpl.post_decl),
            format!("reject {check}: instruction and bounds"),
            "cover empty singleton many both".to_string(),
        ];
        if lines[3..] != expected_tail {
            return Err("bad scan specification".into());
        }
        Ok(Self {
            name,
            machine,
            check,
        })
    }

    pub fn replay(&self, doc: &Json) -> Result<usize, String> {
        let kind = self.check.as_str();
        let rows = doc.as_arr().ok_or_else(|| "bad scan rows".to_string())?;
        if rows.is_empty() || rows.len() > 1000 {
            return Err("bad scan rows".into());
        }
        let mut sizes: BTreeSet<usize> = BTreeSet::new();
        let mut outcomes: BTreeSet<bool> = BTreeSet::new();

        for r in rows {
            let obj = r.as_obj().ok_or_else(|| "bad scan fields".to_string())?;
            let valid_keys = if kind == "compact_distance" {
                obj.len() == 3
                    && obj.contains_key("inputs")
                    && obj.contains_key("result")
                    && obj.contains_key("after")
            } else {
                obj.len() == 2 && obj.contains_key("inputs") && obj.contains_key("result")
            };
            if !valid_keys {
                return Err("bad scan fields".into());
            }
            let args = obj["inputs"]
                .as_arr()
                .ok_or_else(|| "bad scan arguments".to_string())?;
            let want_args = if kind == "partition" { 1 } else { 2 };
            if args.len() != want_args {
                return Err("bad scan arguments".into());
            }
            let data = args
                .last()
                .and_then(Json::as_arr)
                .ok_or_else(|| "bad slice length".to_string())?;
            if data.len() > 65536 {
                return Err("bad slice length".into());
            }
            let n = data.len();
            sizes.insert(n.min(2));

            let value: i128 = match kind {
                "prefix_ge" => {
                    let target = parse_slice_double(&args[0])?;
                    let mut total = 0.0f64;
                    let mut out = n;
                    for (j, item) in data.iter().enumerate() {
                        total += parse_slice_double(item)?;
                        if total >= target && out == n {
                            out = j;
                        }
                    }
                    outcomes.insert(out != n);
                    out as i128
                }
                "adjacent_checked" => {
                    let step = parse_slice_int(&args[0])?;
                    let mut times = Vec::with_capacity(n);
                    for item in data {
                        times.push(parse_slice_int(item)?);
                    }
                    let ok = times.windows(2).all(|w| w[0] + step == w[1]);
                    outcomes.insert(ok);
                    ok as i128
                }
                "compact_distance" => {
                    let median = parse_slice_int(&args[0])?;
                    let after_arr = obj["after"]
                        .as_arr()
                        .ok_or_else(|| "invalid output size".to_string())?;
                    if after_arr.len() != n {
                        return Err("invalid output size".into());
                    }
                    let parse_pair = |x: &Json| -> Result<[i128; 2], String> {
                        let a = x.as_arr().ok_or_else(|| "invalid record".to_string())?;
                        if a.len() != 2 {
                            return Err("invalid record".into());
                        }
                        Ok([parse_slice_int(&a[0])?, parse_slice_int(&a[1])?])
                    };
                    let mut pairs = Vec::with_capacity(n);
                    for item in data {
                        pairs.push(parse_pair(item)?);
                    }
                    let mut after = Vec::with_capacity(n);
                    for item in after_arr {
                        let a = item.as_arr().ok_or_else(|| "invalid pair".to_string())?;
                        if a.len() != 2 {
                            return Err("invalid pair".into());
                        }
                        after.push([parse_slice_int(&a[0])?, parse_slice_int(&a[1])?]);
                    }
                    let mut kept: Vec<[i128; 2]> = Vec::new();
                    for &p in &pairs {
                        let keep = (p[0] - median).abs() <= 10000;
                        outcomes.insert(keep);
                        if keep {
                            kept.push(p);
                        }
                    }
                    let count = kept.len();
                    let mut expected_after = kept;
                    expected_after.extend_from_slice(&pairs[count..]);
                    if after != expected_after {
                        return Err("wrong stable compaction".into());
                    }
                    count as i128
                }
                "partition" => {
                    let mut intervals = Vec::with_capacity(n);
                    for item in data {
                        let a = item.as_arr().ok_or_else(|| "invalid record".to_string())?;
                        if a.len() != 2 {
                            return Err("invalid record".into());
                        }
                        intervals.push((parse_slice_double(&a[0])?, parse_slice_double(&a[1])?));
                    }
                    let ok = n >= 3
                        && intervals[0].0 == f64::NEG_INFINITY
                        && intervals[n - 1].1 == f64::INFINITY
                        && intervals.iter().all(|&(a, b)| a <= b)
                        && intervals.windows(2).all(|w| w[0].1 + 1.0 == w[1].0);
                    outcomes.insert(ok);
                    ok as i128
                }
                _ => return Err("unknown induction rule".into()),
            };

            if parse_slice_int(&obj["result"])? != value {
                return Err("scan replay mismatch".into());
            }
        }

        if sizes.len() != 3
            || !sizes.contains(&0)
            || !sizes.contains(&1)
            || !sizes.contains(&2)
            || outcomes.len() != 2
        {
            return Err("incomplete scan coverage".into());
        }
        Ok(rows.len())
    }
}

pub fn verify(spec_path: &Path, trace_path: &Path, binary_path: &Path) -> Result<Json, String> {
    let raw_spec =
        fs::read(spec_path).map_err(|e| format!("cannot read {}: {e}", spec_path.display()))?;
    let source =
        std::str::from_utf8(&raw_spec).map_err(|_| "invalid UTF-8 in law file".to_string())?;
    let law = ScanContract::parse(source)?;

    let raw_trace = fs::read(trace_path)
        .map_err(|e| format!("cannot read trace {}: {e}", trace_path.display()))?;
    let trace_str =
        std::str::from_utf8(&raw_trace).map_err(|_| "invalid UTF-8 in trace".to_string())?;
    let trace_doc = json::parse_strict(trace_str)?;
    let rows = law.replay(&trace_doc)?;

    let image = fs::read(binary_path)
        .map_err(|e| format!("cannot read binary {}: {e}", binary_path.display()))?;
    let (off, body, _) = extract_function(&image, &law.machine, false, 256)?;
    let words = instructions(&body)?;
    let kind = law.check.as_str();
    let tpl = template_of(kind)?;

    let bundle = build_obligations(&words, kind)?;
    let (err, solver_ver) = solve_obligations(&bundle.defs, &bundle.obligations)?;
    if let Some(cex) = err {
        return Err(format!("loop violates {kind}: {}", cex.to_json_string()));
    }

    let run_control = |pair: (usize, u32), memory: bool| -> Result<Json, String> {
        let (idx, bit) = pair;
        if idx >= words.len() {
            return Err("undetected scan mutation".into());
        }
        let mut bad = words.clone();
        bad[idx] ^= bit;
        let cand = build_obligations(&bad, kind)?;
        let filtered: Vec<(String, String, String)> = cand
            .obligations
            .into_iter()
            .filter(|(label, _, _)| {
                if memory {
                    label.ends_with("load") || label.ends_with("store")
                } else {
                    label.ends_with("continue")
                        || label.ends_with("exit")
                        || label.ends_with("permission")
                }
            })
            .collect();
        let (example, _) = solve_obligations(&cand.defs, &filtered)?;
        let cex = example.ok_or_else(|| "undetected scan mutation".to_string())?;
        let mut ctrl = BTreeMap::new();
        ctrl.insert("after".into(), Json::Str(format!("{:08x}", bad[idx])));
        ctrl.insert("before".into(), Json::Str(format!("{:08x}", words[idx])));
        ctrl.insert("counterexample".into(), cex);
        ctrl.insert("offset".into(), Json::Num((idx * 4) as f64));
        Ok(Json::Obj(ctrl))
    };

    let mutation = run_control(tpl.functional_ctrl, false)?;
    let memory_control = run_control(tpl.memory_ctrl, true)?;

    let exe_bytes = std::env::current_exe()
        .and_then(fs::read)
        .unwrap_or_default();
    let exe_hash = sha256_hex(&exe_bytes);
    let paths_count = bundle
        .obligations
        .iter()
        .filter(|(label, _, _)| label.ends_with("continue") || label.ends_with("exit"))
        .count();

    let mut m = BTreeMap::new();
    m.insert("abi".into(), Json::Str("scan".into()));
    m.insert("access".into(), Json::Str(tpl.mode.into()));
    m.insert("checker".into(), Json::Str(exe_hash.clone()));
    m.insert("code".into(), Json::Str(sha256_hex(&body)));
    m.insert("image".into(), Json::Str(sha256_hex(&image)));
    m.insert(
        "induction".into(),
        Json::Num(bundle.obligations.len() as f64),
    );
    m.insert("instructions".into(), Json::Num(words.len() as f64));
    m.insert("memory_control".into(), memory_control);
    m.insert("mutation".into(), mutation);
    m.insert("offset".into(), Json::Num(off as f64));
    m.insert(
        "padding".into(),
        Json::Num((body.len() - 4 * words.len()) as f64),
    );
    m.insert("paths".into(), Json::Num(paths_count as f64));
    m.insert("paths_checker".into(), Json::Str(exe_hash.clone()));
    m.insert("rank".into(), Json::Str("length - index".into()));
    m.insert("solver_api".into(), Json::Str(solver_ver.clone()));
    m.insert("stride".into(), Json::Num(16.0));
    m.insert("symbol".into(), Json::Str(law.machine));
    m.insert("target".into(), Json::Str("arm64-macos".into()));
    m.insert("template".into(), Json::Str(kind.into()));

    let obligations = vec![
        Json::Str(format!("prove {}", law.check)),
        Json::Str(format!("reject {}", law.check)),
        Json::Str("cover scan".into()),
    ];
    let mut out = BTreeMap::new();
    out.insert("checker".into(), Json::Str(exe_hash));
    out.insert("engine".into(), Json::Str("rust-native".into()));
    out.insert("implementation".into(), Json::Str("replayed".into()));
    out.insert("law".into(), Json::Str(law.name));
    out.insert("machine".into(), Json::Obj(m));
    out.insert("obligations".into(), Json::Arr(obligations));
    out.insert("rows".into(), Json::Num(rows as f64));
    out.insert("solver".into(), Json::Str(solver_ver));
    out.insert("source".into(), Json::Str(sha256_hex(&raw_spec)));
    out.insert("trace".into(), Json::Str(sha256_hex(&raw_trace)));
    out.insert("version".into(), Json::Num(1.0));
    Ok(Json::Obj(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    const DEPTH: [u32; 17] = [
        0xb4000181, 0xd2800008, 0xd37cec29, 0x9100200a, 0x6f00e401, 0xfc410542, 0x1e622821,
        0x1e602020, 0x540000ca, 0x91000508, 0xf1004129, 0x54ffff41, 0xaa0103e0, 0xd65f03c0,
        0xaa0803e1, 0xaa0103e0, 0xd65f03c0,
    ];

    #[test]
    fn proves_prefix_ge_induction_and_rejects_corruptions() {
        let bundle = build_obligations(&DEPTH, "prefix_ge").unwrap();
        assert!(bundle
            .obligations
            .iter()
            .any(|(l, _, _)| l.ends_with(" rank")));
        let (err, _) = solve_obligations(&bundle.defs, &bundle.obligations).unwrap();
        assert!(err.is_none(), "{err:?}");

        for (i, b) in [(8usize, 1u32), (5, 64), (9, 1024)] {
            let mut bad = DEPTH.to_vec();
            bad[i] ^= b;
            let b_bad = build_obligations(&bad, "prefix_ge").unwrap();
            let (cex, _) = solve_obligations(&b_bad.defs, &b_bad.obligations).unwrap();
            assert!(cex.is_some(), "expected counterexample for flip at {i}");
        }

        assert!(build_obligations(&[0x14000000], "prefix_ge").is_err());
        assert!(build_obligations(&DEPTH[..DEPTH.len() - 1], "prefix_ge").is_err());
        let mut extra = DEPTH.to_vec();
        extra.push(RET);
        assert!(build_obligations(&extra, "prefix_ge").is_err());
    }

    #[test]
    fn replays_compact_distance_and_rejects_corrupt_tail() {
        let spec = r#"law Filter
machine arm64-macos filter
abi scan compact_distance
input write (i64, i64)[] center i64
check compact_distance = stable prefix where abs(first - center) <= 10000, return count
reject compact_distance: instruction and bounds
cover empty singleton many both"#;
        let c = ScanContract::parse(spec).unwrap();
        let ok = json::parse_strict(
            r#"[
              {"inputs":[0,[]],"result":0,"after":[]},
              {"inputs":[0,[[0,1]]],"result":1,"after":[[0,1]]},
              {"inputs":[0,[[10001,2],[-10000,3]]],"result":1,"after":[[-10000,3],[-10000,3]]}
            ]"#,
        )
        .unwrap();
        assert_eq!(c.replay(&ok).unwrap(), 3);

        let bad = json::parse_strict(
            r#"[
              {"inputs":[0,[]],"result":0,"after":[]},
              {"inputs":[0,[[0,1]]],"result":1,"after":[[0,1]]},
              {"inputs":[0,[[10001,2],[-10000,3]]],"result":1,"after":[[-10000,3],[1,3]]}
            ]"#,
        )
        .unwrap();
        let err = c.replay(&bad).unwrap_err();
        assert!(err.contains("stable compaction"), "{err}");
    }

    #[test]
    fn replays_adjacent_checked_and_partition_specs() {
        let adj_spec = r#"law Cadence
machine arm64-macos cadence
abi scan adjacent_checked
input read (i64, f64)[] step i64
check adjacent_checked = every consecutive timestamp equals previous + step without overflow
reject adjacent_checked: instruction and bounds
cover empty singleton many both"#;
        let adj = ScanContract::parse(adj_spec).unwrap();
        let adj_rows = json::parse_strict(
            r#"[
              {"inputs":[10,[]],"result":1},
              {"inputs":[10,[5]],"result":1},
              {"inputs":[10,[5,15,25]],"result":1},
              {"inputs":[10,[5,14]],"result":0},
              {"inputs":[1,[9223372036854775807,-9223372036854775808]],"result":0}
            ]"#,
        )
        .unwrap();
        assert_eq!(adj.replay(&adj_rows).unwrap(), 5);

        let part_spec = r#"law Buckets
machine arm64-macos buckets
abi scan partition
input read (f64, f64)[]
check partition = at least three ordered inclusive ranges from -inf to +inf with unit adjacency
reject partition: instruction and bounds
cover empty singleton many both"#;
        let part = ScanContract::parse(part_spec).unwrap();
        let part_rows = json::parse_strict(
            r#"[
              {"inputs":[[]],"result":0},
              {"inputs":[[["fff0000000000000","7ff0000000000000"]]],"result":0},
              {"inputs":[[["fff0000000000000","0000000000000000"],["3ff0000000000000","4000000000000000"],["4008000000000000","7ff0000000000000"]]],"result":1},
              {"inputs":[[["fff0000000000000","7ff8000000000000"],["3ff0000000000000","4000000000000000"],["4008000000000000","7ff0000000000000"]]],"result":0}
            ]"#,
        )
        .unwrap();
        assert_eq!(part.replay(&part_rows).unwrap(), 4);
    }
}
