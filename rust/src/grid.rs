//! Native Rust symbolic execution of Apple Silicon arm64 fixed schedules
//! (`abi schedule i64`), including SIMD `DUP.2D`, `ADD.2D`, `LDR Q`, and `STP Q`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use crate::arm64::{
    bv, condition, extend, extract, extract_function, instructions, neg, ConstRange, RET,
};
use crate::contract::{parse_z3_info_version, run_z3};
use crate::json::{self, Json};
use crate::sha256::sha256_hex;

const MAX_I64: i128 = (1i128 << 63) - 1;
const MIN_I64: i128 = -(1i128 << 63);

fn sign_ext_bits(v: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((v as i64) << shift) >> shift
}

fn calc_flags(a: &str, b: &str, sub: bool) -> (String, String, String, String) {
    let op = if sub { "bvsub" } else { "bvadd" };
    let v = format!("({op} {a} {b})");
    let n = format!("(bvslt {v} {})", bv(0, 64));
    let z = format!("(= {v} {})", bv(0, 64));
    let c = if sub {
        crate::json::s2("bvuge", a, b)
    } else {
        crate::json::s2("bvult", &v, a)
    };
    let wide = format!("({op} {} {})", extend(a, 1, true), extend(b, 1, true));
    let ov = format!("(distinct {wide} {})", extend(&v, 1, true));
    (n, z, c, ov)
}

pub struct ScheduleContract {
    pub name: String,
    pub machine: String,
    pub ms: Vec<i64>,
    pub last: i128,
    pub check: String,
}

fn is_ident(s: &str) -> bool {
    let mut cs = s.chars();
    matches!(cs.next(), Some(c) if c.is_ascii_alphabetic())
        && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

impl ScheduleContract {
    pub fn parse(source: &str) -> Result<Self, String> {
        let lines: Vec<String> = source
            .lines()
            .map(|l| l.split('#').next().unwrap_or("").trim().to_string())
            .filter(|l| !l.is_empty())
            .collect();
        let mut idx = 0usize;
        let take = |idx: &mut usize| -> Result<&str, String> {
            let s = lines
                .get(*idx)
                .map(String::as_str)
                .ok_or_else(|| "unexpected end of schedule contract".to_string())?;
            *idx += 1;
            Ok(s)
        };

        let name = take(&mut idx)?
            .strip_prefix("law ")
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected law <Name>".to_string())?
            .to_string();
        let machine = take(&mut idx)?
            .strip_prefix("machine arm64-macos ")
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected machine arm64-macos <sym>".to_string())?
            .to_string();
        if take(&mut idx)? != "abi schedule i64" {
            return Err("expected abi schedule i64".into());
        }
        if take(&mut idx)? != "input at: i64" {
            return Err("expected input at: i64".into());
        }
        let delays_raw = take(&mut idx)?
            .strip_prefix("output deadlines: ms = ")
            .ok_or_else(|| "expected output deadlines: ms = ...".to_string())?;
        let mut ms = Vec::new();
        for tok in delays_raw.split_whitespace() {
            let n: i64 = tok.parse().map_err(|_| "invalid delays".to_string())?;
            ms.push(n);
        }
        if ms.len() < 2
            || ms.len() > 32
            || ms[0] <= 0
            || (ms[ms.len() - 1] as i128) > MAX_I64 / 1000
            || ms.windows(2).any(|w| w[0] >= w[1])
        {
            return Err("invalid delays".into());
        }
        let last = MAX_I64 - (ms[ms.len() - 1] as i128) * 1000;
        let check = take(&mut idx)?
            .strip_prefix("check ")
            .and_then(|r| r.strip_suffix(" = exact_or_unchanged"))
            .map(str::trim)
            .filter(|s| is_ident(s))
            .ok_or_else(|| "expected check <name> = exact_or_unchanged".to_string())?
            .to_string();
        if take(&mut idx)? != format!("reject {check}: instruction and bounds") {
            return Err(format!("expected reject {check}: instruction and bounds"));
        }
        if take(&mut idx)? != "cover boundaries" {
            return Err("expected cover boundaries".into());
        }
        if idx != lines.len() {
            return Err("trailing contract".into());
        }
        Ok(Self {
            name,
            machine,
            ms,
            last,
            check,
        })
    }

    pub fn replay(&self, doc: &Json) -> Result<usize, String> {
        let rows = doc
            .as_arr()
            .ok_or_else(|| "schedule observations".to_string())?;
        if rows.len() < 6 || rows.len() > 256 {
            return Err("schedule observations".into());
        }
        let mut seen = BTreeSet::new();
        for row in rows {
            let obj = row.as_obj().ok_or_else(|| "schedule trace".to_string())?;
            if obj.len() != 3
                || !obj.contains_key("inputs")
                || !obj.contains_key("result")
                || !obj.contains_key("after")
            {
                return Err("schedule trace".into());
            }
            let inputs = obj["inputs"]
                .as_arr()
                .ok_or_else(|| "schedule trace".to_string())?;
            let after = obj["after"]
                .as_arr()
                .ok_or_else(|| "schedule trace".to_string())?;
            if inputs.len() != 1 || after.len() != self.ms.len() {
                return Err("schedule trace".into());
            }
            let as_i64 = |j: &Json| -> Result<i128, String> {
                match j {
                    Json::Int(v) if *v >= MIN_I64 && *v <= MAX_I64 => Ok(*v),
                    _ => Err("schedule word".into()),
                }
            };
            let at = as_i64(&inputs[0])?;
            let res = as_i64(&obj["result"])?;
            let ok = at >= 0 && at <= self.last;
            if res != (ok as i128) {
                return Err("schedule replay differs".into());
            }
            for (j, &m) in after.iter().zip(self.ms.iter()) {
                let got = as_i64(j)?;
                let want = if ok { at + (m as i128) * 1000 } else { -7 };
                if got != want {
                    return Err("schedule replay differs".into());
                }
            }
            seen.insert(at);
        }
        for need_at in [MIN_I64, -1, 0, self.last, self.last + 1, MAX_I64] {
            if !seen.contains(&need_at) {
                return Err("schedule extremes".into());
            }
        }
        Ok(rows.len())
    }
}

fn prove_schedule(
    law: &ScheduleContract,
    words: &[u32],
    offset: usize,
    image: &[u8],
    constants: &[ConstRange],
) -> Result<(Option<String>, usize, Vec<usize>, String), String> {
    let ok_expr = format!(
        "(and (bvsge at {}) (bvsle at {}))",
        bv(0, 64),
        bv(law.last as u64, 64)
    );
    let mut init_x = crate::json::Regs::new();
    init_x.insert(0u32, "at".to_string());

    type Flags = (String, String, String, String);
    type State = (
        usize,
        crate::json::Regs<String>,
        crate::json::Regs<(String, String)>,
        crate::json::Regs<i64>,
        Option<Flags>,
        crate::json::SmallMap<usize, String>,
        String,
    );

    let mut todo: Vec<State> = vec![(
        0,
        init_x,
        crate::json::Regs::new(),
        crate::json::Regs::new(),
        None,
        crate::json::SmallMap::new(),
        "true".into(),
    )];
    let mut visited = BTreeSet::new();
    let mut reads = BTreeSet::new();
    let mut exits: Vec<(String, String, crate::json::SmallMap<usize, String>)> = Vec::new();
    let mut defs: Vec<String> = Vec::new();

    let mut bind = |val: String, ty: &str| -> String {
        let k = format!("t{}", defs.len());
        defs.push(format!("(define-fun {k} () {ty} {val})"));
        k
    };

    while let Some((pc, mut x, mut q, mut pages, mut f, mut stores, mut g)) = todo.pop() {
        if pc >= words.len() || todo.len() + exits.len() >= 32 {
            return Err("schedule branch".into());
        }
        let w = words[pc];
        visited.insert(pc);
        let rd = w & 31;
        let rn = (w >> 5) & 31;
        let rm = (w >> 16) & 31;
        let op_e0fc = w & 0xFFE0_FC00;
        let op_c0 = w & 0xFFC0_0000;

        if w == RET {
            let ret = x
                .get(&0)
                .cloned()
                .ok_or_else(|| "missing return x0".to_string())?;
            exits.push((g, ret, stores));
            continue;
        }
        if matches!(w & 0x7F80_0000, 0x1280_0000 | 0x5280_0000 | 0x7280_0000) {
            let width = if (w >> 31) != 0 { 64 } else { 32 };
            let shift = ((w >> 21) & 3) * 16;
            if shift >= width {
                return Err("move shift".into());
            }
            let imm = (((w >> 5) & 65535) as u64) << shift;
            let op = (w >> 29) & 3;
            let mut val = bv(if op == 0 { !imm } else { imm }, 64);
            if op == 3 {
                let prev = x
                    .get(&rd)
                    .cloned()
                    .ok_or_else(|| "undefined movk reg".to_string())?;
                val = format!(
                    "(bvor {val} (bvand {prev} {}))",
                    bv(!(65535u64 << shift), 64)
                );
            }
            if width == 32 {
                val = extend(&extract(&val, 31, 0), 32, false);
            }
            if rd != 0 && !(2..=17).contains(&rd) {
                return Err("invalid scalar write".into());
            }
            pages.remove(&rd);
            x.insert(rd, bind(val, "(_ BitVec 64)"));
        } else if (w & 0xFFE0_FC1F) == 0xEB00_001F {
            let a = x
                .get(&rn)
                .cloned()
                .ok_or_else(|| "undefined cmp rn".to_string())?;
            let b = x
                .get(&rm)
                .cloned()
                .ok_or_else(|| "undefined cmp rm".to_string())?;
            let nf = calc_flags(&a, &b, true);
            f = Some((
                bind(nf.0, "Bool"),
                bind(nf.1, "Bool"),
                bind(nf.2, "Bool"),
                bind(nf.3, "Bool"),
            ));
        } else if (w & 0xFF00_0010) == 0x5400_0000 {
            let delta = sign_ext_bits((w >> 5) & 524287, 19);
            if delta <= 0 {
                return Err("schedule backedge".into());
            }
            let test = condition(rd & 15, f.as_ref())?;
            let taken = bind(crate::json::s2("and", &g, &test), "Bool");
            todo.push((
                (pc as i64 + delta) as usize,
                x.clone(),
                q.clone(),
                pages.clone(),
                f.clone(),
                stores.clone(),
                taken,
            ));
            g = bind(format!("(and {g} {})", neg(&test)), "Bool");
        } else if (w & 0xFFFF_FC00) == 0x4E08_0C00 {
            // DUP.2D
            if (8..16).contains(&rd) {
                return Err("saved vector".into());
            }
            let a = x
                .get(&rn)
                .cloned()
                .ok_or_else(|| "undefined dup rn".to_string())?;
            q.insert(rd, (a.clone(), a));
        } else if (w & 0x9F00_0000) == 0x9000_0000 {
            // ADRP
            if !(2..=17).contains(&rd) {
                return Err("page register".into());
            }
            x.remove(&rd);
            let delta = sign_ext_bits((((w >> 5) & 524287) << 2) | ((w >> 29) & 3), 21);
            let page = (((offset + pc * 4) as i64) & !4095) + 4096 * delta;
            pages.insert(rd, page);
        } else if op_c0 == 0x3DC0_0000 || (w & 0xFF00_0000) == 0x9C00_0000 {
            let pos = if (w >> 24) == 0x3D {
                let base_p = *pages
                    .get(&rn)
                    .ok_or_else(|| "undefined page reg".to_string())?;
                base_p + 16 * (((w >> 10) & 4095) as i64)
            } else {
                (offset as i64) + 4 * ((pc as i64) + sign_ext_bits((w >> 5) & 524287, 19))
            };
            if pos < 0 {
                return Err("literal bounds".into());
            }
            let p = pos as usize;
            if constants.len() != 1
                || p < constants[0].lo
                || p + 16 > constants[0].hi
                || !p.is_multiple_of(16)
            {
                return Err("literal bounds".into());
            }
            if (8..16).contains(&rd) {
                return Err("saved vector".into());
            }
            reads.insert(p);
            let b = image
                .get(p..p + 16)
                .ok_or_else(|| "literal bounds".to_string())?;
            let lo = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
            let hi = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
            q.insert(rd, (bv(lo, 64), bv(hi, 64)));
        } else if op_e0fc == 0x4EE0_8400 {
            // ADD.2D
            if (8..16).contains(&rd) {
                return Err("saved vector".into());
            }
            let (a0, a1) = q
                .get(&rn)
                .cloned()
                .ok_or_else(|| "undefined vec rn".to_string())?;
            let (b0, b1) = q
                .get(&rm)
                .cloned()
                .ok_or_else(|| "undefined vec rm".to_string())?;
            let s0 = bind(crate::json::s2("bvadd", &a0, &b0), "(_ BitVec 64)");
            let s1 = bind(crate::json::s2("bvadd", &a1, &b1), "(_ BitVec 64)");
            q.insert(rd, (s0, s1));
        } else if op_e0fc == 0x8B00_0000 {
            if rd != 0 && !(2..=17).contains(&rd) {
                return Err("invalid scalar write".into());
            }
            let a = x
                .get(&rn)
                .cloned()
                .ok_or_else(|| "undefined add rn".to_string())?;
            let b = x
                .get(&rm)
                .cloned()
                .ok_or_else(|| "undefined add rm".to_string())?;
            pages.remove(&rd);
            x.insert(rd, bind(crate::json::s2("bvadd", &a, &b), "(_ BitVec 64)"));
        } else if op_c0 == 0xAD00_0000 {
            // STP Qt1, Qt2, [Xn, #imm]
            let slot = 2 * sign_ext_bits((w >> 15) & 127, 7);
            let rt2 = (w >> 10) & 31;
            let (a0, a1) = q
                .get(&rd)
                .cloned()
                .ok_or_else(|| "undefined stp q1".to_string())?;
            let (b0, b1) = q
                .get(&rt2)
                .cloned()
                .ok_or_else(|| "undefined stp q2".to_string())?;
            let vals = [a0, a1, b0, b1];
            if rn != 1 || slot < 0 || (slot as usize) + vals.len() > law.ms.len() {
                return Err("output bounds".into());
            }
            for (k, v) in vals.into_iter().enumerate() {
                let dst = (slot as usize) + k;
                if stores.contains_key(&dst) {
                    return Err("duplicate store".into());
                }
                stores.insert(dst, v);
            }
        } else if op_c0 == 0xF900_0000 {
            // STR Xt, [Xn, #imm]
            let slot = ((w >> 10) & 4095) as usize;
            if rn != 1 || slot >= law.ms.len() {
                return Err("output bounds".into());
            }
            if stores.contains_key(&slot) {
                return Err("duplicate store".into());
            }
            let v = x
                .get(&rd)
                .cloned()
                .ok_or_else(|| "undefined str reg".to_string())?;
            stores.insert(slot, v);
        } else {
            return Err(format!("unsupported schedule word {w:08x}"));
        }
        todo.push((pc + 1, x, q, pages, f, stores, g));
    }

    if visited.len() != words.len() || exits.is_empty() {
        return Err("missing schedule code".into());
    }

    let mut goals: Vec<(String, String, String)> = Vec::new();
    let all_g = format!(
        "(or {})",
        exits
            .iter()
            .map(|(g, _, _)| g.as_str())
            .collect::<Vec<_>>()
            .join(" ")
    );
    goals.push(("all exits".into(), "true".into(), all_g));

    for (g, ret, writes) in &exits {
        goals.push((
            "success".into(),
            g.clone(),
            format!("(= {ret} (ite {ok_expr} {} {}))", bv(1, 64), bv(0, 64)),
        ));
        goals.push((
            "atomic reject".into(),
            g.clone(),
            if writes.is_empty() {
                neg(&ok_expr)
            } else {
                ok_expr.clone()
            },
        ));
        if !writes.is_empty() {
            if writes.len() != law.ms.len() {
                return Err("incomplete schedule".into());
            }
            for (i, &ms) in law.ms.iter().enumerate() {
                let d_us = (ms as u64) * 1000;
                goals.push((
                    "deadline".into(),
                    g.clone(),
                    format!(
                        "(= {} (bvadd {} (_ bv{d_us} 65)))",
                        extend(&writes[&i], 1, true),
                        extend("at", 1, true)
                    ),
                ));
                let prev = if i > 0 {
                    writes[&(i - 1)].as_str()
                } else {
                    "at"
                };
                goals.push((
                    "order".into(),
                    g.clone(),
                    format!("(bvsgt {} {prev})", writes[&i]),
                ));
            }
        }
    }

    let mut q_str = String::from("(set-logic QF_BV)\n(set-option :timeout 10000)\n(get-info :version)\n(declare-const at (_ BitVec 64))\n");
    for d in &defs {
        q_str.push_str(d);
        q_str.push('\n');
    }
    for (_, g, goal) in &goals {
        q_str.push_str(&format!(
            "(push)\n(assert (and {g} (not {goal})))\n(check-sat)\n(pop)\n"
        ));
    }
    let lines = run_z3(&q_str)?;
    let ver = parse_z3_info_version(
        lines
            .first()
            .ok_or_else(|| "missing z3 version".to_string())?,
    );
    let answers = &lines[1..];
    if answers.len() != goals.len() {
        return Err("incomplete schedule solver response".into());
    }
    for ((label, g, goal), ans) in goals.iter().zip(answers.iter()) {
        match ans.trim() {
            "unsat" => {}
            "sat" => {
                // Fetch concrete counterexample for `at`
                let mut wq = String::from("(set-logic QF_BV)\n(declare-const at (_ BitVec 64))\n");
                for d in &defs {
                    wq.push_str(d);
                    wq.push('\n');
                }
                wq.push_str(&format!(
                    "(assert (and {g} (not {goal})))\n(check-sat)\n(get-value (at))\n"
                ));
                let wout = run_z3(&wq).unwrap_or_default().join(" ");
                return Ok((
                    Some(format!("{label}: {wout}")),
                    exits.len(),
                    reads.into_iter().collect(),
                    ver,
                ));
            }
            other => return Err(format!("inconclusive schedule proof ({label}): {other}")),
        }
    }
    Ok((None, exits.len(), reads.into_iter().collect(), ver))
}

pub fn verify(spec_path: &Path, trace_path: &Path, binary_path: &Path) -> Result<Json, String> {
    let raw_spec =
        fs::read(spec_path).map_err(|e| format!("cannot read {}: {e}", spec_path.display()))?;
    let source =
        std::str::from_utf8(&raw_spec).map_err(|_| "invalid UTF-8 in law file".to_string())?;
    let law = ScheduleContract::parse(source)?;

    let raw_trace = fs::read(trace_path)
        .map_err(|e| format!("cannot read trace {}: {e}", trace_path.display()))?;
    let trace_str =
        std::str::from_utf8(&raw_trace).map_err(|_| "invalid UTF-8 in trace".to_string())?;
    let trace_doc = json::parse_strict(trace_str)?;
    let rows = law.replay(&trace_doc)?;

    let image = fs::read(binary_path)
        .map_err(|e| format!("cannot read binary {}: {e}", binary_path.display()))?;
    let (off, body, constants) = extract_function(&image, &law.machine, true, 256)?;
    let words = instructions(&body)?;
    let (err, count, reads, solver_ver) = prove_schedule(&law, &words, off, &image, &constants)?;
    if let Some(e) = err {
        return Err(format!("schedule discrepancy {e}"));
    }

    let branch_idx = words
        .iter()
        .position(|w| (w & 0xFF00_0010) == 0x5400_0000)
        .ok_or_else(|| "schedule controls".to_string())?;
    let write_idx = words
        .iter()
        .position(|w| matches!(w & 0xFFC0_0000, 0xAD00_0000 | 0xF900_0000))
        .ok_or_else(|| "schedule controls".to_string())?;

    let mut bad_b = words.clone();
    bad_b[branch_idx] ^= 1;
    let (cex, _, _, _) = prove_schedule(&law, &bad_b, off, &image, &constants)?;
    let cex_str = cex.ok_or_else(|| "wrong condition accepted".to_string())?;

    let mut bad_w = words.clone();
    bad_w[write_idx] ^= 1 << 5;
    let mem_reason = match prove_schedule(&law, &bad_w, off, &image, &constants) {
        Err(e) if e == "output bounds" => e,
        Err(e) => return Err(format!("unexpected write failure: {e}")),
        Ok(_) => return Err("wrong destination accepted".into()),
    };

    let exe_bytes = std::env::current_exe()
        .and_then(fs::read)
        .unwrap_or_default();
    let exe_hash = sha256_hex(&exe_bytes);

    let mut mut_obj = BTreeMap::new();
    mut_obj.insert(
        "after".into(),
        Json::Str(format!("{:08x}", bad_b[branch_idx])),
    );
    mut_obj.insert(
        "before".into(),
        Json::Str(format!("{:08x}", words[branch_idx])),
    );
    mut_obj.insert("counterexample".into(), Json::Str(cex_str));
    mut_obj.insert("offset".into(), Json::Num((4 * branch_idx) as f64));

    let mut mem_obj = BTreeMap::new();
    mem_obj.insert(
        "after".into(),
        Json::Str(format!("{:08x}", bad_w[write_idx])),
    );
    mem_obj.insert(
        "before".into(),
        Json::Str(format!("{:08x}", words[write_idx])),
    );
    mem_obj.insert("offset".into(), Json::Num((4 * write_idx) as f64));
    mem_obj.insert("reason".into(), Json::Str(mem_reason));

    let mut m = BTreeMap::new();
    m.insert("abi".into(), Json::Str("schedule".into()));
    m.insert("checker".into(), Json::Str(exe_hash.clone()));
    m.insert("code".into(), Json::Str(sha256_hex(&body)));
    m.insert(
        "delays".into(),
        Json::Arr(law.ms.iter().map(|&x| Json::Int(x as i128)).collect()),
    );
    m.insert("grid_checker".into(), Json::Str(exe_hash.clone()));
    m.insert("image".into(), Json::Str(sha256_hex(&image)));
    m.insert("instructions".into(), Json::Num(words.len() as f64));
    m.insert(
        "literals".into(),
        Json::Arr(reads.into_iter().map(|r| Json::Int(r as i128)).collect()),
    );
    m.insert("memory_control".into(), Json::Obj(mem_obj));
    m.insert("mutation".into(), Json::Obj(mut_obj));
    m.insert("offset".into(), Json::Num(off as f64));
    m.insert(
        "padding".into(),
        Json::Num((body.len() - 4 * words.len()) as f64),
    );
    m.insert("paths".into(), Json::Num(count as f64));
    m.insert("paths_checker".into(), Json::Str(exe_hash.clone()));
    m.insert("symbol".into(), Json::Str(law.machine));
    m.insert("target".into(), Json::Str("arm64-macos".into()));
    m.insert("write_bytes".into(), Json::Num((law.ms.len() * 8) as f64));

    let obligations = vec![
        Json::Str(format!("prove {}", law.check)),
        Json::Str(format!("reject {}", law.check)),
        Json::Str("cover boundaries".into()),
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

    #[test]
    fn proves_five_point_simd_schedule_fixture() {
        let spec = r#"law Test
machine arm64-macos time_grid
abi schedule i64
input at: i64
output deadlines: ms = 1 10 50 250 1800000
check times = exact_or_unchanged
reject times: instruction and bounds
cover boundaries"#;
        let words: Vec<u32> = [
            0x929a3fe8, 0xf2b296c8, 0xf2efffe8, 0xeb08001f, 0x540001e2, 0x4e080c00, 0x90000008,
            0x3dc00101, 0x4ee18401, 0x90000008, 0x3dc00502, 0x4ee28402, 0x529a4008, 0x72ad6928,
            0x8b080008, 0xad000821, 0xf9001028, 0x52800020, 0xd65f03c0, 0xd2800000, 0xd65f03c0,
        ]
        .to_vec();
        let mut image = Vec::new();
        for v in [1000i64, 10000, 50000, 250000] {
            image.extend_from_slice(&v.to_le_bytes());
        }
        let c = ScheduleContract::parse(spec).unwrap();
        let (err, paths, _, _) = prove_schedule(
            &c,
            &words,
            0,
            &image,
            &[ConstRange {
                lo: 0,
                hi: 32,
                vm: 0,
            }],
        )
        .unwrap();
        assert!(err.is_none(), "{err:?}");
        assert_eq!(paths, 2);
        // Flipping branch condition must produce a counterexample
        let mut bad = words.clone();
        bad[4] ^= 1;
        let (cex, _, _, _) = prove_schedule(
            &c,
            &bad,
            0,
            &image,
            &[ConstRange {
                lo: 0,
                hi: 32,
                vm: 0,
            }],
        )
        .unwrap();
        assert!(cex.is_some());
        // Redirecting STP base register must fail output bounds
        let mut bad_w = words.clone();
        bad_w[15] ^= 1 << 5;
        assert_eq!(
            prove_schedule(
                &c,
                &bad_w,
                0,
                &image,
                &[ConstRange {
                    lo: 0,
                    hi: 32,
                    vm: 0
                }]
            )
            .unwrap_err(),
            "output bounds"
        );
    }
}
