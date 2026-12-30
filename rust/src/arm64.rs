//! Native Rust translation validation for Apple Silicon Mach-O arm64 leaf functions.
//! Reads linked Mach-O bytes directly. Zero execution, callbacks, or disassembly scraping.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;

use crate::contract::run_z3;
use crate::json::Json;
use crate::sha256::sha256_hex;
use crate::v1::{BinOp, LawV1, V1Expr, V1Type};

pub const RET: u32 = 0xD65F_03C0;

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy)]
pub struct ConstRange {
    pub lo: usize,
    pub hi: usize,
    pub vm: u64,
}

fn read_u32(img: &[u8], off: usize) -> Result<u32, String> {
    let b = img
        .get(off..off + 4)
        .ok_or_else(|| "truncated Mach-O".to_string())?;
    Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

fn read_u64(img: &[u8], off: usize) -> Result<u64, String> {
    let b = img
        .get(off..off + 8)
        .ok_or_else(|| "truncated Mach-O".to_string())?;
    Ok(u64::from_le_bytes([
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
    ]))
}

fn read_u16(img: &[u8], off: usize) -> Result<u16, String> {
    let b = img
        .get(off..off + 2)
        .ok_or_else(|| "truncated Mach-O".to_string())?;
    Ok(u16::from_le_bytes([b[0], b[1]]))
}

fn read_bytes16(img: &[u8], off: usize) -> Result<&[u8], String> {
    img.get(off..off + 16)
        .ok_or_else(|| "truncated Mach-O".to_string())
}

fn trim_nul(b: &[u8]) -> &[u8] {
    let end = b.iter().position(|&c| c == 0).unwrap_or(b.len());
    &b[..end]
}

/// Extract linked arm64 function bytes from an Apple Silicon Mach-O executable
/// (`mach_header_64`, `LC_SEGMENT_64`, `LC_SYMTAB`, `LC_FUNCTION_STARTS`, `LC_BUILD_VERSION`).
pub fn extract_function(
    image: &[u8],
    symbol: &str,
    collect_constants: bool,
    max_size: usize,
) -> Result<(usize, Vec<u8>, Vec<ConstRange>), String> {
    extract_function_opts(image, symbol, collect_constants, max_size, false, None)
}

/// Extract linked arm64 function bytes with optional private-symbol (`local`)
/// and explicit file-offset (`at`) disambiguation for interior region proofs.
pub fn extract_function_opts(
    image: &[u8],
    symbol: &str,
    collect_constants: bool,
    max_size: usize,
    local: bool,
    at: Option<usize>,
) -> Result<(usize, Vec<u8>, Vec<ConstRange>), String> {
    let magic = read_u32(image, 0)?;
    let cpu = read_u32(image, 4)?;
    let sub = read_u32(image, 8)?;
    let kind = read_u32(image, 12)?;
    let ncmds = read_u32(image, 16)? as usize;
    let size = read_u32(image, 20)? as usize;
    if (magic, cpu, sub, kind) != (0xFEED_FACF, 0x0100_000C, 0, 2) {
        return Err("need thin arm64 macOS executable".into());
    }
    let mut pos = 32usize;
    if pos + size > image.len() || ncmds > 4096 {
        return Err("invalid load commands".into());
    }

    let mut section = 0u32;
    let mut text: Option<(u32, u64, u64, u64)> = None;
    let mut symbols: Option<(usize, usize, usize, usize)> = None;
    let mut starts: Option<(usize, usize)> = None;
    let mut platform: Option<u32> = None;
    let mut constants: Vec<ConstRange> = Vec::new();

    for _ in 0..ncmds {
        let cmd = read_u32(image, pos)?;
        let n = read_u32(image, pos + 4)? as usize;
        if n < 8 || !n.is_multiple_of(8) || pos + n > 32 + size {
            return Err("invalid load command".into());
        }
        if cmd == 0x32 {
            if n < 24 || platform.is_some() {
                return Err("invalid build platform".into());
            }
            platform = Some(read_u32(image, pos + 8)?);
        }
        if cmd == 0x19 {
            let name = read_bytes16(image, pos + 8)?;
            let vm = read_u64(image, pos + 24)?;
            let span = read_u64(image, pos + 32)?;
            let off = read_u64(image, pos + 40)?;
            let count = read_u64(image, pos + 48)?;
            let prot = read_u32(image, pos + 60)?;
            let nsects = read_u32(image, pos + 64)? as usize;
            if n != 72 + 80 * nsects {
                return Err("bad segment".into());
            }
            for j in 0..nsects {
                section += 1;
                let sp = pos + 72 + j * 80;
                let sect = read_bytes16(image, sp)?;
                let seg = read_bytes16(image, sp + 16)?;
                let addr = read_u64(image, sp + 32)?;
                let length = read_u64(image, sp + 40)?;
                let fileoff = read_u32(image, sp + 48)? as u64;
                let relocs = read_u32(image, sp + 60)?;
                let flags = read_u32(image, sp + 64)?;

                if collect_constants && trim_nul(sect) == b"__const" && trim_nul(seg) == b"__TEXT" {
                    let max_bound = (image.len() as u64).min(count).min(span);
                    if seg != name
                        || prot != 5
                        || off != 0
                        || relocs != 0
                        || (flags & 255) != 0
                        || vm % 4096 != 0
                        || addr.checked_sub(vm) != Some(fileoff)
                        || fileoff < (32 + size) as u64
                        || fileoff.saturating_add(length) > max_bound
                    {
                        return Err("invalid constant mapping".into());
                    }
                    constants.push(ConstRange {
                        lo: fileoff as usize,
                        hi: (fileoff + length) as usize,
                        vm,
                    });
                }

                if trim_nul(sect) == b"__text" && trim_nul(seg) == b"__TEXT" {
                    let max_bound = (image.len() as u64).min(count).min(span);
                    if text.is_some()
                        || seg != name
                        || prot != 5
                        || off != 0
                        || relocs != 0
                        || (flags & 0x8000_0000) == 0
                    {
                        return Err("invalid executable section".into());
                    }
                    if addr.checked_sub(vm) != Some(fileoff)
                        || fileoff < (32 + size) as u64
                        || fileoff.saturating_add(length) > max_bound
                    {
                        return Err("invalid text mapping".into());
                    }
                    text = Some((section, vm, addr, length));
                }
            }
        }
        if cmd == 2 {
            if n != 24 || symbols.is_some() {
                return Err("invalid symbol table".into());
            }
            symbols = Some((
                read_u32(image, pos + 8)? as usize,
                read_u32(image, pos + 12)? as usize,
                read_u32(image, pos + 16)? as usize,
                read_u32(image, pos + 20)? as usize,
            ));
        }
        if cmd == 0x26 {
            if n != 16 || starts.is_some() {
                return Err("invalid function starts".into());
            }
            starts = Some((
                read_u32(image, pos + 8)? as usize,
                read_u32(image, pos + 12)? as usize,
            ));
        }
        pos += n;
    }

    let (text_sect, vm, addr, length) =
        text.ok_or_else(|| "missing macOS link metadata".to_string())?;
    let (sym_off, sym_count, str_off, str_len) =
        symbols.ok_or_else(|| "missing macOS link metadata".to_string())?;
    let (starts_off, starts_len) =
        starts.ok_or_else(|| "missing macOS link metadata".to_string())?;
    if pos != 32 + size || platform != Some(1) {
        return Err("missing macOS link metadata".into());
    }
    if sym_off + 16 * sym_count > image.len() || str_off + str_len > image.len() {
        return Err("truncated symbols".into());
    }

    let mut label = Vec::with_capacity(symbol.len() + 2);
    label.push(b'_');
    label.extend_from_slice(symbol.as_bytes());
    label.push(0);

    let mut found = Vec::new();
    for idx in 0..sym_count {
        let base = sym_off + 16 * idx;
        let ix = read_u32(image, base)? as usize;
        let ty = *image
            .get(base + 4)
            .ok_or_else(|| "truncated Mach-O".to_string())?;
        let sect = *image
            .get(base + 5)
            .ok_or_else(|| "truncated Mach-O".to_string())? as u32;
        let _desc = read_u16(image, base + 6)?;
        let value = read_u64(image, base + 8)?;
        if ix + label.len() <= str_len
            && image.get(str_off + ix..str_off + ix + label.len()) == Some(label.as_slice())
        {
            if let Some(expected_at) = at {
                if value != vm.wrapping_add(expected_at as u64) {
                    continue;
                }
            }
            if local {
                if !matches!(ty, 0x0E | 0x1E) || sect != text_sect {
                    return Err("symbol must be private text".into());
                }
            } else if ty != 0x0F || sect != text_sect {
                return Err("symbol must be external text".into());
            }
            found.push(value);
        }
    }
    if found.len() != 1 {
        return Err(format!("missing or ambiguous symbol {symbol}"));
    }
    let start = found[0];

    let mut p = starts_off;
    let end = starts_off + starts_len;
    if end > image.len() {
        return Err("truncated function starts".into());
    }
    let mut cursor = vm;
    while p < end {
        let mut delta = 0u64;
        let mut shift = 0u32;
        loop {
            if p >= end || shift >= 64 {
                return Err("malformed ULEB128".into());
            }
            let byte = image[p];
            p += 1;
            delta |= ((byte & 127) as u64) << shift;
            if byte < 128 {
                break;
            }
            shift += 7;
        }
        if delta == 0 {
            break;
        }
        if cursor == start {
            if start < addr
                || start + delta > addr + length
                || start % 4 != 0
                || !delta.is_multiple_of(4)
                || (delta as usize) > max_size
            {
                return Err("invalid function extent".into());
            }
            if !constants.is_empty() && (constants.len() != 1 || constants[0].vm != vm) {
                return Err("ambiguous constant segment".into());
            }
            let off = (start - vm) as usize;
            let body = image[off..off + delta as usize].to_vec();
            return Ok((off, body, constants));
        }
        cursor = cursor.wrapping_add(delta);
    }
    Err("unconfirmed function boundaries".into())
}

pub fn instructions(body: &[u8]) -> Result<Vec<u32>, String> {
    if !body.len().is_multiple_of(4) {
        return Err("misaligned instruction buffer".into());
    }
    let mut words: Vec<u32> = body
        .as_chunks::<4>()
        .0
        .iter()
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    while words.last() == Some(&0) {
        words.pop();
    }
    if words.is_empty() {
        return Err("empty instruction range".into());
    }
    Ok(words)
}

pub fn bv(v: u64, width: usize) -> String {
    if width == 64 {
        format!("(_ bv{v} 64)")
    } else if width < 64 {
        let mask = (1u64 << width) - 1;
        format!("(_ bv{} {width})", v & mask)
    } else {
        format!("(_ bv{v} {width})")
    }
}

fn bv_signed(v: i128, width: usize) -> String {
    if v >= 0 {
        format!("(_ bv{} {width})", v as u128)
    } else {
        // Two's complement via bvneg of positive magnitude in bitvector width
        format!("(bvneg (_ bv{} {width}))", v.unsigned_abs())
    }
}

pub fn extract(x: &str, hi: usize, lo: usize) -> String {
    format!("((_ extract {hi} {lo}) {x})")
}

pub fn extend(v: &str, amount: usize, signed: bool) -> String {
    let kind = if signed { "sign" } else { "zero" };
    format!("((_ {kind}_extend {amount}) {v})")
}

pub fn neg(x: &str) -> String {
    crate::json::s1("not", x)
}

pub fn choose(test: &str, a: &str, b: &str) -> String {
    crate::json::s3("ite", test, a, b)
}

type Flags = (String, String, String, String);

fn calc_flags(a: &str, b: &str, sub: bool) -> (String, Flags) {
    let op = if sub { "bvsub" } else { "bvadd" };
    let value = format!("({op} {a} {b})");
    let n = format!("(bvslt {value} {})", bv(0, 64));
    let z = format!("(= {value} {})", bv(0, 64));
    let c = if sub {
        crate::json::s2("bvuge", a, b)
    } else {
        crate::json::s2("bvult", &value, a)
    };
    let wide = format!("({op} {} {})", extend(a, 1, true), extend(b, 1, true));
    let v = format!("(distinct {wide} {})", extend(&value, 1, true));
    (value, (n, z, c, v))
}

pub fn condition(cc: u32, flags: Option<&Flags>) -> Result<String, String> {
    let Some((n, z, c, v)) = flags else {
        return Err("unsupported condition or undefined flags".into());
    };
    if cc >= 14 {
        return Err("unsupported condition or undefined flags".into());
    }
    let ge = crate::json::s2("=", n, v);
    let base = match cc / 2 {
        0 => z.clone(),
        1 => c.clone(),
        2 => n.clone(),
        3 => v.clone(),
        4 => format!("(and {c} {})", neg(z)),
        5 => ge,
        6 => format!("(and {ge} {})", neg(z)),
        _ => unreachable!(),
    };
    Ok(if (cc & 1) != 0 { neg(&base) } else { base })
}

type TranslatedInt = (Vec<String>, Vec<(String, String)>);

pub fn translate_int(words: &[u32], inputs: &[String]) -> Result<TranslatedInt, String> {
    let mut init_regs: crate::json::Regs<String> = crate::json::Regs::new();
    for (i, inp) in inputs.iter().enumerate() {
        init_regs.insert(i as u32, inp.clone());
    }
    let mut stack: Vec<(usize, crate::json::Regs<String>, Option<Flags>, String)> =
        vec![(0, init_regs, None, "true".into())];
    let mut returns: Vec<(String, String)> = Vec::new();
    let mut visited: BTreeSet<usize> = BTreeSet::new();
    let mut definitions: Vec<String> = Vec::new();

    let mut bind = |value: String, typ: &str| -> String {
        let key = format!("t{}", definitions.len());
        definitions.push(format!("(define-fun {key} () {typ} {value})"));
        key
    };

    while let Some((pc, mut regs, mut flags, mut path)) = stack.pop() {
        if stack.len() + returns.len() >= 64 || pc >= words.len() {
            return Err("path limit or fallthrough".into());
        }
        visited.insert(pc);
        let ins = words[pc];
        let rd = ins & 31;
        let rn = (ins >> 5) & 31;
        let rm = (ins >> 16) & 31;

        let read = |r: u32, regs: &crate::json::Regs<String>| -> Result<String, String> {
            if r == 31 {
                return Ok(bv(0, 64));
            }
            regs.get(&r)
                .cloned()
                .ok_or_else(|| "read outside defined argument/scratch registers".to_string())
        };

        if ins == RET {
            returns.push((path, read(0, &regs)?));
            continue;
        }

        if (ins & 0x7E00_0000) == 0x3600_0000 {
            // TBZ / TBNZ
            let bit = (((ins >> 31) << 5) | ((ins >> 19) & 31)) as usize;
            let test = format!(
                "(= {} {})",
                extract(&read(rd, &regs)?, bit, bit),
                bv(((ins >> 24) & 1) as u64, 1)
            );
            let offset = ((ins >> 5) & 0x3FFF) as usize;
            if offset == 0 || offset >= (1 << 13) || pc + offset >= words.len() {
                return Err("branch outside forward leaf".into());
            }
            let taken = bind(crate::json::s2("and", &path, &test), "Bool");
            stack.push((pc + offset, regs.clone(), flags.clone(), taken));
            path = bind(format!("(and {path} {})", neg(&test)), "Bool");
        } else if (ins & 0xFF00_0010) == 0x5400_0000 {
            // B.cond
            let test = condition(rd & 15, flags.as_ref())?;
            let offset = ((ins >> 5) & 0x7FFFF) as usize;
            if offset == 0 || offset >= (1 << 18) || pc + offset >= words.len() {
                return Err("branch outside forward leaf".into());
            }
            let taken = bind(crate::json::s2("and", &path, &test), "Bool");
            stack.push((pc + offset, regs.clone(), flags.clone(), taken));
            path = bind(format!("(and {path} {})", neg(&test)), "Bool");
        } else if matches!(
            ins & 0xFFE0_FC00,
            0xEB00_0000 | 0xAB00_0000 | 0xCB00_0000 | 0x8B00_0000
        ) {
            let (value, new_f) = calc_flags(
                &read(rn, &regs)?,
                &read(rm, &regs)?,
                (ins & 0x4000_0000) != 0,
            );
            if (ins & 0x2000_0000) != 0 {
                flags = Some((
                    bind(new_f.0, "Bool"),
                    bind(new_f.1, "Bool"),
                    bind(new_f.2, "Bool"),
                    bind(new_f.3, "Bool"),
                ));
            }
            if rd != 31 {
                if rd > 17 {
                    return Err("write to reserved or callee-saved register".into());
                }
                regs.insert(rd, bind(value, "(_ BitVec 64)"));
            }
        } else if matches!(
            ins & 0xFFC0_0000,
            0xF100_0000 | 0xB100_0000 | 0xD100_0000 | 0x9100_0000
        ) {
            if rn == 31 || (rd == 31 && (ins & 0x2000_0000) == 0) {
                return Err("stack pointer operand".into());
            }
            let imm = ((ins >> 10) & 4095) as u64;
            let (value, new_f) =
                calc_flags(&read(rn, &regs)?, &bv(imm, 64), (ins & 0x4000_0000) != 0);
            if (ins & 0x2000_0000) != 0 {
                flags = Some((
                    bind(new_f.0, "Bool"),
                    bind(new_f.1, "Bool"),
                    bind(new_f.2, "Bool"),
                    bind(new_f.3, "Bool"),
                ));
            }
            if rd != 31 {
                if rd > 17 {
                    return Err("write to reserved or callee-saved register".into());
                }
                regs.insert(rd, bind(value, "(_ BitVec 64)"));
            }
        } else if (ins & 0xFFE0_0C10) == 0xFA40_0000 {
            // CCMP (register)
            let test = condition((ins >> 12) & 15, flags.as_ref())?;
            let (_, new_f) = calc_flags(&read(rn, &regs)?, &read(rm, &regs)?, true);
            flags = Some((
                bind(
                    choose(
                        &test,
                        &new_f.0,
                        if (rd & 8) != 0 { "true" } else { "false" },
                    ),
                    "Bool",
                ),
                bind(
                    choose(
                        &test,
                        &new_f.1,
                        if (rd & 4) != 0 { "true" } else { "false" },
                    ),
                    "Bool",
                ),
                bind(
                    choose(
                        &test,
                        &new_f.2,
                        if (rd & 2) != 0 { "true" } else { "false" },
                    ),
                    "Bool",
                ),
                bind(
                    choose(
                        &test,
                        &new_f.3,
                        if (rd & 1) != 0 { "true" } else { "false" },
                    ),
                    "Bool",
                ),
            ));
        } else if (ins & 0x7FE0_0800) == 0x1A80_0000 {
            // CSEL / CSINC
            let test = condition((ins >> 12) & 15, flags.as_ref())?;
            let mut alt = read(rm, &regs)?;
            if (ins & 1024) != 0 {
                alt = format!("(bvadd {alt} {})", bv(1, 64));
            }
            let val = choose(&test, &read(rn, &regs)?, &alt);
            let width = if (ins >> 31) != 0 { 64 } else { 32 };
            if rd != 31 {
                if rd > 17 {
                    return Err("write to reserved or callee-saved register".into());
                }
                let final_v = if width == 64 {
                    val
                } else {
                    extend(&extract(&val, 31, 0), 32, false)
                };
                regs.insert(rd, bind(final_v, "(_ BitVec 64)"));
            }
        } else if matches!(ins & 0x7F80_0000, 0x1280_0000 | 0x5280_0000 | 0x7280_0000) {
            let width = if (ins >> 31) != 0 { 64 } else { 32 };
            let shift = ((ins >> 21) & 3) * 16;
            if shift >= width {
                return Err("reserved wide move".into());
            }
            let imm = (((ins >> 5) & 65535) as u64) << shift;
            let op = (ins >> 29) & 3;
            let mut value = bv(if op == 0 { !imm } else { imm }, 64);
            if op == 3 {
                let mask = !(65535u64 << shift);
                value = format!(
                    "(bvor (bvand {} {}) {value})",
                    read(rd, &regs)?,
                    bv(mask, 64)
                );
            }
            if rd != 31 {
                if rd > 17 {
                    return Err("write to reserved or callee-saved register".into());
                }
                let final_v = if width == 64 {
                    value
                } else {
                    extend(&extract(&value, 31, 0), 32, false)
                };
                regs.insert(rd, bind(final_v, "(_ BitVec 64)"));
            }
        } else if (ins & 0xFFE0_FC00) == 0xAA00_0000 {
            // ORR Xd, Xn, Xm (no shift)
            let v = format!("(bvor {} {})", read(rn, &regs)?, read(rm, &regs)?);
            if rd != 31 {
                if rd > 17 {
                    return Err("write to reserved or callee-saved register".into());
                }
                regs.insert(rd, bind(v, "(_ BitVec 64)"));
            }
        } else if (ins & 0xFFE0_8000) == 0x9B00_0000 {
            // MADD
            let ra = (ins >> 10) & 31;
            let v = format!(
                "(bvadd {} (bvmul {} {}))",
                read(ra, &regs)?,
                read(rn, &regs)?,
                read(rm, &regs)?
            );
            if rd != 31 {
                if rd > 17 {
                    return Err("write to reserved or callee-saved register".into());
                }
                regs.insert(rd, bind(v, "(_ BitVec 64)"));
            }
        } else {
            return Err(format!("unsupported arm64 word {ins:08x} at +{}", 4 * pc));
        }
        stack.push((pc + 1, regs, flags, path));
    }

    if visited.len() != words.len() || returns.is_empty() {
        return Err("unaccounted code or missing return".into());
    }
    Ok((definitions, returns))
}

fn expr_bits(e: &V1Expr) -> Result<usize, String> {
    match e {
        V1Expr::Var(_) => Ok(64),
        V1Expr::Int(n) => {
            let mag = n.unsigned_abs();
            let bl = (128 - mag.leading_zeros()) as usize;
            Ok(bl + 1)
        }
        V1Expr::Bool(_) => Ok(1),
        V1Expr::Not(x) => expr_bits(x),
        V1Expr::Neg(x) => Ok(expr_bits(x)? + 1),
        V1Expr::And(xs) | V1Expr::Or(xs) => {
            let mut m = 1;
            for x in xs {
                m = m.max(expr_bits(x)?);
            }
            Ok(m)
        }
        V1Expr::If(c, t, f) => Ok(expr_bits(c)?.max(expr_bits(t)?).max(expr_bits(f)?)),
        V1Expr::Bin(op, l, r) => {
            let lb = expr_bits(l)?;
            let rb = expr_bits(r)?;
            match op {
                BinOp::Mul => Ok(lb + rb),
                BinOp::Add | BinOp::Sub => Ok(lb.max(rb) + 1),
                BinOp::FloorDiv | BinOp::Mod => Err("unsupported machine arithmetic".into()),
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    Ok(lb.max(rb))
                }
            }
        }
    }
}

fn model_bv(e: &V1Expr, env: &BTreeMap<String, String>, width: usize) -> Result<String, String> {
    match e {
        V1Expr::Var(k) => Ok(env[k].clone()),
        V1Expr::Int(n) => Ok(bv_signed(*n, width)),
        V1Expr::Bool(b) => Ok(if *b { "true" } else { "false" }.into()),
        V1Expr::Not(x) => Ok(format!("(not {})", model_bv(x, env, width)?)),
        V1Expr::Neg(x) => Ok(format!("(bvneg {})", model_bv(x, env, width)?)),
        V1Expr::And(xs) => {
            let parts: Result<Vec<_>, _> = xs.iter().map(|x| model_bv(x, env, width)).collect();
            Ok(format!("(and {})", parts?.join(" ")))
        }
        V1Expr::Or(xs) => {
            let parts: Result<Vec<_>, _> = xs.iter().map(|x| model_bv(x, env, width)).collect();
            Ok(format!("(or {})", parts?.join(" ")))
        }
        V1Expr::If(c, t, f) => Ok(format!(
            "(ite {} {} {})",
            model_bv(c, env, width)?,
            model_bv(t, env, width)?,
            model_bv(f, env, width)?
        )),
        V1Expr::Bin(op, l, r) => {
            let sym = match op {
                BinOp::Add => "bvadd",
                BinOp::Sub => "bvsub",
                BinOp::Mul => "bvmul",
                BinOp::Eq => "=",
                BinOp::Ne => "distinct",
                BinOp::Lt => "bvslt",
                BinOp::Le => "bvsle",
                BinOp::Gt => "bvsgt",
                BinOp::Ge => "bvsge",
                BinOp::FloorDiv | BinOp::Mod => return Err("unsupported machine arithmetic".into()),
            };
            Ok(format!(
                "({sym} {} {})",
                model_bv(l, env, width)?,
                model_bv(r, env, width)?
            ))
        }
    }
}

pub fn discrepancy(
    words: &[u32],
    spec: &LawV1,
) -> Result<(usize, Option<BTreeMap<String, i64>>), String> {
    let inputs: Vec<String> = (0..spec.input_order.len())
        .map(|i| format!("a{i}"))
        .collect();
    let (defs, returns) = translate_int(words, &inputs)?;
    let out_expr = spec
        .outputs
        .values()
        .next()
        .ok_or_else(|| "missing output".to_string())?;
    let width = expr_bits(out_expr)?.max(64);
    if width > 256 {
        return Err("machine specification width limit".into());
    }
    let mut env = BTreeMap::new();
    for (key, name) in spec.input_order.iter().zip(inputs.iter()) {
        env.insert(key.clone(), extend(name, width - 64, true));
    }
    let expected = model_bv(out_expr, &env, width)?;
    let missing = neg(&format!(
        "(or {})",
        returns
            .iter()
            .map(|(p, _)| p.as_str())
            .collect::<Vec<_>>()
            .join(" ")
    ));
    let mismatch: Vec<String> = returns
        .iter()
        .map(|(p, v)| {
            format!(
                "(and {p} (distinct {} expected))",
                extend(v, width - 64, true)
            )
        })
        .collect();

    let mut q = String::from("(set-logic QF_BV)\n");
    for x in &inputs {
        q.push_str(&format!("(declare-const {x} (_ BitVec 64))\n"));
    }
    for d in &defs {
        q.push_str(d);
        q.push('\n');
    }
    q.push_str(&format!(
        "(define-fun expected () (_ BitVec {width}) {expected})\n"
    ));
    q.push_str(&format!(
        "(assert (or {missing} {}))\n(check-sat)\n",
        mismatch.join(" ")
    ));

    let lines = run_z3(&q)?;
    let verdict = lines.first().map(|s| s.trim()).unwrap_or("");
    if verdict == "unsat" {
        return Ok((returns.len(), None));
    }
    if verdict != "sat" {
        return Err("inconclusive machine proof".into());
    }
    let mut wq = q;
    wq.push_str(&format!("(get-value ({}))\n", inputs.join(" ")));
    let wlines = run_z3(&wq)?;
    let joined = wlines.join("\n");
    let mut example = BTreeMap::new();
    for (key, name) in spec.input_order.iter().zip(inputs.iter()) {
        let needle = format!("({name} #x");
        let start = joined
            .find(&needle)
            .ok_or_else(|| "missing counterexample".to_string())?
            + needle.len();
        let hex = joined
            .get(start..start + 16)
            .ok_or_else(|| "missing counterexample".to_string())?;
        let raw = u64::from_str_radix(hex, 16).map_err(|_| "missing counterexample".to_string())?;
        example.insert(key.clone(), raw as i64);
    }
    Ok((returns.len(), Some(example)))
}

pub fn verify_int_binary(spec: &LawV1, image: &[u8]) -> Result<Json, String> {
    let symbol = spec
        .machine
        .as_deref()
        .ok_or_else(|| "missing machine symbol".to_string())?;
    if !spec.assume.is_empty()
        || !spec.initial.is_empty()
        || spec.input_order.is_empty()
        || spec.input_order.len() > 8
        || spec.outputs.len() != 1
        || spec.types.values().any(|t| *t != V1Type::Int)
    {
        return Err(
            "machine needs stateless signed i64 arguments, one i64 result and no assumptions"
                .into(),
        );
    }
    let (offset, body, _) = extract_function(image, symbol, false, 256)?;
    let words = instructions(&body)?;
    let (paths, example) = discrepancy(&words, spec)?;
    if let Some(ex) = example {
        return Err(format!("{symbol} differs from Law for {ex:?}"));
    }

    let exe_bytes = std::env::current_exe()
        .and_then(fs::read)
        .unwrap_or_default();

    // Flip a condition, constant or arithmetic operation in an in-memory copy
    for (i, &w) in words.iter().enumerate() {
        let flip = if (w & 0x7FE0_0800) == 0x1A80_0000 {
            1u32 << 12
        } else if matches!(w & 0x7F80_0000, 0x1280_0000 | 0x5280_0000 | 0x7280_0000) {
            32u32
        } else if (w & 0x3FE0_FC00) == 0x0B00_0000 || (w & 0x3FC0_0000) == 0x1100_0000 {
            1u32 << 30
        } else {
            continue;
        };
        let mut bad = words.clone();
        bad[i] ^= flip;
        if let Ok((_, Some(ex))) = discrepancy(&bad, spec) {
            let mut ex_obj = BTreeMap::new();
            for (k, v) in ex {
                ex_obj.insert(k, Json::Int(v as i128));
            }
            let mut mut_obj = BTreeMap::new();
            mut_obj.insert("after".into(), Json::Str(format!("{:08x}", bad[i])));
            mut_obj.insert("before".into(), Json::Str(format!("{w:08x}")));
            mut_obj.insert("counterexample".into(), Json::Obj(ex_obj));
            mut_obj.insert("offset".into(), Json::Num((i * 4) as f64));

            let mut out = BTreeMap::new();
            out.insert("checker".into(), Json::Str(sha256_hex(&exe_bytes)));
            out.insert("code".into(), Json::Str(sha256_hex(&body)));
            out.insert("image".into(), Json::Str(sha256_hex(image)));
            out.insert("instructions".into(), Json::Num(words.len() as f64));
            out.insert("mutation".into(), Json::Obj(mut_obj));
            out.insert("offset".into(), Json::Num(offset as f64));
            out.insert(
                "padding".into(),
                Json::Num((body.len() - 4 * words.len()) as f64),
            );
            out.insert("paths".into(), Json::Num(paths as f64));
            out.insert("symbol".into(), Json::Str(symbol.into()));
            out.insert("target".into(), Json::Str("arm64-macos".into()));
            return Ok(Json::Obj(out));
        }
    }
    Err("no demonstrably broken instruction control".into())
}
