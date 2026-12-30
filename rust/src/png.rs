//! Pure-std PNG decoder (RFC 2083 + RFC 1951 DEFLATE) and deterministic
//! pixel probes (`width`, `height`, `mean_luma`, `min_luma`, `max_luma`, `pixel_rmse`).
//! Zero external crates.

use std::fs;
use std::path::Path;

const PNG_SIG: [u8; 8] = [137, 80, 78, 71, 13, 10, 26, 10];
const MAX_IMAGE_DIM: u32 = 16_384;
const MAX_RAW_PIXELS: usize = 64 * 1024 * 1024; // 64 MP safety cap

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct RgbImage {
    pub width: u32,
    pub height: u32,
    pub rgb: Vec<u8>, // tightly packed width * height * 3 bytes (sRGB 0..255)
}

impl RgbImage {
    pub fn load_png(path: &Path) -> Result<Self, String> {
        let bytes =
            fs::read(path).map_err(|e| format!("cannot read PNG {}: {e}", path.display()))?;
        decode_png(&bytes).map_err(|e| format!("PNG {}: {e}", path.display()))
    }

    pub fn luma_stats(&self) -> (f64, f64, f64) {
        let mut sum = 0.0f64;
        let mut min_v = 1.0f64;
        let mut max_v = 0.0f64;
        let px_count = (self.width as usize) * (self.height as usize);
        for chunk in self.rgb.chunks_exact(3) {
            let r = chunk[0] as f64 / 255.0;
            let g = chunk[1] as f64 / 255.0;
            let b = chunk[2] as f64 / 255.0;
            let y = 0.2126 * r + 0.7152 * g + 0.0722 * b;
            sum += y;
            if y < min_v {
                min_v = y;
            }
            if y > max_v {
                max_v = y;
            }
        }
        let mean = if px_count > 0 {
            sum / px_count as f64
        } else {
            0.0
        };
        (mean, min_v, max_v)
    }

    pub fn pixel_rmse(&self, other: &RgbImage) -> Result<f64, String> {
        if self.width != other.width || self.height != other.height {
            return Err(format!(
                "pixel_rmse dimension mismatch: {}x{} vs {}x{}",
                self.width, self.height, other.width, other.height
            ));
        }
        let n = self.rgb.len();
        if n == 0 {
            return Ok(0.0);
        }
        let mut sum_sq = 0.0f64;
        for (&a, &b) in self.rgb.iter().zip(other.rgb.iter()) {
            let d = (a as f64 - b as f64) / 255.0;
            sum_sq += d * d;
        }
        Ok((sum_sq / n as f64).sqrt())
    }
}

pub fn decode_png(data: &[u8]) -> Result<RgbImage, String> {
    if data.len() < 8 || data[..8] != PNG_SIG {
        return Err("invalid PNG signature".into());
    }
    let mut pos = 8usize;
    let mut width = 0u32;
    let mut height = 0u32;
    let mut bit_depth = 0u8;
    let mut color_type = 0u8;
    let mut interlace = 0u8;
    let mut saw_ihdr = false;
    let mut saw_iend = false;
    let mut palette: Vec<[u8; 3]> = Vec::new();
    let mut idat = Vec::new();

    while pos + 12 <= data.len() {
        let len =
            u32::from_be_bytes([data[pos], data[pos + 1], data[pos + 2], data[pos + 3]]) as usize;
        let ctype = &data[pos + 4..pos + 8];
        pos += 8;
        if pos + len + 4 > data.len() {
            return Err("truncated PNG chunk".into());
        }
        let payload = &data[pos..pos + len];
        pos += len + 4; // skip CRC

        match ctype {
            b"IHDR" => {
                if len != 13 {
                    return Err("invalid IHDR length".into());
                }
                width = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
                height = u32::from_be_bytes([payload[4], payload[5], payload[6], payload[7]]);
                bit_depth = payload[8];
                color_type = payload[9];
                if payload[10] != 0 || payload[11] != 0 {
                    return Err("unsupported PNG compression/filter method".into());
                }
                interlace = payload[12];
                saw_ihdr = true;
            }
            b"PLTE" => {
                if len % 3 != 0 {
                    return Err("invalid PLTE chunk".into());
                }
                for c in payload.chunks_exact(3) {
                    palette.push([c[0], c[1], c[2]]);
                }
            }
            b"IDAT" => idat.extend_from_slice(payload),
            b"IEND" => {
                saw_iend = true;
                break;
            }
            _ => {}
        }
    }

    if !saw_ihdr || !saw_iend || width == 0 || height == 0 {
        return Err("missing IHDR/IEND or zero dimensions".into());
    }
    if width > MAX_IMAGE_DIM
        || height > MAX_IMAGE_DIM
        || (width as usize) * (height as usize) > MAX_RAW_PIXELS
    {
        return Err(format!("PNG dimensions exceed limit ({width}x{height})"));
    }
    if bit_depth != 8 {
        return Err(format!(
            "unsupported PNG bit depth {bit_depth} (only 8-bit supported)"
        ));
    }
    if interlace != 0 {
        return Err("interlaced Adam7 PNGs are not supported".into());
    }
    let bpp: usize = match color_type {
        0 => 1, // Grayscale
        2 => 3, // RGB
        3 => 1, // Indexed
        4 => 2, // GrayAlpha
        6 => 4, // RGBA
        other => return Err(format!("unsupported PNG color type {other}")),
    };

    let raw = inflate_zlib(&idat)?;
    let stride = (width as usize) * bpp;
    let expected = (height as usize) * (stride + 1);
    if raw.len() < expected {
        return Err(format!(
            "decompressed IDAT too short ({} < {})",
            raw.len(),
            expected
        ));
    }

    let mut prev = vec![0u8; stride];
    let mut cur = vec![0u8; stride];
    let mut rgb = Vec::with_capacity((width as usize) * (height as usize) * 3);

    for row in 0..(height as usize) {
        let row_start = row * (stride + 1);
        let filter = raw[row_start];
        let src = &raw[row_start + 1..row_start + 1 + stride];
        match filter {
            0 => cur.copy_from_slice(src),
            1 => {
                for x in 0..stride {
                    let left = if x >= bpp { cur[x - bpp] } else { 0 };
                    cur[x] = src[x].wrapping_add(left);
                }
            }
            2 => {
                for x in 0..stride {
                    cur[x] = src[x].wrapping_add(prev[x]);
                }
            }
            3 => {
                for x in 0..stride {
                    let left = if x >= bpp { cur[x - bpp] as u16 } else { 0 };
                    let up = prev[x] as u16;
                    cur[x] = src[x].wrapping_add(((left + up) >> 1) as u8);
                }
            }
            4 => {
                for x in 0..stride {
                    let a = if x >= bpp { cur[x - bpp] } else { 0 };
                    let b = prev[x];
                    let c = if x >= bpp { prev[x - bpp] } else { 0 };
                    cur[x] = src[x].wrapping_add(paeth(a, b, c));
                }
            }
            other => return Err(format!("invalid PNG scanline filter {other}")),
        }

        match color_type {
            0 => {
                for &g in &cur {
                    rgb.extend_from_slice(&[g, g, g]);
                }
            }
            2 => rgb.extend_from_slice(&cur),
            3 => {
                for &idx in &cur {
                    let c = *palette
                        .get(idx as usize)
                        .ok_or_else(|| "PNG palette index out of range".to_string())?;
                    rgb.extend_from_slice(&c);
                }
            }
            4 => {
                for px in cur.chunks_exact(2) {
                    rgb.extend_from_slice(&[px[0], px[0], px[0]]);
                }
            }
            6 => {
                for px in cur.chunks_exact(4) {
                    rgb.extend_from_slice(&[px[0], px[1], px[2]]);
                }
            }
            _ => unreachable!(),
        }
        std::mem::swap(&mut prev, &mut cur);
    }

    Ok(RgbImage { width, height, rgb })
}

fn paeth(a: u8, b: u8, c: u8) -> u8 {
    let (a, b, c) = (a as i32, b as i32, c as i32);
    let p = a + b - c;
    let pa = (p - a).abs();
    let pb = (p - b).abs();
    let pc = (p - c).abs();
    if pa <= pb && pa <= pc {
        a as u8
    } else if pb <= pc {
        b as u8
    } else {
        c as u8
    }
}

// --- RFC 1950 zlib + RFC 1951 DEFLATE inflater ---

fn inflate_zlib(z: &[u8]) -> Result<Vec<u8>, String> {
    if z.len() < 6 {
        return Err("truncated zlib stream".into());
    }
    let cmf = z[0];
    let flg = z[1];
    if (cmf & 0x0f) != 8 {
        return Err("unsupported zlib compression method".into());
    }
    if (((cmf as u16) << 8) | (flg as u16)) % 31 != 0 {
        return Err("invalid zlib header checksum".into());
    }
    if (flg & 0x20) != 0 {
        return Err("preset zlib dictionary not supported".into());
    }
    inflate_deflate(&z[2..z.len() - 4])
}

struct BitReader<'a> {
    data: &'a [u8],
    pos: usize,
    bit_buf: u64,
    bit_cnt: u32,
}

impl<'a> BitReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            pos: 0,
            bit_buf: 0,
            bit_cnt: 0,
        }
    }

    fn refill(&mut self, need: u32) -> Result<(), String> {
        while self.bit_cnt < need {
            if self.pos >= self.data.len() {
                return Err("unexpected end of DEFLATE stream".into());
            }
            self.bit_buf |= (self.data[self.pos] as u64) << self.bit_cnt;
            self.pos += 1;
            self.bit_cnt += 8;
        }
        Ok(())
    }

    fn read_bits(&mut self, n: u32) -> Result<u32, String> {
        if n == 0 {
            return Ok(0);
        }
        self.refill(n)?;
        let val = (self.bit_buf & ((1u64 << n) - 1)) as u32;
        self.bit_buf >>= n;
        self.bit_cnt -= n;
        Ok(val)
    }

    fn align_byte(&mut self) {
        let drop = self.bit_cnt & 7;
        self.bit_buf >>= drop;
        self.bit_cnt -= drop;
    }

    fn read_u16_aligned(&mut self) -> Result<u16, String> {
        self.align_byte();
        let lo = self.read_bits(8)? as u16;
        let hi = self.read_bits(8)? as u16;
        Ok(lo | (hi << 8))
    }
}

struct HuffTable {
    max_bits: usize,
    // Fast lookup table indexed by bit-reversed code of width `max_bits`
    // Entry: (symbol << 5) | bit_len
    table: Vec<u32>,
}

impl HuffTable {
    fn build(lengths: &[u8]) -> Result<Self, String> {
        let max_bits = lengths.iter().copied().max().unwrap_or(0) as usize;
        if max_bits == 0 {
            return Ok(Self {
                max_bits: 1,
                table: vec![0; 2],
            });
        }
        if max_bits > 15 {
            return Err("invalid Huffman code length > 15".into());
        }
        let mut bl_count = [0u32; 16];
        for &l in lengths {
            if l > 0 {
                bl_count[l as usize] += 1;
            }
        }
        let mut next_code = [0u32; 16];
        let mut code = 0u32;
        for bits in 1..=max_bits {
            code = (code + bl_count[bits - 1]) << 1;
            next_code[bits] = code;
        }
        let size = 1usize << max_bits;
        let mut table = vec![0u32; size];
        for (sym, &len) in lengths.iter().enumerate() {
            let l = len as usize;
            if l == 0 {
                continue;
            }
            let c = next_code[l];
            next_code[l] += 1;
            let rev = reverse_bits(c, l);
            let step = 1usize << l;
            let entry = ((sym as u32) << 5) | (l as u32);
            let mut idx = rev as usize;
            while idx < size {
                table[idx] = entry;
                idx += step;
            }
        }
        Ok(Self { max_bits, table })
    }

    fn decode(&self, br: &mut BitReader<'_>) -> Result<u16, String> {
        let mb = self.max_bits as u32;
        while br.bit_cnt < mb && br.pos < br.data.len() {
            br.bit_buf |= (br.data[br.pos] as u64) << br.bit_cnt;
            br.pos += 1;
            br.bit_cnt += 8;
        }
        let mask = (1u64 << mb) - 1;
        let idx = (br.bit_buf & mask) as usize;
        let entry = self.table[idx];
        let len = entry & 0x1f;
        if len == 0 || len > br.bit_cnt {
            return Err("invalid Huffman symbol in DEFLATE stream".into());
        }
        br.bit_buf >>= len;
        br.bit_cnt -= len;
        Ok((entry >> 5) as u16)
    }
}

fn reverse_bits(mut v: u32, bits: usize) -> u32 {
    let mut r = 0u32;
    for _ in 0..bits {
        r = (r << 1) | (v & 1);
        v >>= 1;
    }
    r
}

const LEN_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LEN_EXTRA: [u32; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DIST_EXTRA: [u32; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];
const CL_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

fn inflate_deflate(data: &[u8]) -> Result<Vec<u8>, String> {
    let mut br = BitReader::new(data);
    let mut out = Vec::new();
    let fixed_lit = {
        let mut l = [0u8; 288];
        for i in 0..=143 {
            l[i] = 8;
        }
        for i in 144..=255 {
            l[i] = 9;
        }
        for i in 256..=279 {
            l[i] = 7;
        }
        for i in 280..=287 {
            l[i] = 8;
        }
        HuffTable::build(&l)?
    };
    let fixed_dist = HuffTable::build(&[5u8; 32])?;

    loop {
        let bfinal = br.read_bits(1)?;
        let btype = br.read_bits(2)?;
        match btype {
            0 => {
                let len = br.read_u16_aligned()? as usize;
                let nlen = br.read_u16_aligned()?;
                if (len as u16) != !nlen {
                    return Err("corrupt stored DEFLATE block".into());
                }
                for _ in 0..len {
                    out.push(br.read_bits(8)? as u8);
                }
            }
            1 => decode_block(&mut br, &fixed_lit, &fixed_dist, &mut out)?,
            2 => {
                let hlit = br.read_bits(5)? as usize + 257;
                let hdist = br.read_bits(5)? as usize + 1;
                let hclen = br.read_bits(4)? as usize + 4;
                let mut cl_lens = [0u8; 19];
                for i in 0..hclen {
                    cl_lens[CL_ORDER[i]] = br.read_bits(3)? as u8;
                }
                let cl_tab = HuffTable::build(&cl_lens)?;
                let mut lens = Vec::with_capacity(hlit + hdist);
                while lens.len() < hlit + hdist {
                    let sym = cl_tab.decode(&mut br)?;
                    match sym {
                        0..=15 => lens.push(sym as u8),
                        16 => {
                            let prev = *lens.last().ok_or_else(|| "bad repeat code".to_string())?;
                            let rep = br.read_bits(2)? as usize + 3;
                            for _ in 0..rep {
                                lens.push(prev);
                            }
                        }
                        17 => {
                            let rep = br.read_bits(3)? as usize + 3;
                            for _ in 0..rep {
                                lens.push(0);
                            }
                        }
                        18 => {
                            let rep = br.read_bits(7)? as usize + 11;
                            for _ in 0..rep {
                                lens.push(0);
                            }
                        }
                        _ => return Err("invalid code-length symbol".into()),
                    }
                }
                if lens.len() != hlit + hdist {
                    return Err("Huffman length table overrun".into());
                }
                let lit_tab = HuffTable::build(&lens[..hlit])?;
                let dist_tab = HuffTable::build(&lens[hlit..])?;
                decode_block(&mut br, &lit_tab, &dist_tab, &mut out)?;
            }
            _ => return Err("invalid DEFLATE block type 3".into()),
        }
        if bfinal != 0 {
            break;
        }
    }
    Ok(out)
}

fn decode_block(
    br: &mut BitReader<'_>,
    lit_tab: &HuffTable,
    dist_tab: &HuffTable,
    out: &mut Vec<u8>,
) -> Result<(), String> {
    loop {
        let sym = lit_tab.decode(br)?;
        if sym < 256 {
            out.push(sym as u8);
        } else if sym == 256 {
            return Ok(());
        } else if sym <= 285 {
            let li = (sym - 257) as usize;
            let len = LEN_BASE[li] as usize + br.read_bits(LEN_EXTRA[li])? as usize;
            let dsym = dist_tab.decode(br)? as usize;
            if dsym >= 30 {
                return Err("invalid distance symbol".into());
            }
            let dist = DIST_BASE[dsym] as usize + br.read_bits(DIST_EXTRA[dsym])? as usize;
            if dist == 0 || dist > out.len() {
                return Err("DEFLATE back-reference out of range".into());
            }
            let start = out.len() - dist;
            for k in 0..len {
                let b = out[start + (k % dist)];
                out.push(b);
            }
        } else {
            return Err("invalid literal/length symbol".into());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn crc32(data: &[u8]) -> u32 {
        let mut crc = 0xffff_ffffu32;
        for &b in data {
            crc ^= b as u32;
            for _ in 0..8 {
                crc = if (crc & 1) != 0 {
                    (crc >> 1) ^ 0xedb8_8320
                } else {
                    crc >> 1
                };
            }
        }
        !crc
    }

    fn adler32(data: &[u8]) -> u32 {
        let (mut a, mut b) = (1u32, 0u32);
        for &x in data {
            a = (a + x as u32) % 65521;
            b = (b + a) % 65521;
        }
        (b << 16) | a
    }

    fn make_chunk(ctype: &[u8; 4], payload: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(payload.len() as u32).to_be_bytes());
        out.extend_from_slice(ctype);
        out.extend_from_slice(payload);
        let mut crc_in = Vec::with_capacity(4 + payload.len());
        crc_in.extend_from_slice(ctype);
        crc_in.extend_from_slice(payload);
        out.extend_from_slice(&crc32(&crc_in).to_be_bytes());
        out
    }

    fn make_rgb_png(w: u32, h: u32, rgb: &[u8]) -> Vec<u8> {
        let mut raw = Vec::new();
        for row in 0..(h as usize) {
            raw.push(0); // None filter
            raw.extend_from_slice(&rgb[row * (w as usize) * 3..(row + 1) * (w as usize) * 3]);
        }
        // Stored zlib block
        let mut z = vec![0x78, 0x01, 0x01];
        let len = raw.len() as u16;
        z.extend_from_slice(&len.to_le_bytes());
        z.extend_from_slice(&(!len).to_le_bytes());
        z.extend_from_slice(&raw);
        z.extend_from_slice(&adler32(&raw).to_be_bytes());

        let mut ihdr = Vec::new();
        ihdr.extend_from_slice(&w.to_be_bytes());
        ihdr.extend_from_slice(&h.to_be_bytes());
        ihdr.extend_from_slice(&[8, 2, 0, 0, 0]);

        let mut png = PNG_SIG.to_vec();
        png.extend_from_slice(&make_chunk(b"IHDR", &ihdr));
        png.extend_from_slice(&make_chunk(b"IDAT", &z));
        png.extend_from_slice(&make_chunk(b"IEND", &[]));
        png
    }

    #[test]
    fn decodes_and_computes_exact_luma_and_rmse() {
        let black = decode_png(&make_rgb_png(2, 2, &[0; 12])).unwrap();
        let white = decode_png(&make_rgb_png(2, 2, &[255; 12])).unwrap();
        let (mean_b, min_b, max_b) = black.luma_stats();
        let (mean_w, min_w, max_w) = white.luma_stats();
        assert!((mean_b - 0.0).abs() < 1e-9 && min_b == 0.0 && max_b == 0.0);
        assert!(
            (mean_w - 1.0).abs() < 1e-9 && (min_w - 1.0).abs() < 1e-9 && (max_w - 1.0).abs() < 1e-9
        );
        assert!((black.pixel_rmse(&white).unwrap() - 1.0).abs() < 1e-9);
        assert!((black.pixel_rmse(&black).unwrap() - 0.0).abs() < 1e-9);
    }
}
