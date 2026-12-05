//! Replace the encoder's single probe expression while maintaining both nested
//! length prefixes. Offsets come from section/body/local vectors, never from a
//! search for opcode bytes in integer immediates, data segments or custom names.
use crate::{bad, CompileError, Result};
pub(crate) fn uint(out: &mut Vec<u8>, mut x: u32) {
    loop {
        let b = (x & 127) as u8;
        x >>= 7;
        out.push(if x == 0 { b } else { b | 128 });
        if x == 0 {
            break;
        }
    }
}
pub(crate) fn sint(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let b = (v as u8) & 127;
        v >>= 7;
        let done = (v == 0 && b & 64 == 0) || (v == -1 && b & 64 != 0);
        out.push(if done { b } else { b | 128 });
        if done {
            break;
        }
    }
}
fn read(b: &[u8], p: &mut usize) -> Result<u32> {
    let mut v = 0;
    for shift in [0, 7, 14, 21, 28] {
        let a = *b.get(*p).ok_or(CompileError::InvalidLeb128Encoding)?;
        *p += 1;
        if shift == 28 && a > 15 {
            return Err(CompileError::InvalidLeb128Encoding);
        }
        v |= ((a & 127) as u32) << shift;
        if a & 128 == 0 {
            return Ok(v);
        }
    }
    Err(CompileError::InvalidLeb128Encoding)
}
fn blob<'a>(bytes: &'a [u8], p: &mut usize) -> Result<&'a [u8]> {
    let n = read(bytes, p)? as usize;
    let end = p.checked_add(n).ok_or_else(|| bad("size overflow"))?;
    let v = bytes
        .get(*p..end)
        .ok_or_else(|| bad("truncated section or body"))?;
    *p = end;
    Ok(v)
}
fn sized(out: &mut Vec<u8>, bytes: &[u8]) -> Result<()> {
    uint(
        out,
        u32::try_from(bytes.len()).map_err(|_| bad("body or section length exceeds u32"))?,
    );
    out.extend_from_slice(bytes);
    Ok(())
}
pub(crate) fn install(source: &[u8], probe: &[u8], mark: usize) -> Result<(Vec<u8>, usize)> {
    if source.get(..8) != Some(b"\0asm\x01\0\0\0") {
        return Err(CompileError::MalformedModuleHeader);
    }
    if mark >= probe.len() {
        return Err(bad("mutation outside probe"));
    }
    let mut out = source[..8].to_vec();
    let mut p = 8;
    let mut mutation = None;
    while p < source.len() {
        let id = source[p];
        p += 1;
        let section = blob(source, &mut p)?;
        out.push(id);
        if id != 10 {
            sized(&mut out, section)?;
            continue;
        }
        let mut q = 0;
        let count = read(section, &mut q)?;
        let mut code = vec![];
        uint(&mut code, count);
        let mut offset = None;
        for i in 0..count {
            let body = blob(section, &mut q)?;
            if i != 1 {
                sized(&mut code, body)?;
                continue;
            }
            let mut r = 0;
            let groups = read(body, &mut r)?;
            for _ in 0..groups {
                read(body, &mut r)?;
                let ty = *body.get(r).ok_or_else(|| bad("missing local type"))?;
                if fcmp_abi::ValType::from_wasm_byte(ty).is_none() {
                    return Err(CompileError::InvalidValTypeByte(ty));
                }
                r += 1;
            }
            if body.get(r..) != Some(&[0x41, 0, 0x0b][..]) {
                return Err(bad("expected encoder probe expression"));
            }
            let mut replacement = body[..r].to_vec();
            replacement.extend_from_slice(probe);
            replacement.push(0x0b);
            sized(&mut code, &replacement)?;
            offset = Some(code.len() - replacement.len() + r + mark);
        }
        if q != section.len() {
            return Err(bad("trailing code bytes"));
        }
        sized(&mut out, &code)?;
        mutation =
            Some(out.len() - code.len() + offset.ok_or_else(|| bad("missing probe function"))?);
    }
    Ok((out, mutation.ok_or_else(|| bad("missing code section"))?))
}
