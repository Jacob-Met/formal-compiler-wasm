use super::{bad, CompileError, Opcode};
type Result<T> = std::result::Result<T, CompileError>;
// The SSA exposes each decoded opcode and its byte index, but its public API
// does not re-export memarg types. Read the immediate at that verified index;
// do not relift operations or derive addresses from source instruction order.
fn byte(s: &mut &[u8]) -> Result<u8> {
    let (v, tail) = s
        .split_first()
        .ok_or_else(|| bad("truncated memory metadata"))?;
    *s = tail;
    Ok(*v)
}
fn u32leb(s: &mut &[u8]) -> Result<u32> {
    let mut n = 0;
    for i in 0..5 {
        let b = byte(s)?;
        if i == 4 && b & 0xf0 != 0 {
            return Err(bad("invalid u32 immediate"));
        }
        n |= u32::from(b & 0x7f) << (7 * i);
        if b & 0x80 == 0 {
            return Ok(n);
        }
    }
    Err(bad("unterminated u32 immediate"))
}
fn chunk<'a>(s: &mut &'a [u8]) -> Result<&'a [u8]> {
    let len = u32leb(s)? as usize;
    let (data, tail) = s
        .split_at_checked(len)
        .ok_or_else(|| bad("section or body extends past end"))?;
    *s = tail;
    Ok(data)
}
pub(super) fn bodies(bytes: &[u8]) -> Result<Vec<&[u8]>> {
    let mut data = bytes.get(8..).ok_or_else(|| bad("missing module header"))?;
    while !data.is_empty() {
        let id = byte(&mut data)?;
        let mut section = chunk(&mut data)?;
        if id != 10 {
            continue;
        }
        let n = u32leb(&mut section)?;
        let mut out = Vec::new();
        for _ in 0..n {
            let mut body = chunk(&mut section)?;
            let groups = u32leb(&mut body)?;
            for _ in 0..groups {
                u32leb(&mut body)?;
                byte(&mut body)?;
            }
            out.push(body)
        }
        if !section.is_empty() {
            return Err(bad("trailing code section bytes"));
        }
        return Ok(out);
    }
    Ok(vec![])
}
pub(super) fn fixed_access(
    op: &Opcode,
    body: &[u8],
    at: usize,
) -> Result<Option<(u32, u64, bool)>> {
    let (code, width, store, simd) = match op {
        Opcode::Scalar(i) => {
            let width = match i.opcode {
                0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4,
                0x29 | 0x2b | 0x37 | 0x39 => 8,
                0x2c | 0x2d | 0x30 | 0x31 | 0x3a | 0x3c => 1,
                0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2,
                _ => return Ok(None),
            };
            (u32::from(i.opcode), width, i.opcode >= 0x36, false)
        }
        Opcode::Simd(i) => {
            let code = i.opcode();
            let width = match code {
                0 | 11 => 16,
                1..=6 | 10 | 87 | 91 | 93 => 8,
                7 | 84 | 88 => 1,
                8 | 85 | 89 => 2,
                9 | 86 | 90 | 92 => 4,
                _ => return Ok(None),
            };
            (code, width, code == 11 || (88..=91).contains(&code), true)
        }
    };
    let mut s = body
        .get(at..)
        .ok_or_else(|| bad("SSA source offset outside function"))?;
    let first = byte(&mut s)?;
    if (simd && (first != 0xfd || u32leb(&mut s)? != code)) || (!simd && u32::from(first) != code) {
        return Err(bad("SSA source offset and decoded opcode disagree"));
    }
    let _alignment = u32leb(&mut s)?;
    let offset = u32leb(&mut s)?;
    Ok(Some((offset, width, store)))
}
