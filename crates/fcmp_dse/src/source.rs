//! Byte offsets on lifted instructions refer to the expression after its local
//! declarations. Read just the metadata used for aliasing, after the workspace
//! Wasm parser, validator and CFG lifter have accepted the entire module.
use super::{bad, Result};
fn byte(s: &mut &[u8]) -> Result<u8> {
    let (b, tail) = s
        .split_first()
        .ok_or_else(|| bad("truncated Wasm metadata"))?;
    *s = tail;
    Ok(*b)
}
fn take<'a>(s: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (a, b) = s
        .split_at_checked(n)
        .ok_or_else(|| bad("invalid Wasm span"))?;
    *s = b;
    Ok(a)
}
fn word(s: &mut &[u8], signed: bool) -> Result<u32> {
    let mut out = 0u32;
    for shift in [0, 7, 14, 21, 28] {
        let b = byte(s)?;
        out |= u32::from(b & 127) << shift;
        if b & 128 == 0 {
            if signed && b & 64 != 0 && shift < 28 {
                out |= u32::MAX << (shift + 7);
            }
            return Ok(out);
        }
    }
    Err(bad("invalid Wasm immediate"))
}
pub struct Source<'a> {
    pub minimum: Option<u64>,
    pub bodies: Vec<&'a [u8]>,
}
impl<'a> Source<'a> {
    pub fn read(bytes: &'a [u8]) -> Result<Self> {
        let mut bytes = bytes.get(8..).ok_or_else(|| bad("missing Wasm header"))?;
        let mut minimum = None;
        let mut bodies = Vec::new();
        while !bytes.is_empty() {
            let id = byte(&mut bytes)?;
            let n = word(&mut bytes, false)?;
            let mut section = take(&mut bytes, n as usize)?;
            if id == 5 && word(&mut section, false)? == 1 {
                let flags = byte(&mut section)?;
                if matches!(flags, 0 | 1) {
                    minimum = Some(u64::from(word(&mut section, false)?) * 65536);
                }
            }
            if id == 10 {
                let count = word(&mut section, false)?;
                for _ in 0..count {
                    let n = word(&mut section, false)?;
                    let mut body = take(&mut section, n as usize)?;
                    let locals = word(&mut body, false)?;
                    for _ in 0..locals {
                        word(&mut body, false)?;
                        byte(&mut body)?;
                    }
                    bodies.push(body);
                }
            }
        }
        Ok(Self { minimum, bodies })
    }
}
fn immediate(body: &[u8], at: usize, op: u8) -> Result<&[u8]> {
    let mut b = body
        .get(at..)
        .ok_or_else(|| bad("invalid SSA source offset"))?;
    if byte(&mut b)? != op {
        return Err(bad("SSA operation disagrees with validated source"));
    }
    Ok(b)
}
pub fn offset(body: &[u8], at: usize, op: u8) -> Result<u32> {
    let mut b = immediate(body, at, op)?;
    word(&mut b, false)?;
    word(&mut b, false)
}
pub fn constant(body: &[u8], at: usize) -> Result<u32> {
    word(&mut immediate(body, at, 0x41)?, true)
}
