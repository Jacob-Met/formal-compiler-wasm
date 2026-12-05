use super::*;
use fcmp_instr_scalar::decode_one;
#[derive(Clone, Debug)]
pub struct FunctionPlan {
    pub function_index: u32,
    pub control: ControlPlan,
}

fn byte(bytes: &[u8], at: &mut usize) -> Result<u8> {
    let value = *bytes
        .get(*at)
        .ok_or_else(|| bad("truncated function body"))?;
    *at += 1;
    Ok(value)
}
fn u32_leb(bytes: &[u8], at: &mut usize) -> Result<u32> {
    let mut n = 0;
    for shift in [0, 7, 14, 21, 28] {
        let b = byte(bytes, at)?;
        if shift == 28 && b & 0xf0 != 0 {
            return Err(CompileError::InvalidLeb128Encoding);
        }
        n |= u32::from(b & 0x7f) << shift;
        if b & 0x80 == 0 {
            return Ok(n);
        }
    }
    Err(CompileError::InvalidLeb128Encoding)
}
fn skip(bytes: &[u8], at: &mut usize, n: usize) -> Result<()> {
    if n > bytes.len().saturating_sub(*at) {
        return Err(bad("truncated SIMD immediate"));
    }
    *at += n;
    Ok(())
}
// Module validation already type-checks SIMD. Only its encoded length is
// needed to assign control PCs; bytes inside SIMD literals are never opcodes.
fn skip_validated_simd(bytes: &[u8], at: &mut usize) -> Result<()> {
    let sub = u32_leb(bytes, at)?;
    if matches!(sub,0..=11|84..=93) {
        u32_leb(bytes, at)?;
        u32_leb(bytes, at)?;
    }
    match sub {
        12 | 13 => skip(bytes, at, 16),
        21..=34 | 84..=91 => skip(bytes, at, 1),
        _ => Ok(()),
    }
}
/// Validate all module sections and function signatures, then lower control
/// transfers in each defined function. Imported functions keep their indices.
pub fn validate_module(bytes: &[u8]) -> Result<Vec<FunctionPlan>> {
    let m = fcmp_module_sections::parse_module(bytes)?;
    let types: Vec<_> = m.types().iter().cloned().map(Arc::new).collect();
    let imports = m
        .function_types()
        .len()
        .checked_sub(m.bodies().len())
        .ok_or_else(|| bad("inconsistent function/code sections"))?;
    let mut result = Vec::with_capacity(m.bodies().len());
    for (i, &body) in m.bodies().iter().enumerate() {
        let index = imports + i;
        let sig = m.function_types()[index];
        let signature = types.get(sig as usize).ok_or(CompileError::UnknownIndex {
            kind: "function type",
            index: sig,
        })?;
        let mut at = 0;
        let groups = u32_leb(body, &mut at)?;
        for _ in 0..groups {
            u32_leb(body, &mut at)?;
            let b = byte(body, &mut at)?;
            ValType::from_wasm_byte(b).ok_or(CompileError::InvalidValTypeByte(b))?;
        }
        let mut b = Builder::new(&types, &signature.results);
        while at < body.len() {
            let ins = if body[at] == 0xfd {
                at += 1;
                skip_validated_simd(body, &mut at)?;
                Instruction {
                    opcode: 0xfd,
                    subopcode: None,
                    immediate: Immediate::None,
                }
            } else {
                let (ins, n) = decode_one(&body[at..])?;
                at += n;
                ins
            };
            b.accept(ins)?;
        }
        result.push(FunctionPlan {
            function_index: u32::try_from(index).map_err(|_| bad("too many functions"))?,
            control: b.finish()?,
        });
    }
    Ok(result)
}
