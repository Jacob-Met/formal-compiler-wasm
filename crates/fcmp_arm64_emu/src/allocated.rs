use super::*;
use fcmp_abi::{TargetIsa, ValType};
use fcmp_abi_calling_conv::{Frame, Place, Transfer};
use fcmp_mach_ir::{PReg, RegClass};

/// Lower the physical moves returned by the ABI planner to actual A64 words.
/// Locations are SP-relative after the caller has subtracted frame.subtract.
/// This bridge is independent of the scalar and NEON selectors.
pub fn transfer_words(frame: &Frame, moves: &[Transfer]) -> Result<Vec<u32>> {
    if frame.target != TargetIsa::AArch64Neon {
        return Err(bad("expected AAPCS64 frame"));
    }
    let mut words = Vec::with_capacity(moves.len());
    for &Transfer { from, to, ty } in moves {
        let register = |r: PReg| -> Result<u32> {
            if r.class != RegClass::of(ty)
                || r.number > 31
                || r.class == RegClass::Gpr && r.number == 31
            {
                return Err(bad("invalid move register"));
            }
            Ok(r.number.into())
        };
        let word = match (from, to) {
            (Place::Reg(a), Place::Reg(b)) => {
                let (n, d) = (register(a)?, register(b)?);
                match ty {
                    ValType::I32 => 0x2a0003e0 | n << 16 | d,
                    ValType::I64 => 0xaa0003e0 | n << 16 | d,
                    ValType::F32 => 0x1e204000 | n << 5 | d,
                    ValType::F64 => 0x1e604000 | n << 5 | d,
                    ValType::V128 => 0x4ea01c00 | n << 16 | n << 5 | d,
                    _ => return Err(bad("unsupported transfer type")),
                }
            }
            (Place::Reg(r), p @ Place::Mem(..)) | (p @ Place::Mem(..), Place::Reg(r)) => {
                let off = frame.displacement(p, ty)? / ty.byte_width() as u32;
                if off >= 4096 {
                    return Err(bad("transfer outside unsigned immediate range"));
                }
                let op = match ty {
                    ValType::I32 => 0xb9000000,
                    ValType::I64 => 0xf9000000,
                    ValType::F32 => 0xbd000000,
                    ValType::F64 => 0xfd000000,
                    ValType::V128 => 0x3d800000,
                    _ => return Err(bad("unsupported transfer type")),
                };
                op | u32::from(matches!(from, Place::Mem(..))) << 22
                    | off << 10
                    | 31 << 5
                    | register(r)?
            }
            _ => return Err(bad("allocator emitted unscheduled memory copy")),
        };
        words.push(word);
    }
    Ok(words)
}
