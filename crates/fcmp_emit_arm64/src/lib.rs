//! AArch64 code emission. Scalar leaves retain the selector ABI (fuel in X16).
//! NEON leaves retain their frame, linear-memory, fuel and result pointers.
#![forbid(unsafe_code)]
mod layout;
mod selected;
mod simd;
use fcmp_abi::{CompileError, TargetIsa};
pub use layout::{link, Image, Node, Reference, Symbol};
pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(message: &str) -> CompileError {
    CompileError::TranslationValidationFailure(message.to_owned())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    W32,
    X64,
}
impl Width {
    fn bits(self) -> u32 {
        if self == Self::X64 {
            64
        } else {
            32
        }
    }
    fn sf(self) -> u32 {
        u32::from(self == Self::X64) << 31
    }
}
fn register(n: u8) -> Result<u32> {
    if n > 31 {
        Err(bad("register number exceeds 31"))
    } else {
        Ok(u32::from(n))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Logical {
    And,
    Orr,
    Eor,
    Ands,
}
/// Find the shortest repeated power-of-two element. Its ones must make a
/// single circular run, so the zero-to-one transition uniquely locates immr.
pub fn logical_fields(width: Width, value: u64) -> Result<(u8, u8, u8)> {
    let w = width.bits();
    let full = u64::MAX >> (64 - w);
    if value == 0 || value == full || value & !full != 0 {
        return Err(bad("unencodable logical mask"));
    }
    for e in [2, 4, 8, 16, 32, 64] {
        if e > w {
            break;
        }
        let mask = u64::MAX >> (64 - e);
        let part = value & mask;
        let mut repeat = part;
        for i in (e..w).step_by(e as usize) {
            repeat |= part << i
        }
        if repeat != value {
            continue;
        }
        let rotated = (part << 1 | part >> (e - 1)) & mask;
        let starts = part & !rotated;
        if starts.count_ones() != 1 {
            return Err(bad("logical mask has multiple runs"));
        }
        let r = (e - starts.trailing_zeros()) % e;
        let s = (((0u32.wrapping_sub(e * 2)) & 63) | (part.count_ones() - 1)) as u8;
        return Ok((u8::from(e == 64), r as u8, s));
    }
    Err(bad("unencodable logical mask"))
}
pub fn logical(op: Logical, width: Width, rd: u8, rn: u8, value: u64) -> Result<u32> {
    let (n, r, s) = logical_fields(width, value)?;
    let opcode = match op {
        Logical::And => 0,
        Logical::Orr => 1,
        Logical::Eor => 2,
        Logical::Ands => 3,
    };
    Ok(width.sf()
        | 0x12000000
        | (opcode << 29)
        | (u32::from(n) << 22)
        | (u32::from(r) << 16)
        | (u32::from(s) << 10)
        | (register(rn)? << 5)
        | register(rd)?)
}
pub fn mov_wide(width: Width, rd: u8, value: u64) -> Result<Vec<u32>> {
    let rd = register(rd)?;
    if width == Width::W32 && value > u64::from(u32::MAX) {
        return Err(bad("constant exceeds W register"));
    }
    let mut out = vec![];
    for i in 0..width.bits() / 16 {
        let part = ((value >> (16 * i)) & 65535) as u32;
        if part != 0 {
            out.push(
                width.sf()
                    | if out.is_empty() {
                        0x52800000
                    } else {
                        0x72800000
                    }
                    | (i << 21)
                    | (part << 5)
                    | rd,
            )
        }
    }
    if out.is_empty() {
        out.push(width.sf() | 0x52800000 | rd)
    }
    Ok(out)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Byte,
    Half,
    Word,
    Double,
    Quad,
}
impl Access {
    fn exponent(self) -> u32 {
        match self {
            Self::Byte => 0,
            Self::Half => 1,
            Self::Word => 2,
            Self::Double => 3,
            Self::Quad => 4,
        }
    }
}
/// Prefer scaled unsigned offsets, falling back to the signed unscaled imm9.
pub fn load_store(load: bool, access: Access, rt: u8, base: u8, offset: i64) -> Result<u32> {
    let log = access.exponent();
    let regs = (register(base)? << 5) | register(rt)?;
    let size = if log == 4 { 0x04800000 } else { log << 30 };
    let prefix = size | (u32::from(load) << 22) | regs;
    let unit = 1i64 << log;
    if offset >= 0 && offset % unit == 0 && offset / unit <= 4095 {
        Ok(prefix | 0x39000000 | (((offset / unit) as u32) << 10))
    } else if (-256..=255).contains(&offset) {
        Ok(prefix | 0x38000000 | (((offset as u32) & 511) << 12))
    } else {
        Err(bad("load/store offset is not representable"))
    }
}
pub fn compile_scalar(bytes: &[u8]) -> Result<Vec<Vec<u8>>> {
    fcmp_mach_ir::from_wasm(bytes, TargetIsa::AArch64Neon)?;
    Ok(fcmp_isel_arm64_alu::compile(bytes)?
        .into_iter()
        .map(|f| f.words.into_iter().flat_map(u32::to_le_bytes).collect())
        .collect())
}
pub struct NeonFunction {
    pub image: Image,
    pub abi: fcmp_isel_arm64_neon::Compiled,
}
pub fn compile_neon(bytes: &[u8], base: u64) -> Result<Vec<NeonFunction>> {
    fcmp_mach_ir::from_wasm(bytes, TargetIsa::AArch64Neon)?;
    let mut start = base;
    fcmp_isel_arm64_neon::compile_module(bytes)?
        .into_iter()
        .map(|abi| {
            let nodes = selected::parse(&abi.assembly)?;
            let image = link(&nodes, start, &Default::default())?;
            start = start
                .checked_add(image.bytes.len() as u64)
                .ok_or_else(|| bad("module address overflow"))?;
            Ok(NeonFunction { image, abi })
        })
        .collect()
}
