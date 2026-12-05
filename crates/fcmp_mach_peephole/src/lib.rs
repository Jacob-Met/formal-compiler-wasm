//! Typed integer machine IR with an executable, source-metered Wasm consumer.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ExecutionOutcome, TargetIsa, TrapReason, ValType, WasmVal};
use TargetIsa::{AArch64Neon as Arm, X86_64Avx2 as X86};
mod asm;
pub mod opt;
pub use asm::register_assembly;
mod lower;
pub use lower::{compile, Function};
pub type Reg = usize;
pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    W32,
    W64,
}
impl Width {
    fn bytes(self) -> usize {
        if self == Self::W32 {
            4
        } else {
            8
        }
    }
    fn cut(self, x: u64) -> u64 {
        if self == Self::W32 {
            x as u32 as u64
        } else {
            x
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flag {
    Z,
    N,
    C,
    V,
    P,
    A,
}
impl Flag {
    pub fn bit(self) -> u8 {
        1 << self as u8
    }
}
/// x86 XOR leaves AF undefined; ARM has only N,Z,C,V.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Flags {
    pub bits: u8,
    pub defined: u8,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transfer {
    Load,
    Store,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    pub kind: Transfer,
    pub width: Width,
    pub base: Reg,
    pub reg: Reg,
    pub offset: i64,
    pub fuel: u64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Fuel(u64),
    Mov(Width, Reg, Reg),
    Imm(Width, Reg, u64),
    ZeroExtend(Reg, Reg),
    Sub(Width, Reg, Reg),
    SubFlags(Width, Reg, Reg),
    CmpZero(Width, Reg),
    Set(Reg, Flag),
    XorZero(Reg),
    ZeroReg(Reg),
    Mem(Access),
    GuardedPair(Access, Access),
}
impl Op {
    fn max_reg(self) -> Option<usize> {
        match self {
            Self::Fuel(_) => None,
            Self::Mov(_, a, b)
            | Self::Sub(_, a, b)
            | Self::SubFlags(_, a, b)
            | Self::ZeroExtend(a, b) => Some(a.max(b)),
            Self::Imm(_, r, _)
            | Self::Set(r, _)
            | Self::CmpZero(_, r)
            | Self::XorZero(r)
            | Self::ZeroReg(r) => Some(r),
            Self::Mem(a) => Some(a.reg.max(a.base)),
            Self::GuardedPair(a, b) => Some(a.reg.max(b.reg).max(a.base).max(b.base)),
        }
    }
}
fn debit(f: &mut u64, n: u64) -> std::result::Result<(), TrapReason> {
    if *f < n {
        *f = 0;
        Err(TrapReason::FuelExhausted)
    } else {
        *f -= n;
        Ok(())
    }
}
fn arithmetic_flags(isa: TargetIsa, w: Width, l: u64, r: u64) -> Flags {
    let (a, b) = (w.cut(l), w.cut(r));
    let res = w.cut(a.wrapping_sub(b));
    let sign = 1u64 << (8 * w.bytes() - 1);
    let mut bits = 0;
    for (flag, val) in [
        (Flag::Z, res == 0),
        (Flag::N, res & sign != 0),
        (Flag::C, if isa == Arm { a >= b } else { a < b }),
        (Flag::V, ((a ^ b) & (a ^ res) & sign) != 0),
        (Flag::P, isa == X86 && (res as u8).count_ones() % 2 == 0),
        (Flag::A, isa == X86 && (a ^ b ^ res) & 16 != 0),
    ] {
        if val {
            bits |= flag.bit();
        }
    }
    Flags {
        bits,
        defined: if isa == Arm { 15 } else { 63 },
    }
}
fn address(reg: u64, offset: i64, size: usize, len: usize) -> Option<usize> {
    let start = i128::from(reg as u32) + i128::from(offset);
    let start = usize::try_from(start).ok()?;
    (start.checked_add(size)? <= len).then_some(start)
}
fn transfer(
    a: Access,
    regs: &mut [u64],
    mem: &mut [u8],
    fuel: &mut u64,
) -> std::result::Result<(), TrapReason> {
    debit(fuel, a.fuel)?;
    let size = a.width.bytes();
    let i = address(regs[a.base], a.offset, size, mem.len())
        .ok_or(TrapReason::OutOfBoundsMemoryAccess)?;
    let span = &mut mem[i..i + size];
    match a.kind {
        Transfer::Load => {
            let mut data = [0; 8];
            data[..size].copy_from_slice(span);
            regs[a.reg] = u64::from_le_bytes(data);
        }
        Transfer::Store => span.copy_from_slice(&regs[a.reg].to_le_bytes()[..size]),
    }
    Ok(())
}
fn pair(
    a: Access,
    b: Access,
    regs: &mut [u64],
    mem: &mut [u8],
    fuel: &mut u64,
) -> std::result::Result<(), TrapReason> {
    // Only dispatch the paired memory instruction after both original accesses
    // and charges can finish. Otherwise execute in original order, retaining the
    // first store and first debit if the second instruction traps.
    let k = a.width.bytes();
    let i = address(regs[a.base], a.offset, 2 * k, mem.len());
    if let (Some(start), Some(total)) = (i, a.fuel.checked_add(b.fuel)) {
        if *fuel >= total {
            *fuel -= total;
            let span = &mut mem[start..start + 2 * k];
            match a.kind {
                Transfer::Store => {
                    let word = u128::from(a.width.cut(regs[a.reg]))
                        | u128::from(a.width.cut(regs[b.reg])) << (8 * k);
                    span.copy_from_slice(&word.to_le_bytes()[..2 * k]);
                }
                Transfer::Load => {
                    let mut bytes = [0; 16];
                    bytes[..2 * k].copy_from_slice(span);
                    let word = u128::from_le_bytes(bytes);
                    regs[a.reg] = a.width.cut(word as u64);
                    regs[b.reg] = a.width.cut((word >> (8 * k)) as u64);
                }
            }
            return Ok(());
        }
    }
    transfer(a, regs, mem, fuel)?;
    transfer(b, regs, mem, fuel)
}
pub fn can_pair(a: Access, b: Access) -> bool {
    let k = a.width.bytes() as i64;
    a.kind == b.kind
        && a.width == b.width
        && a.base == b.base
        && a.reg != b.reg
        && (a.kind != Transfer::Load || a.reg != a.base)
        && a.offset % k == 0
        && (-64..=63).contains(&(a.offset / k))
        && a.offset.checked_add(k) == Some(b.offset)
}
/// A64 signed-scaled imm7 LDP/STP fast-path word, after physical allocation.
/// Encoding 31 has SP/ZR semantics, so it cannot name an ordinary virtual value.
pub fn pair_word(a: Access, b: Access) -> Option<u32> {
    if !can_pair(a, b) || a.base >= 31 || a.reg >= 31 || b.reg >= 31 {
        return None;
    }
    let width = if a.width == Width::W64 { 0x80000000 } else { 0 };
    let load = if a.kind == Transfer::Load {
        0x00400000
    } else {
        0
    };
    let scaled = (a.offset / a.width.bytes() as i64) as u32 & 127;
    Some(
        0x29000000
            | width
            | load
            | (scaled << 15)
            | ((b.reg as u32) << 10)
            | ((a.base as u32) << 5)
            | a.reg as u32,
    )
}
/// Execute a basic block. The outer result reports malformed machine IR and the
/// inner result reports a Wasm trap. Flags declared live by the caller and all
/// register/memory observations on successful exit are preserved by optimization.
pub fn run_block(
    isa: TargetIsa,
    ops: &[Op],
    regs: &mut [u64],
    flags: &mut Flags,
    mem: &mut [u8],
    fuel: &mut u64,
) -> Result<std::result::Result<(), TrapReason>> {
    for &op in ops {
        if op.max_reg().is_some_and(|r| r >= regs.len()) {
            return Err(bad("invalid machine register"));
        }
        match op {
            Op::GuardedPair(a, b) if isa != Arm || !can_pair(a, b) => {
                return Err(bad("invalid paired operation"))
            }
            Op::ZeroReg(_) if isa != Arm => return Err(bad("zero-register move requires AArch64")),
            Op::XorZero(_) if isa != X86 => return Err(bad("xor zero requires x86-64")),
            Op::Set(_, Flag::P | Flag::A) if isa == Arm => {
                return Err(bad("unavailable AArch64 flag"))
            }
            _ => {}
        }
    }
    for &op in ops {
        let result = match op {
            Op::Fuel(n) => debit(fuel, n),
            Op::Mov(w, d, s) => {
                regs[d] = w.cut(regs[s]);
                Ok(())
            }
            Op::Imm(w, d, x) => {
                regs[d] = w.cut(x);
                Ok(())
            }
            Op::ZeroExtend(d, s) => {
                regs[d] = regs[s] as u32 as u64;
                Ok(())
            }
            Op::Sub(w, d, s) | Op::SubFlags(w, d, s) => {
                let a = regs[d];
                let b = regs[s];
                if isa == X86 || matches!(op, Op::SubFlags(..)) {
                    *flags = arithmetic_flags(isa, w, a, b);
                }
                regs[d] = w.cut(a.wrapping_sub(b));
                Ok(())
            }
            Op::CmpZero(w, r) => {
                *flags = arithmetic_flags(isa, w, regs[r], 0);
                Ok(())
            }
            Op::Set(d, f) => {
                if flags.defined & f.bit() == 0 {
                    return Err(bad("undefined machine flag read"));
                }
                regs[d] = u64::from(flags.bits & f.bit() != 0);
                Ok(())
            }
            Op::ZeroReg(d) => {
                regs[d] = 0;
                Ok(())
            }
            Op::XorZero(d) => {
                regs[d] = 0;
                *flags = Flags {
                    bits: Flag::Z.bit() | Flag::P.bit(),
                    defined: 63 ^ Flag::A.bit(),
                };
                Ok(())
            }
            Op::Mem(a) => transfer(a, regs, mem, fuel),
            Op::GuardedPair(a, b) => pair(a, b, regs, mem, fuel),
        };
        if let Err(t) = result {
            return Ok(Err(t));
        }
    }
    Ok(Ok(()))
}
