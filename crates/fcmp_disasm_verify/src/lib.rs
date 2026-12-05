//! Independent machine-byte decoding for the compiler subset. Register widths,
//! SIMD element shapes, signed offsets and ARM register-31 roles are explicit.
//! Instructions use architectural opcodes rather than assembler aliases.
#![forbid(unsafe_code)]
mod arm;
mod neon;
mod x64;
use fcmp_abi::{CompileError, TargetIsa};
pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(msg: &str) -> CompileError {
    CompileError::TranslationValidationFailure(msg.into())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bank {
    Gpr,
    HighByte,
    Vector,
    StackPointer,
    Zero,
    InstructionPointer,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Register {
    pub bank: Bank,
    pub number: u8,
    pub bits: u16,
    pub element_bits: u16,
}
fn reg(bank: Bank, number: u8, bits: u16) -> Register {
    Register {
        bank,
        number,
        bits,
        element_bits: 0,
    }
}
fn gp(n: u8, w: u16) -> Register {
    reg(Bank::Gpr, n, w)
}
fn vec_reg(n: u8, w: u16, element: u16) -> Register {
    Register {
        bank: Bank::Vector,
        number: n,
        bits: w,
        element_bits: element,
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressMode {
    Offset,
    PreIndex,
    PostIndex,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Memory {
    pub bits: u16,
    pub base: Option<Register>,
    pub index: Option<Register>,
    pub scale: u8,
    pub displacement: i64,
    pub mode: AddressMode,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operand {
    Register(Register),
    Memory(Memory),
    Immediate(i128),
    Relative(i64),
    Condition(u8),
    Shift(&'static str, u8),
    Lane(Register, u8),
    RegisterList(Register, u8),
    System(&'static str),
}
use Operand::{Condition as Cond, Immediate as I, Register as R, Relative as Rel};
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instruction {
    pub opcode: &'static str,
    pub operands: Vec<Operand>,
}
fn op(opcode: &'static str, operands: Vec<Operand>) -> Instruction {
    Instruction { opcode, operands }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fixup {
    X86Pc32,
    ArmJump26,
    ArmCall26,
    ArmCond19,
    ArmPage21,
    ArmAddLo12,
    ArmLoadStoreLo12(u8),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    pub kind: Fixup,
    pub byte_offset: u8,
    pub encoded: i64,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decoded {
    pub offset: usize,
    pub length: u8,
    pub instruction: Instruction,
    pub field: Option<Field>,
}
pub fn decode(target: TargetIsa, bytes: &[u8]) -> Result<Vec<Decoded>> {
    let mut out = Vec::new();
    let mut offset = 0;
    while offset < bytes.len() {
        let (instruction, length, field) = match target {
            TargetIsa::X86_64Avx2 => x64::one(&bytes[offset..])?,
            TargetIsa::AArch64Neon => {
                let w = bytes[offset..]
                    .get(..4)
                    .ok_or_else(|| bad("truncated A64 instruction"))?;
                let (i, f) = arm::one(u32::from_le_bytes([w[0], w[1], w[2], w[3]]))?;
                (i, 4, f)
            }
        };
        out.push(Decoded {
            offset,
            length,
            instruction,
            field,
        });
        offset += usize::from(length);
    }
    Ok(out)
}
pub fn verify(target: TargetIsa, bytes: &[u8], expected: &[Instruction]) -> Result<Vec<Decoded>> {
    let actual = decode(target, bytes)?;
    if !actual.iter().map(|x| &x.instruction).eq(expected) {
        return Err(bad("decoded opcode or operands differ"));
    }
    Ok(actual)
}
/// Verify a linked ELF relocation. place is the section address plus the ELF
/// relocation offset. The explicit addend includes the x86 PC-field bias.
pub fn verify_relocation(
    instruction: &Decoded,
    section: u64,
    offset: u64,
    kind: Fixup,
    symbol: u64,
    addend: i64,
) -> Result<()> {
    let f = instruction
        .field
        .ok_or_else(|| bad("instruction has no relocatable field"))?;
    let required = instruction.offset as u128 + u128::from(f.byte_offset);
    if required != u128::from(offset) || kind != f.kind {
        return Err(bad("relocation kind or field offset differs"));
    }
    let p = i128::from(section) + i128::from(offset);
    let s = i128::from(symbol) + i128::from(addend);
    let expected = match kind {
        Fixup::ArmPage21 => (s & !4095) - (p & !4095),
        Fixup::ArmAddLo12 | Fixup::ArmLoadStoreLo12(_) => s & 4095,
        _ => s - p,
    };
    if i128::from(f.encoded) != expected {
        return Err(bad("linked relocation value differs"));
    }
    Ok(())
}
pub fn validate_source(bytes: &[u8], target: TargetIsa) -> Result<usize> {
    Ok(fcmp_mach_ir::from_wasm(bytes, target)?.len())
}
