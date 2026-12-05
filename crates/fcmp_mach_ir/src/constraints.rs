use crate::{bad, Result};
use fcmp_abi::{TargetIsa, ValType};
use fcmp_ssa_ir::{Opcode, Operation};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VReg(pub usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RegClass {
    Gpr,
    Simd,
}
impl RegClass {
    pub fn of(ty: ValType) -> Self {
        match ty {
            ValType::F32 | ValType::F64 | ValType::V128 => Self::Simd,
            _ => Self::Gpr,
        }
    }
}

/// Physical numbers use Intel instruction encoding or AArch64 X/Q numbers.
/// Subregisters of different widths share this identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PReg {
    pub class: RegClass,
    pub number: u8,
}
fn gpr(number: u8) -> PReg {
    PReg {
        class: RegClass::Gpr,
        number,
    }
}
fn simd(number: u8) -> PReg {
    PReg {
        class: RegClass::Simd,
        number,
    }
}
impl PReg {
    pub fn allocatable(self, target: TargetIsa) -> bool {
        match (target, self.class) {
            (TargetIsa::X86_64Avx2, RegClass::Gpr) => {
                self.number < 16 && !matches!(self.number, 4 | 5)
            }
            (TargetIsa::X86_64Avx2, RegClass::Simd) => self.number < 16,
            (TargetIsa::AArch64Neon, RegClass::Gpr) => self.number < 29 && self.number != 18,
            (TargetIsa::AArch64Neon, RegClass::Simd) => self.number < 32,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StackSlotId(pub usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Location {
    Reg(PReg),
    Stack(StackSlotId),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Use,
    Def,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperandPos {
    Use,
    Def,
    EarlyDef,
    LateUse,
    /// Index into the complete logical operand list (inputs followed by results).
    TiedDefUse(usize),
    FixedReg(PReg),
    FixedStack(StackSlotId),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Operand {
    pub value: VReg,
    pub ty: ValType,
    pub role: Role,
    pub pos: OperandPos,
}
impl Operand {
    pub fn width_bits(&self) -> usize {
        self.ty.byte_width() * 8
    }
    pub fn class(&self) -> RegClass {
        RegClass::of(self.ty)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Clobbers {
    /// Written during input preparation, before late input reads.
    pub early: Vec<PReg>,
    /// Written by the instruction, including any designated result registers.
    pub late: Vec<PReg>,
}
fn caller_saved(target: TargetIsa) -> Vec<PReg> {
    match target {
        TargetIsa::X86_64Avx2 => [0, 1, 2, 6, 7, 8, 9, 10, 11]
            .into_iter()
            .map(gpr)
            .chain((0..16).map(simd))
            .collect(),
        // AAPCS64 preserves only the low 64 bits of V8..V15. Conservatively
        // treat the full aliased SIMD register as volatile across a call.
        TargetIsa::AArch64Neon => (0..18)
            .map(gpr)
            .chain([gpr(30)])
            .chain((0..32).map(simd))
            .collect(),
    }
}
fn call_positions(target: TargetIsa, ops: &mut [Operand], returns: bool) {
    let mut g = 0usize;
    let mut s = 0usize;
    let mut stack = 0usize;
    // Internal Wasm ABI: SysV/AAPCS argument banks, up to two results per bank.
    // Overflow uses logical, 16-byte spill slots; input and return areas overlay.
    let gs: &[u8] = match (target, returns) {
        (TargetIsa::X86_64Avx2, false) => &[7, 6, 2, 1, 8, 9],
        (TargetIsa::X86_64Avx2, true) => &[0, 2],
        (TargetIsa::AArch64Neon, false) => &[0, 1, 2, 3, 4, 5, 6, 7],
        (TargetIsa::AArch64Neon, true) => &[0, 1],
    };
    for op in ops {
        let preg = match op.class() {
            RegClass::Gpr => {
                let r = gs.get(g).copied().map(gpr);
                g += 1;
                r
            }
            RegClass::Simd => {
                let r = (s < if returns { 2 } else { 8 }).then(|| simd(s as u8));
                s += 1;
                r
            }
        };
        op.pos = match preg {
            Some(r) => OperandPos::FixedReg(r),
            None => {
                let slot = StackSlotId(stack);
                stack += 1;
                OperandPos::FixedStack(slot)
            }
        };
    }
}

pub(crate) fn constrain(
    target: TargetIsa,
    op: &Operation,
    operands: &mut [Operand],
    uses: usize,
) -> Result<Clobbers> {
    let sig = op.signature();
    if sig.params.len() != uses
        || !sig
            .params
            .iter()
            .chain(&sig.results)
            .copied()
            .eq(operands.iter().map(|o| o.ty))
    {
        return Err(bad("operation signature mismatch"));
    }
    let mut clobbers = Clobbers::default();
    let Opcode::Scalar(scalar) = op.opcode() else {
        return Ok(clobbers);
    };
    let code = scalar.opcode;
    if matches!(code, 0x10 | 0x11) {
        let (inputs, outputs) = operands.split_at_mut(uses);
        // The trailing indirect table index selects the callee before call entry.
        let nargs = uses
            .checked_sub(usize::from(code == 0x11))
            .ok_or_else(|| bad("missing call selector"))?;
        call_positions(target, &mut inputs[..nargs], false);
        call_positions(target, outputs, true);
        clobbers.late = caller_saved(target);
    } else if target == TargetIsa::X86_64Avx2 {
        match code {
            // Signed/unsigned Wasm division and remainder use EDX:EAX / RDX:RAX.
            0x6d..=0x70 | 0x7f..=0x82 => {
                let [dividend, divisor, out] = operands else {
                    return Err(bad("division arity"));
                };
                dividend.pos = OperandPos::FixedReg(gpr(0));
                divisor.pos = OperandPos::LateUse;
                out.pos = OperandPos::FixedReg(gpr(if matches!(code, 0x6f | 0x70 | 0x81 | 0x82) {
                    2
                } else {
                    0
                }));
                clobbers.early = vec![gpr(2)];
                clobbers.late = vec![gpr(0), gpr(2)];
            }
            // Destructive scalar two-address arithmetic; variable shifts use CL.
            0x6a..=0x6c | 0x71..=0x78 | 0x7c..=0x7e | 0x83..=0x8a => {
                let [_, rhs, out] = operands else {
                    return Err(bad("integer binary arity"));
                };
                out.pos = OperandPos::TiedDefUse(0);
                if matches!(code,0x74..=0x78|0x86..=0x8a) {
                    rhs.pos = OperandPos::FixedReg(gpr(1));
                }
            }
            _ => {}
        }
    } else if matches!(code, 0x6f | 0x70 | 0x81 | 0x82) {
        // SDIV/UDIV followed by MSUB uses the output as quotient scratch.
        // Neither still-needed original operand may alias this early result.
        let [lhs, rhs, out] = operands else {
            return Err(bad("remainder arity"));
        };
        lhs.pos = OperandPos::LateUse;
        rhs.pos = OperandPos::LateUse;
        out.pos = OperandPos::EarlyDef;
    }
    Ok(clobbers)
}

/// Check local register allocation at the input and output program points.
/// live_through contains physical locations that still hold distinct live values
/// after the operation, including values moved aside for a destructive tie.
pub(crate) fn allocation(
    target: TargetIsa,
    ops: &[Operand],
    clobbers: &Clobbers,
    assigned: &[Location],
    live_through: &[PReg],
) -> Result<()> {
    if assigned.len() != ops.len() {
        return Err(bad("allocation arity"));
    }
    for (i, (op, &loc)) in ops.iter().zip(assigned).enumerate() {
        match (op.pos, loc) {
            (OperandPos::FixedStack(a), Location::Stack(b)) if a == b => {}
            (OperandPos::FixedStack(_), _) | (_, Location::Stack(_)) => {
                return Err(bad("unexpected stack location"))
            }
            (_, Location::Reg(r)) => {
                if !r.allocatable(target) || r.class != op.class() {
                    return Err(bad("physical register class or index"));
                }
                if matches!(op.pos,OperandPos::FixedReg(p) if p!=r) {
                    return Err(bad("fixed register mismatch"));
                }
                if op.role == Role::Def && live_through.contains(&r) {
                    return Err(bad("result overwrites live value"));
                }
                if op.pos == OperandPos::LateUse && clobbers.early.contains(&r) {
                    return Err(bad("early clobber destroys late input"));
                }
            }
        }
        if let OperandPos::TiedDefUse(j) = op.pos {
            let src = ops.get(j).ok_or_else(|| bad("invalid tie"))?;
            if op.role != Role::Def
                || src.role != Role::Use
                || src.ty != op.ty
                || assigned[j] != loc
            {
                return Err(bad("unsatisfied destructive tie"));
            }
        }
        for (other, &otherloc) in ops[..i].iter().zip(&assigned[..i]) {
            if otherloc != loc {
                continue;
            }
            let simultaneous = other.role == op.role
                || op.pos == OperandPos::EarlyDef
                || other.pos == OperandPos::EarlyDef;
            if simultaneous && (other.value != op.value || other.role != op.role) {
                return Err(bad("simultaneous operands alias"));
            }
        }
    }
    if live_through
        .iter()
        .any(|r| !r.allocatable(target) || clobbers.early.contains(r) || clobbers.late.contains(r))
    {
        return Err(bad("live register crosses a clobber"));
    }
    Ok(())
}
