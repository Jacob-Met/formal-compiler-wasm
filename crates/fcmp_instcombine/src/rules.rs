use fcmp_instr_scalar::{Immediate, Instruction};
use fcmp_ir_interp::Opcode;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Eqz,
    Eq,
    Ne,
    LtS,
    LtU,
    GtS,
    GtU,
    LeS,
    LeU,
    GeS,
    GeU,
    Clz,
    Ctz,
    Pop,
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    ShrS,
    ShrU,
    RotL,
    RotR,
}
use Kind::*;
const CMP: [Kind; 11] = [Eqz, Eq, Ne, LtS, LtU, GtS, GtU, LeS, LeU, GeS, GeU];
const SIMPLE: [Kind; 6] = [Clz, Ctz, Pop, Add, Sub, Mul];
const BITS: [Kind; 8] = [And, Or, Xor, Shl, ShrS, ShrU, RotL, RotR];
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Int {
    pub width: u32,
    pub kind: Kind,
}
impl Int {
    pub fn decode(op: &Opcode) -> Option<Self> {
        let Opcode::Scalar(i) = op else {
            return None;
        };
        let n = i.opcode;
        if i.subopcode.is_some() || i.immediate != Immediate::None {
            return None;
        }
        for (start, width, kinds) in [
            (0x45, 32, &CMP[..]),
            (0x50, 64, &CMP[..]),
            (0x67, 32, &SIMPLE[..]),
            (0x79, 64, &SIMPLE[..]),
            (0x71, 32, &BITS[..]),
            (0x83, 64, &BITS[..]),
        ] {
            if let Some(&kind) = n.checked_sub(start).and_then(|v| kinds.get(v as usize)) {
                return Some(Self { width, kind });
            }
        }
        None
    }
    pub fn opcode(self) -> Opcode {
        let w = self.width == 64;
        let n = match self.kind {
            Eqz | Eq | Ne | LtS | LtU | GtS | GtU | LeS | LeU | GeS | GeU => {
                (if w { 0x50 } else { 0x45 }) + self.kind as u8
            }
            Clz | Ctz | Pop | Add | Sub | Mul => {
                (if w { 0x79 } else { 0x67 }) + (self.kind as u8 - Clz as u8)
            }
            And | Or | Xor | Shl | ShrS | ShrU | RotL | RotR => {
                (if w { 0x83 } else { 0x71 }) + (self.kind as u8 - And as u8)
            }
        };
        Opcode::Scalar(Instruction {
            opcode: n,
            subopcode: None,
            immediate: Immediate::None,
        })
    }
    pub fn mask(self) -> u64 {
        if self.width == 32 {
            u32::MAX as u64
        } else {
            u64::MAX
        }
    }
    pub fn result_width(self) -> u32 {
        if CMP.contains(&self.kind) {
            32
        } else {
            self.width
        }
    }
    fn signed(self, x: u64) -> i64 {
        if self.width == 32 {
            x as i32 as i64
        } else {
            x as i64
        }
    }
    pub fn evaluate(self, a: u64, b: u64) -> u64 {
        let n = (b as u32) & (self.width - 1);
        let signed = self.signed(a);
        let bs = self.signed(b);
        let v = match self.kind {
            Eqz => (a == 0) as u64,
            Eq => (a == b) as u64,
            Ne => (a != b) as u64,
            LtS => (signed < bs) as u64,
            LtU => (a < b) as u64,
            GtS => (signed > bs) as u64,
            GtU => (a > b) as u64,
            LeS => (signed <= bs) as u64,
            LeU => (a <= b) as u64,
            GeS => (signed >= bs) as u64,
            GeU => (a >= b) as u64,
            Clz => (a.leading_zeros() - (64 - self.width)) as u64,
            Ctz => a.trailing_zeros().min(self.width) as u64,
            Pop => a.count_ones() as u64,
            Add => a.wrapping_add(b),
            Sub => a.wrapping_sub(b),
            Mul => a.wrapping_mul(b),
            And => a & b,
            Or => a | b,
            Xor => a ^ b,
            Shl => a << n,
            ShrS => (signed >> n) as u64,
            ShrU => a >> n,
            RotL if self.width == 32 => (a as u32).rotate_left(n) as u64,
            RotL => a.rotate_left(n),
            RotR if self.width == 32 => (a as u32).rotate_right(n) as u64,
            RotR => a.rotate_right(n),
        };
        v & self.mask()
    }
}
impl Kind {
    pub fn commutes(self) -> bool {
        matches!(self, Add | Mul | And | Or | Xor | Eq | Ne)
    }
    pub fn associative(self) -> bool {
        matches!(self, Add | Mul | And | Or | Xor)
    }
    pub fn inverse_cmp(self) -> Option<Self> {
        Some(match self {
            Eq => Ne,
            Ne => Eq,
            LtS => GeS,
            LtU => GeU,
            GtS => LeS,
            GtU => LeU,
            LeS => GtS,
            LeU => GtU,
            GeS => LtS,
            GeU => LtU,
            _ => return None,
        })
    }
}
pub(crate) fn literal(op: &Opcode) -> Option<(u32, u64)> {
    match op {
        Opcode::Scalar(Instruction {
            opcode: 0x41,
            subopcode: None,
            immediate: Immediate::Bits32(v),
        }) => Some((32, *v as u64)),
        Opcode::Scalar(Instruction {
            opcode: 0x42,
            subopcode: None,
            immediate: Immediate::Bits64(v),
        }) => Some((64, *v)),
        _ => None,
    }
}
pub(crate) fn constant(width: u32, v: u64) -> Opcode {
    let (opcode, immediate) = if width == 32 {
        (0x41, Immediate::Bits32(v as u32))
    } else {
        (0x42, Immediate::Bits64(v))
    };
    Opcode::Scalar(Instruction {
        opcode,
        subopcode: None,
        immediate,
    })
}
