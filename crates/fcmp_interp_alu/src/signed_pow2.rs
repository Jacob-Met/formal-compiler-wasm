//! Constant signed division selected after validation. Each fused operation
//! retains the two source fuel charges and the WebAssembly MIN / -1 trap.
use super::{invalid, AluError, Immediate, Instruction, TrapReason, WasmVal};

pub(super) enum Operation {
    Decoded(Instruction),
    ConstantDivision(SignedPower),
}

#[derive(Clone, Copy)]
enum Width {
    I32,
    I64,
}

pub(super) struct SignedPower {
    width: Width,
    shift: u32,
    negative: bool,
}
impl SignedPower {
    fn recognize(constant: &Instruction, division: &Instruction) -> Option<Self> {
        let (width, value) = match (&constant.immediate, constant.opcode, division.opcode) {
            (Immediate::Bits32(n), 0x41, 0x6d) => (Width::I32, i64::from(*n as i32)),
            (Immediate::Bits64(n), 0x42, 0x7f) => (Width::I64, *n as i64),
            _ => return None,
        };
        let magnitude = value.unsigned_abs();
        if !magnitude.is_power_of_two() {
            return None;
        }
        Some(Self {
            width,
            shift: magnitude.trailing_zeros(),
            negative: value < 0,
        })
    }
    pub(super) fn apply(&self, stack: &mut [WasmVal]) -> Result<(), AluError> {
        let top = stack
            .last_mut()
            .ok_or_else(|| AluError::Compile(invalid("missing constant division dividend")))?;
        let (x, sign_shift, minimum) = match (self.width, *top) {
            (Width::I32, WasmVal::I32(v)) => (i64::from(v as i32), 31, i64::from(i32::MIN)),
            (Width::I64, WasmVal::I64(v)) => (v as i64, 63, i64::MIN),
            _ => return Err(AluError::Compile(invalid("constant division operand type"))),
        };
        if self.negative && self.shift == 0 && x == minimum {
            return Err(AluError::Trap(TrapReason::IntegerConversionOverflow));
        }
        let q = if self.shift == sign_shift {
            // The sign-bit-only word is the negative minimum, at either width.
            i64::from(x == minimum)
        } else {
            let mask = (1i64 << self.shift) - 1;
            let bias = (x >> sign_shift) & mask;
            // A negative dividend plus a nonnegative bias cannot overflow.
            let quotient = (x + bias) >> self.shift;
            if self.negative {
                -quotient
            } else {
                quotient
            }
        };
        *top = match self.width {
            Width::I32 => WasmVal::I32(q as u32),
            Width::I64 => WasmVal::I64(q as u64),
        };
        Ok(())
    }
}

pub(super) fn lower(instructions: Vec<Instruction>) -> Vec<Operation> {
    let mut code = Vec::with_capacity(instructions.len());
    let mut decoded = instructions.into_iter().peekable();
    while let Some(instruction) = decoded.next() {
        match decoded
            .peek()
            .and_then(|next| SignedPower::recognize(&instruction, next))
        {
            Some(constant) => {
                decoded.next();
                code.push(Operation::ConstantDivision(constant));
            }
            None => code.push(Operation::Decoded(instruction)),
        }
    }
    code
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FuncSig, ScalarFunction, ValType};
    #[test]
    fn public_compiler_selects_only_adjacent_nonzero_powers() {
        let selected = |immediate| {
            let f = ScalarFunction::compile(
                &[0x20, 0, 0x41, immediate, 0x6d, 0x0b],
                FuncSig::new(vec![ValType::I32], vec![ValType::I32]),
            )
            .unwrap();
            f.operations
                .iter()
                .filter(|op| matches!(op, Operation::ConstantDivision(_)))
                .count()
        };
        assert_eq!(selected(8), 1);
        assert_eq!(selected(0x78), 1);
        assert_eq!(selected(0), 0);
        assert_eq!(selected(7), 0);
        let f = ScalarFunction::compile(
            &[0x41, 8, 0x20, 0, 0x6d, 0x0b],
            FuncSig::new(vec![ValType::I32], vec![ValType::I32]),
        )
        .unwrap();
        assert!(f
            .operations
            .iter()
            .all(|o| matches!(o, Operation::Decoded(_))));
    }
}
