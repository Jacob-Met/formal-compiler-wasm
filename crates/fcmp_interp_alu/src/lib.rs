//! Validated straight-line WebAssembly scalar execution. Operands and results
//! retain their exact bit patterns. One unit of fuel is charged per decoded
//! instruction, including the final end and the instruction causing a trap.
#![forbid(unsafe_code)]

use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
use fcmp_instr_scalar::{validate_body, Context, Immediate, Instruction};
mod numeric;
mod signed_pow2;
pub use numeric::{evaluate, AluError};
use signed_pow2::Operation;

pub struct ScalarFunction {
    signature: FuncSig,
    operations: Vec<Operation>,
}

fn invalid(message: &str) -> CompileError {
    CompileError::TranslationValidationFailure(message.into())
}

impl ScalarFunction {
    pub fn compile(body: &[u8], signature: FuncSig) -> Result<Self, CompileError> {
        let operations = validate_body(body, &Context::default(), &signature, &[])?;
        for i in &operations {
            match i.opcode {
                0x0b | 0x1a | 0x20 | 0x41..=0xc4 => {}
                0xfc if matches!(i.subopcode, Some(0..=7)) => {}
                _ => return Err(invalid("instruction outside scalar ALU function")),
            }
        }
        Ok(Self {
            signature,
            operations: signed_pow2::lower(operations),
        })
    }

    pub fn execute(
        &self,
        arguments: &[WasmVal],
        mut fuel: u64,
    ) -> Result<ExecutionOutcome, CompileError> {
        if self.signature.params.len() != arguments.len() {
            return Err(invalid("wrong function argument count"));
        }
        for (&expected, value) in self.signature.params.iter().zip(arguments) {
            if value.val_type() != expected {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected,
                    actual: Some(value.val_type()),
                });
            }
        }
        let mut stack = Vec::new();
        for operation in &self.operations {
            let cost = match operation {
                Operation::Decoded(_) => 1,
                Operation::ConstantDivision(_) => 2,
            };
            if fuel < cost {
                return Ok(ExecutionOutcome::Trapped {
                    reason: TrapReason::FuelExhausted,
                    remaining_fuel: 0,
                });
            }
            fuel -= cost;
            let result = match operation {
                Operation::ConstantDivision(divisor) => divisor.apply(&mut stack),
                Operation::Decoded(i) => match (i.opcode, &i.immediate) {
                    (0x0b, _) => break,
                    (0x1a, _) => {
                        stack.pop().ok_or_else(|| invalid("missing drop operand"))?;
                        continue;
                    }
                    (0x20, Immediate::Index(k)) => {
                        stack.push(*arguments.get(*k as usize).ok_or(
                            CompileError::UnknownIndex {
                                kind: "local",
                                index: *k,
                            },
                        )?);
                        continue;
                    }
                    (0x41, Immediate::Bits32(v)) => {
                        stack.push(WasmVal::I32(*v));
                        continue;
                    }
                    (0x42, Immediate::Bits64(v)) => {
                        stack.push(WasmVal::I64(*v));
                        continue;
                    }
                    (0x43, Immediate::Bits32(v)) => {
                        stack.push(WasmVal::F32Bits(*v));
                        continue;
                    }
                    (0x44, Immediate::Bits64(v)) => {
                        stack.push(WasmVal::F64Bits(*v));
                        continue;
                    }
                    _ => evaluate(i, &mut stack),
                },
            };
            match result {
                Ok(()) => {}
                Err(AluError::Compile(e)) => return Err(e),
                Err(AluError::Trap(reason)) => {
                    return Ok(ExecutionOutcome::Trapped {
                        reason,
                        remaining_fuel: fuel,
                    })
                }
            }
        }
        Ok(ExecutionOutcome::Values {
            results: stack,
            remaining_fuel: fuel,
        })
    }
}
