use super::*;
use fcmp_instr_scalar::{validate_body, Context, Immediate, Instruction};

/// Validated straight-line memory expression. Parameters are Wasm locals.
/// Each instruction, including a trapping instruction and end, costs one fuel.
pub struct MemoryFunction {
    signature: FuncSig,
    ops: Vec<Instruction>,
}
fn invalid(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn pop(stack: &mut Vec<WasmVal>) -> Result<WasmVal, CompileError> {
    stack
        .pop()
        .ok_or_else(|| invalid("operand stack underflow"))
}
fn i32val(v: WasmVal) -> Result<u32, CompileError> {
    if let WasmVal::I32(x) = v {
        Ok(x)
    } else {
        Err(CompileError::OperandStackTypeMismatch {
            expected: ValType::I32,
            actual: Some(v.val_type()),
        })
    }
}
fn bits(v: WasmVal) -> Result<u64, CompileError> {
    match v {
        WasmVal::I32(x) | WasmVal::F32Bits(x) => Ok(u64::from(x)),
        WasmVal::I64(x) | WasmVal::F64Bits(x) => Ok(x),
        _ => Err(invalid("expected scalar memory operand")),
    }
}
// Byte widths are encoded separately from the declared Wasm value types.
fn width(op: u8) -> usize {
    match op {
        0x29 | 0x2b | 0x37 | 0x39 => 8,
        0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4,
        0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2,
        _ => 1,
    }
}
fn loaded(op: u8, bytes: [u8; 8]) -> WasmVal {
    let mut val = u64::from_le_bytes(bytes);
    if matches!(op, 0x2c | 0x2e | 0x30 | 0x32 | 0x34) {
        let shift = 64 - width(op) * 8;
        val = (((val << shift) as i64) >> shift) as u64;
    }
    match op {
        0x2a => WasmVal::F32Bits(val as u32),
        0x2b => WasmVal::F64Bits(val),
        0x29 | 0x30..=0x35 => WasmVal::I64(val),
        _ => WasmVal::I32(val as u32),
    }
}

impl MemoryFunction {
    pub fn compile(body: &[u8], signature: FuncSig) -> Result<Self, CompileError> {
        let ctx = Context {
            memory_count: 1,
            ..Context::default()
        };
        let ops = validate_body(body, &ctx, &signature, &[])?;
        for i in &ops {
            match (i.opcode, i.subopcode) {
                (0x01 | 0x0b | 0x1a | 0x20..=0x22 | 0x28..=0x44, None) | (0xfc, Some(10 | 11)) => {}
                _ => {
                    return Err(invalid(
                        "instruction outside straight-line scalar memory subset",
                    ))
                }
            }
        }
        Ok(Self { signature, ops })
    }
    pub fn execute(
        &self,
        memory: &mut LinearMemory,
        args: &[WasmVal],
        mut fuel: u64,
    ) -> Result<ExecutionOutcome, CompileError> {
        if self.signature.params.len() != args.len() {
            return Err(invalid("wrong argument count"));
        }
        for (&expected, v) in self.signature.params.iter().zip(args) {
            if expected != v.val_type() {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected,
                    actual: Some(v.val_type()),
                });
            }
        }
        let mut locals = args.to_vec();
        let mut stack = Vec::new();
        for i in &self.ops {
            if fuel == 0 {
                return Ok(ExecutionOutcome::Trapped {
                    reason: TrapReason::FuelExhausted,
                    remaining_fuel: 0,
                });
            }
            fuel -= 1;
            let effect: Result<(), TrapReason> = match (i.opcode, &i.immediate) {
                (0x01, _) => Ok(()),
                (0x0b, _) => break,
                (0x1a, _) => {
                    pop(&mut stack)?;
                    Ok(())
                }
                (0x20..=0x22, Immediate::Index(k)) => {
                    let local = locals
                        .get_mut(*k as usize)
                        .ok_or(CompileError::UnknownIndex {
                            kind: "local",
                            index: *k,
                        })?;
                    if i.opcode != 0x20 {
                        *local = pop(&mut stack)?;
                    }
                    if i.opcode != 0x21 {
                        stack.push(*local);
                    }
                    Ok(())
                }
                (0x41, Immediate::Bits32(x)) => {
                    stack.push(WasmVal::I32(*x));
                    Ok(())
                }
                (0x42, Immediate::Bits64(x)) => {
                    stack.push(WasmVal::I64(*x));
                    Ok(())
                }
                (0x43, Immediate::Bits32(x)) => {
                    stack.push(WasmVal::F32Bits(*x));
                    Ok(())
                }
                (0x44, Immediate::Bits64(x)) => {
                    stack.push(WasmVal::F64Bits(*x));
                    Ok(())
                }
                (op @ 0x28..=0x35, Immediate::Mem(arg)) => {
                    let base = i32val(pop(&mut stack)?)?;
                    let mut bytes = [0u8; 8];
                    memory
                        .read(base, arg.offset, &mut bytes[..width(op)])
                        .map(|()| stack.push(loaded(op, bytes)))
                }
                (op @ 0x36..=0x3e, Immediate::Mem(arg)) => {
                    let val = bits(pop(&mut stack)?)?.to_le_bytes();
                    let base = i32val(pop(&mut stack)?)?;
                    memory.write(base, arg.offset, &val[..width(op)])
                }
                (0x3f, Immediate::Index(0)) => {
                    stack.push(WasmVal::I32(memory.size()));
                    Ok(())
                }
                (0x40, Immediate::Index(0)) => {
                    let delta = i32val(pop(&mut stack)?)?;
                    stack.push(WasmVal::I32(memory.grow(delta)));
                    Ok(())
                }
                (0xfc, _) => {
                    let n = i32val(pop(&mut stack)?)?;
                    let operand = i32val(pop(&mut stack)?)?;
                    let dest = i32val(pop(&mut stack)?)?;
                    if i.subopcode == Some(10) {
                        memory.copy(dest, operand, n)
                    } else {
                        memory.fill(dest, operand as u8, n)
                    }
                }
                _ => return Err(invalid("unexpected validated instruction")),
            };
            if let Err(reason) = effect {
                return Ok(ExecutionOutcome::Trapped {
                    reason,
                    remaining_fuel: fuel,
                });
            }
        }
        Ok(ExecutionOutcome::Values {
            results: stack,
            remaining_fuel: fuel,
        })
    }
}
