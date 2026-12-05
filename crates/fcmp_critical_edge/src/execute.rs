use super::*;
use std::collections::HashMap;

fn get(values: &HashMap<Value, WasmVal>, v: Value) -> Result<WasmVal> {
    values
        .get(&v)
        .copied()
        .ok_or_else(|| bad("missing live SSA value"))
}
fn integer(values: &HashMap<Value, WasmVal>, v: Value) -> Result<u32> {
    match get(values, v)? {
        WasmVal::I32(i) => Ok(i),
        _ => Err(bad("expected i32 SSA operand")),
    }
}
fn address(base: u32, offset: u32) -> Option<std::ops::Range<usize>> {
    let n = usize::try_from(u64::from(base) + u64::from(offset)).ok()?;
    Some(n..n.checked_add(4)?)
}
impl Function {
    /// Run the SSA graph, charging each source block before its effects.
    /// The memory slice is shared across jumps and retains writes before a trap.
    pub fn execute(
        &self,
        args: &[WasmVal],
        memory: &mut [u8],
        mut fuel: u64,
    ) -> Result<ExecutionOutcome> {
        self.validate()?;
        if args
            .iter()
            .map(WasmVal::val_type)
            .ne(self.signature.params.iter().copied())
        {
            return Err(bad("runtime argument types"));
        }
        let mut values = HashMap::new();
        let mut incoming = args.to_vec();
        let mut b = self.entry;
        loop {
            let block = &self.blocks[b];
            if fuel < block.fuel {
                return Ok(ExecutionOutcome::Trapped {
                    reason: TrapReason::FuelExhausted,
                    remaining_fuel: 0,
                });
            }
            fuel -= block.fuel;
            let trap = |reason| {
                Ok(ExecutionOutcome::Trapped {
                    reason,
                    remaining_fuel: fuel,
                })
            };
            for (p, v) in block.params.iter().zip(incoming.drain(..)) {
                values.insert(p.id, v);
            }
            for op in &block.operations {
                let input = |i| integer(&values, op.inputs[i]);
                let value = match op.opcode {
                    Opcode::Const(v) => Some(v),
                    Opcode::Eqz => Some(WasmVal::I32((input(0)? == 0) as u32)),
                    Opcode::Load32(off) => {
                        let Some(bytes) = address(input(0)?, off).and_then(|r| memory.get(r))
                        else {
                            return trap(TrapReason::OutOfBoundsMemoryAccess);
                        };
                        Some(WasmVal::I32(u32::from_le_bytes(
                            bytes.try_into().map_err(|_| bad("invalid word width"))?,
                        )))
                    }
                    Opcode::Store32(off) => {
                        let addr = input(0)?;
                        let word = input(1)?;
                        let Some(bytes) = address(addr, off).and_then(|r| memory.get_mut(r)) else {
                            return trap(TrapReason::OutOfBoundsMemoryAccess);
                        };
                        bytes.copy_from_slice(&word.to_le_bytes());
                        None
                    }
                    k => {
                        let a = input(0)?;
                        let c = input(1)?;
                        let word = match k {
                            Opcode::Add => a.wrapping_add(c),
                            Opcode::Sub => a.wrapping_sub(c),
                            Opcode::Mul => a.wrapping_mul(c),
                            Opcode::Eq => (a == c) as u32,
                            Opcode::LtS => ((a as i32) < (c as i32)) as u32,
                            Opcode::DivS => {
                                if c == 0 {
                                    return trap(TrapReason::IntegerDivideByZero);
                                }
                                let Some(d) = (a as i32).checked_div(c as i32) else {
                                    return trap(TrapReason::IntegerConversionOverflow);
                                };
                                d as u32
                            }
                            _ => return Err(bad("bad integer operation")),
                        };
                        Some(WasmVal::I32(word))
                    }
                };
                if let (Some(out), Some(v)) = (op.result, value) {
                    values.insert(out.id, v);
                }
            }
            let e = match &block.term {
                Term::Trap(reason) => return trap(*reason),
                Term::Return(xs) => {
                    return Ok(ExecutionOutcome::Values {
                        results: xs.iter().map(|&v| get(&values, v)).collect::<Result<_>>()?,
                        remaining_fuel: fuel,
                    })
                }
                Term::Goto(e) => e,
                Term::If { condition, yes, no } => {
                    if integer(&values, *condition)? != 0 {
                        yes
                    } else {
                        no
                    }
                }
                Term::Table {
                    index,
                    arms,
                    default,
                } => arms
                    .get(integer(&values, *index)? as usize)
                    .unwrap_or(default),
            };
            // Snapshot all sources before the successor rebinds its parameters.
            for &v in &e.args {
                incoming.push(get(&values, v)?);
            }
            b = e.target;
        }
    }
}
