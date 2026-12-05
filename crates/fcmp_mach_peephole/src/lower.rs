use super::*;
use fcmp_instr_scalar::Immediate;
use fcmp_ssa_ir::{self as s, Opcode, Terminator, ValueId};
use std::collections::BTreeMap;
struct Block {
    params: Vec<Reg>,
    code: Vec<Op>,
    term: Terminator,
}
pub struct Function {
    isa: TargetIsa,
    blocks: Vec<Block>,
    entry: usize,
    ids: BTreeMap<ValueId, Reg>,
    args: Vec<(Reg, ValType)>,
    results: Vec<ValType>,
    registers: usize,
}
fn integer(t: ValType) -> Result<Width> {
    match t {
        ValType::I32 => Ok(Width::W32),
        ValType::I64 => Ok(Width::W64),
        _ => Err(bad("integer backend: unsupported Wasm type")),
    }
}
/// Validate the complete module first. The selected backend accepts integer
/// constants, subtraction, eqz, unsigned i32 extension, full-width memory32
/// loads/stores and validated SSA control flow. Calls and other opcodes return
/// a compilation error. Linear memory is supplied by the embedding instance.
pub fn compile(
    bytes: &[u8],
    function_index: u32,
    isa: TargetIsa,
    optimized: bool,
) -> Result<Function> {
    let functions = s::from_wasm(bytes)?;
    let f = functions
        .iter()
        .find(|f| f.function_index == function_index)
        .ok_or(CompileError::UnknownIndex {
            kind: "defined function",
            index: function_index,
        })?;
    s::verify(f)?;
    let mut ids = BTreeMap::new();
    for &(v, t) in f
        .arguments
        .iter()
        .chain(&f.zeros)
        .chain(f.blocks.iter().flat_map(|b| {
            b.params
                .iter()
                .chain(b.instructions.iter().flat_map(|i| i.results.iter()))
        }))
    {
        integer(t)?;
        let r = ids.len();
        ids.insert(v, r);
    }
    let reg = |v: &ValueId| {
        ids.get(v)
            .copied()
            .ok_or_else(|| bad("undefined machine input"))
    };
    let args = f
        .arguments
        .iter()
        .map(|(v, t)| Ok((reg(v)?, *t)))
        .collect::<Result<_>>()?;
    let mut blocks = Vec::with_capacity(f.blocks.len());
    for b in &f.blocks {
        let mut code = vec![];
        let mut pure = vec![];
        let mut pending = 0u64;
        // Only pure nontrapping runs may share a debit; no memory event or branch
        // crosses it. Aliased local source steps still cost one unit each.
        fn flush(code: &mut Vec<Op>, buf: &mut Vec<Op>, cost: &mut u64) {
            if *cost > 0 {
                code.push(Op::Fuel(*cost));
                *cost = 0;
            }
            code.append(buf);
        }
        for i in &b.instructions {
            let Some(index) = i.operation else {
                pending += 1;
                continue;
            };
            let o = f.operation(index).ok_or_else(|| bad("unknown operation"))?;
            let Opcode::Scalar(inst) = o.opcode() else {
                return Err(bad("unsupported SIMD machine lowering"));
            };
            let arg = |n: usize| reg(i.args.get(n).ok_or_else(|| bad("missing operand"))?);
            let dst = || reg(&i.results.first().ok_or_else(|| bad("missing result"))?.0);
            match (inst.opcode, &inst.immediate) {
                (0x41, Immediate::Bits32(v)) => {
                    pure.push(Op::Imm(Width::W32, dst()?, u64::from(*v)))
                }
                (0x42, Immediate::Bits64(v)) => pure.push(Op::Imm(Width::W64, dst()?, *v)),
                (0x6b | 0x7d, _) => {
                    let w = integer(o.signature().params[0])?;
                    let d = dst()?;
                    pure.push(Op::Mov(w, d, arg(0)?));
                    pure.push(Op::Sub(w, d, arg(1)?));
                }
                (0x45 | 0x50, _) => {
                    pure.push(Op::CmpZero(integer(o.signature().params[0])?, arg(0)?));
                    pure.push(Op::Set(dst()?, Flag::Z));
                }
                (0xad, _) => {
                    let d = dst()?;
                    pure.push(Op::Mov(Width::W64, d, arg(0)?));
                    pure.push(Op::ZeroExtend(d, d));
                }
                (0x28 | 0x29 | 0x36 | 0x37, Immediate::Mem(m)) if m.mem_idx == 0 => {
                    if !pure.is_empty() {
                        flush(&mut code, &mut pure, &mut pending);
                    }
                    let load = inst.opcode < 0x36;
                    let w = if matches!(inst.opcode, 0x28 | 0x36) {
                        Width::W32
                    } else {
                        Width::W64
                    };
                    code.push(Op::Mem(Access {
                        kind: if load {
                            Transfer::Load
                        } else {
                            Transfer::Store
                        },
                        width: w,
                        base: arg(0)?,
                        reg: if load { dst()? } else { arg(1)? },
                        offset: i64::from(m.offset),
                        fuel: pending + 1,
                    }));
                    pending = 0;
                    continue;
                }
                _ => return Err(bad("opcode unsupported by integer machine backend")),
            }
            pending += 1;
        }
        flush(&mut code, &mut pure, &mut pending);
        if optimized {
            code = opt::optimize(isa, &code, 0)?;
        }
        blocks.push(Block {
            params: b
                .params
                .iter()
                .map(|(v, _)| reg(v))
                .collect::<Result<_>>()?,
            term: b.terminator.clone(),
            code,
        });
    }
    Ok(Function {
        isa,
        entry: f.entry.0,
        registers: ids.len(),
        results: f.signature.results.clone(),
        ids,
        args,
        blocks,
    })
}
impl Function {
    pub fn blocks(&self) -> impl Iterator<Item = &[Op]> {
        self.blocks.iter().map(|b| b.code.as_slice())
    }
    pub fn invoke(
        &self,
        args: &[WasmVal],
        memory: &mut [u8],
        mut fuel: u64,
    ) -> Result<ExecutionOutcome> {
        if args.len() != self.args.len() {
            return Err(bad("argument count mismatch"));
        }
        let mut regs = vec![0; self.registers];
        for (&(r, t), &v) in self.args.iter().zip(args) {
            if v.val_type() != t {
                return Err(bad("argument type mismatch"));
            }
            regs[r] = match v {
                WasmVal::I32(x) => u64::from(x),
                WasmVal::I64(x) => x,
                _ => return Err(bad("noninteger argument")),
            };
        }
        let mut block = self.entry;
        loop {
            let b = self
                .blocks
                .get(block)
                .ok_or_else(|| bad("invalid machine edge"))?;
            // Wasm does not import architectural flags across SSA block boundaries.
            let mut flags = Flags::default();
            if let Err(reason) =
                run_block(self.isa, &b.code, &mut regs, &mut flags, memory, &mut fuel)?
            {
                return Ok(ExecutionOutcome::Trapped {
                    reason,
                    remaining_fuel: fuel,
                });
            }
            let value = |id: &ValueId| -> Result<u64> {
                self.ids
                    .get(id)
                    .and_then(|r| regs.get(*r))
                    .copied()
                    .ok_or_else(|| bad("undefined SSA register"))
            };
            let edge = match &b.term {
                Terminator::Return(ids) => {
                    let results = ids
                        .iter()
                        .zip(&self.results)
                        .map(|(v, t)| {
                            let x = value(v)?;
                            Ok(if *t == ValType::I32 {
                                WasmVal::I32(x as u32)
                            } else {
                                WasmVal::I64(x)
                            })
                        })
                        .collect::<Result<_>>()?;
                    return Ok(ExecutionOutcome::Values {
                        results,
                        remaining_fuel: fuel,
                    });
                }
                Terminator::Trap => {
                    return Ok(ExecutionOutcome::Trapped {
                        reason: TrapReason::UnreachableExecuted,
                        remaining_fuel: fuel,
                    })
                }
                Terminator::Jump(e) => e,
                Terminator::If {
                    condition,
                    taken,
                    otherwise,
                } => {
                    if value(condition)? as u32 != 0 {
                        taken
                    } else {
                        otherwise
                    }
                }
                Terminator::Table {
                    selector,
                    arms,
                    default,
                } => arms
                    .get(value(selector)? as u32 as usize)
                    .unwrap_or(default),
            };
            let values = edge.args.iter().map(value).collect::<Result<Vec<_>>>()?;
            block = edge.block.0;
            let targets = &self
                .blocks
                .get(block)
                .ok_or_else(|| bad("invalid destination"))?
                .params;
            if values.len() != targets.len() {
                return Err(bad("parallel copy arity mismatch"));
            }
            for (&r, v) in targets.iter().zip(values) {
                regs[r] = v;
            }
        }
    }
}
