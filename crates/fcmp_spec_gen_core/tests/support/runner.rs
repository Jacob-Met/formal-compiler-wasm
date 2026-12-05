//! Conformance adapter for the first-party backends on this workspace revision.
//! Branch targets, carried types and frame identities come from the production
//! ControlPlan. There is no separate full-module control interpreter on this revision.
use fcmp_ctrl_validator::{ControlPlan, Transfer};
use fcmp_global_init_valid::{validate_module as initializer, Store};
use fcmp_instr_scalar::{decode_one, Immediate, Instruction};
use fcmp_instr_simd128::CompiledBlock;
use fcmp_interp_alu::{evaluate, AluError, ScalarFunction};
use fcmp_interp_mem::{LinearMemory, MemoryFunction};
use fcmp_spec_gen_core::*;
type R<T> = Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
pub enum Runner {
    Scalar(ScalarFunction),
    Memory(MemoryFunction, Vec<u8>),
    Simd(CompiledBlock),
    Control(Vec<Instruction>, ControlPlan),
}
impl Runner {
    pub fn compile(bytes: &[u8]) -> R<Self> {
        let m = fcmp_module_sections::parse_module(bytes)?;
        let b = m
            .bodies()
            .first()
            .and_then(|b| b.strip_prefix(&[0]))
            .ok_or_else(|| bad("expected one exported control without extra locals"))?;
        let sig = m
            .types()
            .get(
                *m.function_types()
                    .first()
                    .ok_or_else(|| bad("missing function"))? as usize,
            )
            .ok_or_else(|| bad("missing signature"))?
            .clone();
        if b.starts_with(&[0xfd]) {
            return Ok(Self::Simd(CompiledBlock::compile(
                b.strip_suffix(&[11])
                    .ok_or_else(|| bad("missing final end"))?,
                sig,
                false,
            )?));
        }
        let mut code = vec![];
        let mut rest = b;
        while !rest.is_empty() {
            let (ins, n) = decode_one(rest)?;
            code.push(ins);
            rest = &rest[n..];
        }
        if code.iter().any(|i| matches!(i.opcode, 0x02..=0x04)) {
            let p = fcmp_ctrl_validator::validate_module(bytes)?
                .into_iter()
                .next()
                .ok_or_else(|| bad("missing branch plan"))?;
            return Ok(Self::Control(code, p.control));
        }
        if m.exports()
            .iter()
            .any(|x| x.kind == 2 && x.name == "memory")
        {
            let plan = initializer(bytes)?;
            let mut s = Store::default();
            let inst = plan
                .instantiate(
                    &mut s,
                    |_| None,
                    0,
                    |_, _, _, fuel| ExecutionOutcome::Trapped {
                        reason: TrapReason::UnreachableExecuted,
                        remaining_fuel: fuel,
                    },
                )?
                .instance
                .ok_or_else(|| bad("initialization trapped"))?;
            let mem = inst.export("memory").ok_or_else(|| bad("missing memory"))?;
            let initial = (0..65536)
                .map(|i| s.memory_byte(mem, i))
                .collect::<R<Vec<u8>>>()?;
            return Ok(Self::Memory(MemoryFunction::compile(b, sig)?, initial));
        }
        Ok(Self::Scalar(ScalarFunction::compile(b, sig)?))
    }
    pub fn invoke(&self, args: &[WasmVal], fuel: u64) -> R<Observation> {
        let mut hash = fcmp_abi::fnv1a64(&[]);
        let outcome = match self {
            Self::Scalar(f) => f.execute(args, fuel)?,
            Self::Memory(f, initial) => {
                let mut mem = LinearMemory::new(1, Some(1))?;
                mem.write(0, 0, initial)
                    .map_err(|_| bad("invalid memory image"))?;
                let out = f.execute(&mut mem, args, fuel)?;
                hash = mem.fnv1a64();
                out
            }
            Self::Simd(f) => match f.execute(args, &mut [], fuel)? {
                ExecutionOutcome::Values {
                    remaining_fuel: 0, ..
                } => ExecutionOutcome::Trapped {
                    reason: TrapReason::FuelExhausted,
                    remaining_fuel: 0,
                },
                ExecutionOutcome::Values {
                    results,
                    remaining_fuel,
                } => ExecutionOutcome::Values {
                    results,
                    remaining_fuel: remaining_fuel - 1,
                },
                t => t,
            },
            Self::Control(code, plan) => control(code, plan, args, fuel)?,
        };
        Ok(Observation {
            outcome,
            memory_fnv1a64: hash,
        })
    }
}
fn i32_top(stack: &mut Vec<WasmVal>) -> R<u32> {
    match stack.pop() {
        Some(WasmVal::I32(v)) => Ok(v),
        _ => Err(bad("wrong branch operand")),
    }
}
fn control(
    code: &[Instruction],
    plan: &ControlPlan,
    args: &[WasmVal],
    mut fuel: u64,
) -> R<ExecutionOutcome> {
    let mut stack: Vec<WasmVal> = vec![];
    let mut locals = args.to_vec();
    let mut frames = vec![(0usize, 0usize)];
    let mut pc = 0;
    while let Some(ins) = code.get(pc) {
        if fuel == 0 {
            return Ok(ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                remaining_fuel: 0,
            });
        }
        fuel -= 1;
        let mut selector = 0u32;
        match (ins.opcode, &ins.immediate) {
            (0x02..=0x04, Immediate::Block(_)) => {
                if ins.opcode == 4 {
                    selector = i32_top(&mut stack)?;
                }
                let (id, frame) = plan
                    .frames()
                    .iter()
                    .enumerate()
                    .find(|(id, f)| *id != 0 && f.body_pc == pc + 1)
                    .ok_or_else(|| bad("unmapped frame"))?;
                frames.push((
                    id,
                    stack
                        .len()
                        .checked_sub(frame.start_types().len())
                        .ok_or_else(|| bad("frame floor"))?,
                ));
            }
            (0x0d, _) | (0x0e, _) => selector = i32_top(&mut stack)?,
            (0x05, _) | (0x0c, _) => {}
            (0x0b, _) => {
                frames.pop().ok_or_else(|| bad("end without frame"))?;
            }
            (0x20, Immediate::Index(i)) => {
                stack.push(*locals.get(*i as usize).ok_or_else(|| bad("local.get"))?)
            }
            (0x21 | 0x22, Immediate::Index(i)) => {
                let v = *stack.last().ok_or_else(|| bad("local.set"))?;
                *locals
                    .get_mut(*i as usize)
                    .ok_or_else(|| bad("local index"))? = v;
                if ins.opcode == 0x21 {
                    stack.pop();
                }
            }
            (0x41, Immediate::Bits32(v)) => stack.push(WasmVal::I32(*v)),
            (0x42, Immediate::Bits64(v)) => stack.push(WasmVal::I64(*v)),
            (0x45..=0xc4, _) => match evaluate(ins, &mut stack) {
                Ok(()) => {}
                Err(AluError::Compile(e)) => return Err(e),
                Err(AluError::Trap(reason)) => {
                    return Ok(ExecutionOutcome::Trapped {
                        reason,
                        remaining_fuel: fuel,
                    })
                }
            },
            _ => return Err(bad("operation outside generated control grammar")),
        }
        let dest = plan.destination(pc, selector)?;
        if matches!(dest.transfer, Transfer::LoopBack | Transfer::Exit) {
            let id = dest.frame.ok_or_else(|| bad("missing branch target"))?;
            let i = frames
                .iter()
                .rposition(|(index, _)| *index == id)
                .ok_or_else(|| bad("inactive branch target"))?;
            let n = stack
                .len()
                .checked_sub(dest.carried.len())
                .ok_or_else(|| bad("branch arguments"))?;
            let carried = stack.split_off(n);
            stack.truncate(frames[i].1);
            stack.extend(carried);
            frames.truncate(i + usize::from(dest.transfer == Transfer::LoopBack));
        }
        pc = dest.pc;
    }
    Ok(ExecutionOutcome::Values {
        results: stack,
        remaining_fuel: fuel,
    })
}
