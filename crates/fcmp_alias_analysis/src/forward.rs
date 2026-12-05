use super::*;
use fcmp_ssa_ir::{verify, JumpTarget, Terminator};

/// Cache only a scalar load which has already completed on this dynamic path.
/// This preserves both the first bounds trap and the original fuel exhaustion
/// point. Disjoint stores leave the cached bytes intact; all unknown writes kill.
pub(super) fn optimize(analysis: &Analysis) -> Result<(Function, usize), CompileError> {
    optimize_with(analysis, classify)
}
fn optimize_with(
    analysis: &Analysis,
    compare: impl Fn(Access, Access) -> Alias,
) -> Result<(Function, usize), CompileError> {
    let mut f = analysis.function.clone();
    let mut replacements = BTreeMap::<ValueId, ValueId>::new();
    for block in &mut f.blocks {
        // Never reuse a dynamic address from a different visit to a loop header.
        let mut cache = BTreeMap::<(Access, u8), ValueId>::new();
        for inst in &mut block.instructions {
            let op = analysis
                .ops
                .get(&inst.id)
                .ok_or_else(|| bad("missing memory effect"))?;
            match op.effect {
                MemoryEffect::Store(write) => {
                    cache.retain(|(read, _), _| compare(*read, write) == Alias::NoAlias)
                }
                MemoryEffect::OtherWrite => cache.clear(),
                MemoryEffect::Load(read) => {
                    if let Some(code) = op.scalar_load {
                        let [(result, _)] = inst.results.as_slice() else {
                            return Err(bad("scalar load result arity"));
                        };
                        // Fixed reads always have a known base, offset and width.
                        // The key adds the load opcode to exact descriptor equality.
                        if let Some(prior) = cache.get(&(read, code)) {
                            replacements.insert(*result, *prior);
                            inst.operation = None;
                            inst.args.clear();
                            inst.results.clear();
                        } else {
                            cache.insert((read, code), *result);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let rewrite = |v: &mut ValueId| {
        if let Some(new) = replacements.get(v) {
            *v = *new
        }
    };
    let edge = |e: &mut JumpTarget| e.args.iter_mut().for_each(rewrite);
    for block in &mut f.blocks {
        for inst in &mut block.instructions {
            inst.args.iter_mut().for_each(rewrite)
        }
        match &mut block.terminator {
            Terminator::Trap => {}
            Terminator::Jump(e) => edge(e),
            Terminator::If {
                condition,
                taken,
                otherwise,
            } => {
                rewrite(condition);
                edge(taken);
                edge(otherwise)
            }
            Terminator::Table {
                selector,
                arms,
                default,
            } => {
                rewrite(selector);
                arms.iter_mut().for_each(edge);
                edge(default)
            }
            Terminator::Return(args) => args.iter_mut().for_each(rewrite),
        }
    }
    verify(&f)?;
    Ok((f, replacements.len()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fcmp_abi::{ExecutionOutcome, WasmVal};
    use fcmp_ir_interp::Program;
    #[test]
    fn mistaking_different_offsets_for_disjoint_changes_result_and_memory() {
        // read32(p), store8(p+1,19), read32(p), store32(8,result), return result
        let bytes=b"\0asm\x01\0\0\0\x01\x06\x01\x60\x01\x7f\x01\x7f\x03\x02\x01\0\x05\x03\x01\0\x01\x0a\x21\x01\x1f\x01\x01\x7f\x20\0\x28\x02\0\x1a\x20\0\x41\x13\x3a\0\x01\x20\0\x28\x02\0\x22\x01\x41\x08\x20\x01\x36\x02\0\x0b";
        let a = analyze(bytes).unwrap().remove(0);
        let (correct, reused) = optimize(&a).unwrap();
        assert_eq!(reused, 0);
        let (mutant, reused) = optimize_with(&a, |a, b| {
            if a.base == b.base && a.offset != b.offset {
                Alias::NoAlias
            } else {
                classify(a, b)
            }
        })
        .unwrap();
        assert_eq!(reused, 1);
        let exec = |f: &Function| {
            let mut p = Program::compile(bytes).unwrap();
            p.functions[0] = verify(f).unwrap().lower();
            let (mut state, _) = p.instantiate(100).unwrap();
            let s = state.as_mut().unwrap();
            let outcome = p.invoke(s, 0, &[WasmVal::I32(0)], 100).unwrap();
            (outcome, s.memory.as_ref().unwrap().fnv1a64())
        };
        let original = exec(a.function());
        assert_eq!(original, exec(&correct));
        let wrong = exec(&mutant);
        assert_ne!(original.0, wrong.0);
        assert_ne!(original.1, wrong.1);
        assert!(
            matches!(original.0,ExecutionOutcome::Values{ref results,..}if results==&[WasmVal::I32(19<<8)])
        );
        eprintln!(
            "byte-overlap mutant: {:?} -> {:?}; memory {:016x} -> {:016x}",
            original.0, wrong.0, original.1, wrong.1
        );
    }
}
