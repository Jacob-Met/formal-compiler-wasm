//! Form selects from short diamonds in validated, source-metered Wasm SSA.
//! The production interpreter charges one unit per step in this pure subset.
//! Equal arm budgets and enough source slots for the speculative work are
//! therefore necessary, even if the two paths return equal values.
#![forbid(unsafe_code)]
mod proof;
use fcmp_abi::{CompileError, ValType};
use fcmp_instr_scalar::{Immediate, Instruction};
use fcmp_ir_interp::{Block, Edge, FuncIr, Opcode, Operation, Program, Step, Terminator};
use fcmp_tv_smt_checker::Limits;
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, CompileError>;

#[derive(Default, Debug)]
pub struct Stats {
    pub diamonds: usize,
    pub converted: usize,
    pub removed_blocks: usize,
    pub selects: usize,
    pub unproved: usize,
}

pub fn compile(bytes: &[u8]) -> Result<(Program<'_>, Stats)> {
    compile_with_limits(bytes, Limits::default())
}
pub fn compile_with_limits(bytes: &[u8], limits: Limits) -> Result<(Program<'_>, Stats)> {
    let mut program = Program::compile(bytes)?;
    let mut stats = Stats::default();
    let mut functions = Vec::new();
    for function in fcmp_ssa_ir::from_wasm(bytes)? {
        let mut ir = fcmp_ssa_ir::verify(&function)?.lower();
        convert(&mut ir, limits, &mut stats)?;
        functions.push(ir);
    }
    program.functions = functions;
    Ok((program, stats))
}

// Only deterministic total operations on initialized Wasm values. No memory,
// global access, calls, integer division/remainder or trapping float truncation.
fn total(op: &Operation) -> bool {
    matches!(&op.opcode, Opcode::Scalar(s) if matches!(s.opcode,
        0x1b | 0x1c | 0x41..=0x6c | 0x71..=0x7e |
        0x83..=0xa7 | 0xac | 0xad | 0xb2..=0xc4) || (s.opcode == 0xfc && matches!(s.subopcode,Some(0..=7))))
}

fn bindings(block: &Block, incoming: &Edge) -> BTreeMap<usize, usize> {
    block
        .parameters
        .iter()
        .copied()
        .zip(incoming.arguments.iter().copied())
        .collect()
}
fn resolve(bindings: &BTreeMap<usize, usize>, v: usize) -> usize {
    bindings.get(&v).copied().unwrap_or(v)
}
struct Candidate {
    reused_header_slots: usize,
    appended: Vec<Step>,
    edge: Edge,
    types: Vec<ValType>,
}

fn plan(
    f: &FuncIr,
    head: usize,
    condition: usize,
    arms: [&Edge; 2],
    exits: [&Edge; 2],
) -> Option<Candidate> {
    let slots = f.blocks[arms[0].target].steps.len();
    if slots != f.blocks[arms[1].target].steps.len() {
        return None;
    }
    let mut ops = Vec::new();
    let mut outputs = [Vec::new(), Vec::new()];
    for i in 0..2 {
        let arm = &f.blocks[arms[i].target];
        let map = bindings(arm, arms[i]);
        for source in arm.steps.iter().filter_map(|s| s.op.as_ref()) {
            if !total(source) || ops.len() >= 4 {
                return None;
            }
            let mut op = source.clone();
            for v in &mut op.inputs {
                *v = resolve(&map, *v);
            }
            ops.push(op);
        }
        outputs[i] = exits[i]
            .arguments
            .iter()
            .map(|&v| resolve(&map, v))
            .collect();
    }
    let mut arguments = Vec::new();
    let mut types = Vec::new();
    for (&yes, &no) in outputs[0].iter().zip(&outputs[1]) {
        if yes == no {
            arguments.push(yes);
            continue;
        }
        let ty = f.value_types[yes];
        proof::width(ty)?;
        let dst = f.value_types.len() + types.len();
        types.push(ty);
        ops.push(Operation {
            opcode: Opcode::Scalar(Instruction {
                opcode: 0x1b,
                subopcode: None,
                immediate: Immediate::None,
            }),
            inputs: vec![yes, no, condition],
            outputs: vec![dst],
        });
        arguments.push(dst);
    }
    // The condition and all incoming values already dominate the header's
    // trailing alias/control slots. Reuse these if neither arm alone has
    // enough metered slots, without crossing a prior operation or effect.
    let reused_header_slots = ops.len().saturating_sub(slots);
    let header = &f.blocks[head].steps;
    let split = header.len().checked_sub(reused_header_slots)?;
    if header[split..].iter().any(|s| s.op.is_some()) {
        return None;
    }
    let mut ops = ops.into_iter();
    let appended = header[split..]
        .iter()
        .chain(&f.blocks[arms[0].target].steps)
        .map(|s| Step {
            offset: s.offset,
            op: ops.next(),
        })
        .collect();
    Some(Candidate {
        reused_header_slots,
        appended,
        types,
        edge: Edge {
            target: exits[0].target,
            arguments,
        },
    })
}

fn convert(f: &mut FuncIr, limits: Limits, stats: &mut Stats) -> Result<()> {
    let mut indegree = vec![0; f.blocks.len()];
    for b in &f.blocks {
        for edge in b.terminator.edges() {
            indegree[edge.target] += 1;
        }
    }
    let mut dead = vec![false; f.blocks.len()];
    for head in 0..f.blocks.len() {
        if dead[head] {
            continue;
        }
        let Terminator::If {
            condition,
            taken,
            otherwise,
        } = &f.blocks[head].terminator
        else {
            continue;
        };
        let (yes, no) = (taken.target, otherwise.target);
        if yes == no
            || [yes, no]
                .iter()
                .any(|&b| b == head || b == f.entry || dead[b] || indegree[b] != 1)
        {
            continue;
        }
        let (Terminator::Jump(y), Terminator::Jump(n)) =
            (&f.blocks[yes].terminator, &f.blocks[no].terminator)
        else {
            continue;
        };
        if y.target != n.target || [head, yes, no].contains(&y.target) {
            continue;
        }
        stats.diamonds += 1;
        let arms = [taken, otherwise];
        let exits = [y, n];
        let Some(p) = plan(f, head, *condition, arms, exits) else {
            continue;
        };
        if !proof::equivalent(f, *condition, arms, exits, &p, limits)? {
            stats.unproved += 1;
            continue;
        }
        stats.converted += 1;
        stats.removed_blocks += 2;
        stats.selects += p.types.len();
        indegree[p.edge.target] -= 1;
        f.value_types.extend(p.types);
        let header = &mut f.blocks[head].steps;
        header.truncate(header.len() - p.reused_header_slots);
        header.extend(p.appended);
        f.blocks[head].terminator = Terminator::Jump(p.edge);
        dead[yes] = true;
        dead[no] = true;
    }
    if dead.contains(&true) {
        let mut kept = 0;
        let ids: Vec<_> = dead
            .iter()
            .map(|&d| {
                let id = kept;
                kept += usize::from(!d);
                id
            })
            .collect();
        let mut it = dead.iter();
        f.blocks
            .retain(|_| !*it.next().expect("one mask entry per block"));
        f.entry = ids[f.entry];
        for b in &mut f.blocks {
            let remap = |e: &mut Edge| e.target = ids[e.target];
            match &mut b.terminator {
                Terminator::Jump(e) => remap(e),
                Terminator::If {
                    taken, otherwise, ..
                } => {
                    remap(taken);
                    remap(otherwise);
                }
                Terminator::Table { arms, default, .. } => {
                    for e in arms {
                        remap(e);
                    }
                    remap(default);
                }
                _ => {}
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forged_polarity_and_fuel_are_rejected_by_the_checker() {
        let body = [
            0, 0x20, 0, 0x04, 0x7f, 0x20, 1, 0x20, 2, 0x6a, 0x05, 0x20, 1, 0x20, 2, 0x6b, 0x0b,
            0x0b,
        ];
        let mut bytes = b"\0asm\x01\0\0\0".to_vec();
        bytes.extend([1, 8, 1, 0x60, 3, 0x7f, 0x7f, 0x7f, 1, 0x7f, 3, 2, 1, 0]);
        bytes.extend([10, body.len() as u8 + 2, 1, body.len() as u8]);
        bytes.extend(body);
        let fs = fcmp_ssa_ir::from_wasm(&bytes).unwrap();
        let f = fcmp_ssa_ir::verify(&fs[0]).unwrap().lower();
        let (h, condition, t, n) = f
            .blocks
            .iter()
            .enumerate()
            .find_map(|(i, b)| match &b.terminator {
                Terminator::If {
                    condition,
                    taken,
                    otherwise,
                } => Some((i, *condition, taken, otherwise)),
                _ => None,
            })
            .unwrap();
        let [y, z] = [t, n].map(|e| match &f.blocks[e.target].terminator {
            Terminator::Jump(x) => x,
            _ => panic!("expected join"),
        });
        let mut p = plan(&f, h, condition, [t, n], [y, z]).unwrap();
        let check = |p: &Candidate| {
            proof::equivalent(&f, condition, [t, n], [y, z], p, Limits::default()).unwrap()
        };
        assert!(check(&p));
        let at = p
            .appended
            .iter()
            .position(|s| {
                s.op.as_ref()
                    .is_some_and(|op| matches!(&op.opcode,Opcode::Scalar(v) if v.opcode==0x1b))
            })
            .unwrap();
        p.appended[at].op.as_mut().unwrap().inputs.swap(0, 1);
        assert!(!check(&p));
        p.appended[at].op.as_mut().unwrap().inputs.swap(0, 1);
        p.appended.push(Step {
            offset: 0,
            op: None,
        });
        assert!(!check(&p));
    }
}
