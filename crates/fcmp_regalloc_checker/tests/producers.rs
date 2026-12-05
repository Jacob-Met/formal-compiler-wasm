#[path = "support/physical.rs"]
mod physical;
mod support;
use fcmp_abi::TargetIsa;
use fcmp_mach_ir::{Location, MachFunc};
use fcmp_regalloc_checker::Plan;
#[test]
fn real_producer_spills_and_concrete_execution() {
    let bytes = support::module();
    for target in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let fs = fcmp_mach_ir::from_wasm(&bytes, target).unwrap();
        for irc in [false, true] {
            let plans: Vec<_> = fs.iter().map(|f| producer_plan(f, irc)).collect();
            let mut rejected = false;
            'search: for (b, block) in plans[5].blocks.iter().enumerate() {
                for (i, step) in block.steps.iter().enumerate() {
                    for (after, moves) in [(false, &step.before), (true, &step.after)] {
                        for (j, m) in moves.iter().enumerate() {
                            if matches!(m.to, Location::Stack(_)) {
                                let mut wrong = plans[5].clone();
                                let step = &mut wrong.blocks[b].steps[i];
                                if after {
                                    step.after.remove(j);
                                } else {
                                    step.before.remove(j);
                                }
                                if fcmp_regalloc_checker::verify(&fs[5], &wrong).is_err() {
                                    rejected = true;
                                    break 'search;
                                }
                            }
                        }
                    }
                }
            }
            assert!(
                rejected,
                "{target:?} producer IRC={irc} must contain a necessary physical spill"
            );
            physical::compare(&bytes, target, &fs, &plans);
        }
    }
}
macro_rules! checker_view {
    ($producer:ident, $allocation:expr) => {{
        let a = $allocation;
        let copies = |edits: Vec<$producer::Copy>| -> Vec<fcmp_regalloc_checker::Copy> {
            edits
                .into_iter()
                .map(|m| fcmp_regalloc_checker::Copy {
                    from: m.from,
                    to: m.to,
                    ty: m.ty,
                })
                .collect()
        };
        Plan {
            slots: a
                .slots
                .into_iter()
                .map(|s| fcmp_regalloc_checker::Slot {
                    offset: s.offset,
                    size: s.size,
                })
                .collect(),
            zero_locals: a.zero_locals,
            prologue: copies(a.prologue),
            blocks: a
                .blocks
                .into_iter()
                .map(|b| fcmp_regalloc_checker::Block {
                    parameters: b.parameters,
                    selector: b.selector,
                    exit_moves: copies(b.exit_moves),
                    edges: b.edges.into_iter().map(copies).collect(),
                    steps: b
                        .steps
                        .into_iter()
                        .map(|s| fcmp_regalloc_checker::Step {
                            before: copies(s.before),
                            operands: s.operands,
                            after: copies(s.after),
                        })
                        .collect(),
                })
                .collect(),
        }
    }};
}
fn producer_plan(f: &MachFunc, irc: bool) -> Plan {
    if irc {
        checker_view!(fcmp_irc_regalloc, fcmp_irc_regalloc::allocate(f).unwrap())
    } else {
        checker_view!(fcmp_linear_scan, fcmp_linear_scan::allocate(f).unwrap())
    }
}
