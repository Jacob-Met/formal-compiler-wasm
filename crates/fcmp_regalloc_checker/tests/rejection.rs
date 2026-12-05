mod support;
use fcmp_abi::{TargetIsa, ValType};
use fcmp_mach_ir::{from_wasm, Location, MachFunc, MachTerm, Opcode, PReg, RegClass, Role};
use fcmp_regalloc_checker::{verify, verify_module};
use support::{module, schedule, schedule_with};
const ISAS: [TargetIsa; 2] = [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon];

fn op(f: &MachFunc, code: u8) -> (usize, usize) {
    f.blocks
        .iter()
        .enumerate()
        .find_map(|(b, bb)| {
            bb.insts.iter().position(|mi|
        matches!(mi.operation.and_then(|i|f.opcode(i)),Some(Opcode::Scalar(s)) if s.opcode==code)
    ).map(|i|(b,i))
        })
        .unwrap()
}
#[test]
fn rejects_simultaneous_register_conflict_and_silent_operand_swap() {
    let wasm = module();
    for isa in ISAS {
        let fs = from_wasm(&wasm, isa).unwrap();
        let f = &fs[2];
        let (b, i) = op(f, 0x6a);
        let valid = schedule(f, false);
        verify(f, &valid).unwrap();
        let mut p = valid.clone();
        let a = &mut p.blocks[b].steps[i].operands;
        a[1] = a[0];
        assert!(verify(f, &p).is_err());
        let mut p = valid;
        let a = &mut p.blocks[b].steps[i];
        let uses: Vec<_> = a
            .before
            .iter()
            .filter(|c| matches!(c.from, Location::Stack(_)))
            .collect();
        assert_eq!(uses.len(), 2);
        let first = uses[0].from;
        let second = uses[1].from;
        for m in &mut a.before {
            if m.from == first {
                m.from = second
            } else if m.from == second {
                m.from = first
            }
        }
        assert!(format!("{:?}", verify(f, &p).unwrap_err()).contains("unavailable"));
    }
}
#[test]
fn caller_saved_live_value_is_lost_at_real_call() {
    let wasm = module();
    for isa in ISAS {
        let fs = from_wasm(&wasm, isa).unwrap();
        let f = &fs[2];
        let (b, call) = op(f, 0x10);
        let (bb, add) = op(f, 0x6a);
        assert_eq!(b, bb);
        let result = f.blocks[b].insts[call]
            .operands
            .iter()
            .find(|o| o.role == Role::Def)
            .unwrap()
            .value;
        let live = f.blocks[b].insts[add]
            .operands
            .iter()
            .find(|o| o.role == Role::Use && o.value != result)
            .unwrap()
            .value;
        let location = |number| {
            Location::Reg(PReg {
                class: RegClass::Gpr,
                number,
            })
        };
        let good = if isa == TargetIsa::X86_64Avx2 { 12 } else { 19 };
        verify(f, &schedule_with(f, false, Some((live, location(good))))).unwrap();
        let p = schedule_with(f, false, Some((live, location(10))));
        let message = format!("{:?}", verify(f, &p).unwrap_err());
        assert!(message.contains("unavailable") || message.contains("copy reads unknown"));
    }
}
#[test]
fn partial_spill_overlap_invalidates_entire_old_value() {
    let wasm = module();
    for isa in ISAS {
        let fs = from_wasm(&wasm, isa).unwrap();
        let f = &fs[4];
        let mut p = schedule(f, false);
        verify(f, &p).unwrap();
        let spill = |ty| {
            p.prologue
                .iter()
                .find_map(|m| match m.to {
                    Location::Stack(id) if m.ty == ty => Some(id.0),
                    _ => None,
                })
                .unwrap()
        };
        let wide = spill(ValType::I64);
        let narrow = spill(ValType::I32);
        p.slots[narrow].offset = p.slots[wide].offset + 4;
        assert!(verify(f, &p).is_err());
        p.slots[narrow].offset = u32::MAX - 3;
        assert!(verify(f, &p).is_err());
    }
}
#[test]
fn one_wrong_loop_edge_copy_is_detected() {
    for isa in ISAS {
        let fs = from_wasm(&module(), isa).unwrap();
        let f = &fs[1];
        let p = schedule(f, false);
        verify(f, &p).unwrap();
        let mut killed = false;
        for (b, block) in f.blocks.iter().enumerate() {
            let MachTerm::Jump(e) = &block.term else {
                continue;
            };
            if e.target.0 > b {
                continue;
            }
            for (j, (&arg, &param)) in e.args.iter().zip(&f.blocks[e.target.0].params).enumerate() {
                if arg == param {
                    continue;
                }
                let mut mutant = p.clone();
                let dest = mutant.blocks[e.target.0].parameters[j];
                let moves = &mut mutant.blocks[b].edges[0];
                let k = moves.iter().rposition(|m| m.to == dest).unwrap();
                moves.remove(k);
                assert!(verify(f, &mutant).is_err());
                killed = true;
            }
        }
        assert!(
            killed,
            "fixture must visit a backedge with nonidentity copies"
        );
    }
}
#[test]
fn malformed_typed_module_and_bad_plan_return_errors() {
    for isa in ISAS {
        let bytes = module();
        let fs = from_wasm(&bytes, isa).unwrap();
        let plans: Vec<_> = fs.iter().map(|f| schedule(f, false)).collect();
        for trunc in [0, 3, 7, bytes.len() - 1] {
            assert!(verify_module(&bytes[..trunc], isa, &plans).is_err());
        }
        // Structurally complete i32-result function with an i64 result.
        let invalid = [
            0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 127, 3, 2, 1, 0, 10, 6, 1, 4, 0, 66, 1,
            11,
        ];
        assert!(verify_module(&invalid, isa, &plans[..1]).is_err());
        let mut short = plans.clone();
        short[0].blocks.clear();
        assert!(verify_module(&bytes, isa, &short).is_err());
    }
}

#[test]
fn loop_carried_cache_requires_refresh_on_every_incoming_edge() {
    use fcmp_mach_ir::StackSlotId;
    use fcmp_regalloc_checker::{Copy, Slot};
    for isa in ISAS {
        let fs = from_wasm(&module(), isa).unwrap();
        let f = &fs[1];
        let base = schedule(f, false);
        let targets = |term: &MachTerm| -> Vec<usize> {
            match term {
                MachTerm::If {
                    taken, otherwise, ..
                } => vec![taken.target.0, otherwise.target.0],
                MachTerm::Table { arms, default, .. } => {
                    arms.iter().chain([default]).map(|e| e.target.0).collect()
                }
                MachTerm::Jump(e) => vec![e.target.0],
                _ => vec![],
            }
        };
        let mut tested = false;
        'search: for (back, b) in f.blocks.iter().enumerate() {
            let MachTerm::Jump(edge) = &b.term else {
                continue;
            };
            let header = edge.target.0;
            if header >= back {
                continue;
            }
            for (j, (&input, &param)) in edge.args.iter().zip(&f.blocks[header].params).enumerate()
            {
                if input == param {
                    continue;
                }
                let mut p = base.clone();
                let primary = p.blocks[header].parameters[j];
                let cache = Location::Stack(StackSlotId(p.slots.len()));
                p.slots.push(Slot {
                    offset: p.slots.len() as u32 * 16,
                    size: 16,
                });
                let scratch = Location::Reg(PReg {
                    class: RegClass::Gpr,
                    number: if isa == TargetIsa::X86_64Avx2 { 11 } else { 17 },
                });
                let block = &mut p.blocks[header];
                let mut changed = false;
                for m in block
                    .steps
                    .iter_mut()
                    .flat_map(|s| s.before.iter_mut())
                    .chain(&mut block.exit_moves)
                    .chain(block.edges.iter_mut().flatten())
                {
                    if m.from == primary {
                        m.from = cache;
                        changed = true;
                        break;
                    }
                }
                if !changed && block.selector == Some(primary) {
                    block.selector = Some(cache);
                    changed = true;
                }
                if !changed {
                    continue;
                }
                for (source, bb) in f.blocks.iter().enumerate() {
                    for (arm, dst) in targets(&bb.term).into_iter().enumerate() {
                        if dst == header {
                            p.blocks[source].edges[arm].extend([
                                Copy {
                                    from: primary,
                                    to: scratch,
                                    ty: ValType::I32,
                                },
                                Copy {
                                    from: scratch,
                                    to: cache,
                                    ty: ValType::I32,
                                },
                            ]);
                        }
                    }
                }
                let cert = verify(f, &p).unwrap();
                assert!(cert.transfers >= cert.reachable_blocks);
                let moves = &mut p.blocks[back].edges[0];
                moves.pop();
                assert!(
                    verify(f, &p).is_err(),
                    "stale header value after first iteration"
                );
                tested = true;
                break 'search;
            }
        }
        assert!(tested, "loop header must consume a carried value");
    }
}
