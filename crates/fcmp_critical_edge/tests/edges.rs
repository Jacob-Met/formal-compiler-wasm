use fcmp_abi::{fnv1a64, SplitMix64};
use fcmp_critical_edge::*;
fn i(id: usize) -> Def {
    Def {
        id,
        ty: ValType::I32,
    }
}
fn edge(target: usize, args: &[usize]) -> Edge {
    Edge {
        target,
        args: args.to_vec(),
    }
}
fn edges(term: &Term) -> Vec<&Edge> {
    match term {
        Term::Goto(e) => vec![e],
        Term::If { yes, no, .. } => vec![yes, no],
        Term::Table { arms, default, .. } => arms.iter().chain(std::iter::once(default)).collect(),
        _ => vec![],
    }
}
fn critical(f: &Function) -> usize {
    let mut pred = vec![0; f.blocks.len()];
    pred[f.entry] = 1;
    for b in &f.blocks {
        for e in edges(&b.term) {
            pred[e.target] += 1;
        }
    }
    f.blocks
        .iter()
        .map(|b| {
            let es = edges(&b.term);
            if es.len() < 2 {
                0
            } else {
                es.iter().filter(|e| pred[e.target] > 1).count()
            }
        })
        .sum()
}
fn params_and_results(n: usize, k: usize) -> FuncSig {
    FuncSig::new(vec![ValType::I32; n], vec![ValType::I32; k])
}
fn returned(values: &[u32], fuel: u64) -> ExecutionOutcome {
    ExecutionOutcome::Values {
        results: values.iter().copied().map(WasmVal::I32).collect(),
        remaining_fuel: fuel,
    }
}
#[test]
fn self_loop_moves_are_parallel_and_unreachable_islands_disappear() {
    // Entry is block 2, with deliberately sparse IDs. The taken backedge swaps
    // x and y; clobbering either before reading the other changes the result.
    let f = Function {
        signature: params_and_results(3, 2),
        entry: 2,
        blocks: vec![
            Block {
                params: vec![],
                operations: vec![],
                term: Term::Goto(edge(0, &[])),
                fuel: 1,
            },
            Block {
                params: vec![i(700), i(110)],
                operations: vec![],
                term: Term::Return(vec![700, 110]),
                fuel: 1,
            },
            Block {
                params: vec![i(199), i(91), i(1400)],
                operations: vec![
                    Op {
                        opcode: Opcode::Const(WasmVal::I32(1)),
                        inputs: vec![],
                        result: Some(i(900)),
                    },
                    Op {
                        opcode: Opcode::Sub,
                        inputs: vec![1400, 900],
                        result: Some(i(602)),
                    },
                ],
                term: Term::If {
                    condition: 1400,
                    yes: edge(2, &[91, 199, 602]),
                    no: edge(1, &[199, 91]),
                },
                fuel: 1,
            },
        ],
    };
    assert_eq!(critical(&f), 1);
    let g = f.split_critical_edges().unwrap();
    assert_eq!(g.blocks.len(), 3);
    assert_eq!(g.entry, 0);
    assert_eq!(critical(&g), 0);
    let ids: Vec<_> = g
        .blocks
        .iter()
        .flat_map(|b| {
            b.params
                .iter()
                .chain(b.operations.iter().filter_map(|op| op.result.as_ref()))
                .map(|p| p.id)
        })
        .collect();
    assert_eq!(ids, (0..ids.len()).collect::<Vec<_>>());
    assert_eq!(g, g.split_critical_edges().unwrap());
    for n in 0..24 {
        let args = [WasmVal::I32(11), WasmVal::I32(17), WasmVal::I32(n)];
        let expected = returned(
            if n % 2 == 0 { &[11, 17] } else { &[17, 11] },
            78 - u64::from(n),
        );
        for src in [&f, &g] {
            assert_eq!(src.execute(&args, &mut [], 80).unwrap(), expected);
        }
    }
    let mut mutant = g.clone();
    let relay = mutant.blocks.iter_mut().find(|b| b.fuel == 0).unwrap();
    let Term::Goto(e) = &mut relay.term else {
        panic!("expected move block")
    };
    e.args.swap(0, 1);
    let args = [WasmVal::I32(11), WasmVal::I32(17), WasmVal::I32(1)];
    assert_ne!(
        mutant.execute(&args, &mut [], 80).unwrap(),
        g.execute(&args, &mut [], 80).unwrap()
    );
}

#[test]
fn repeated_table_destinations_keep_distinct_phi_vectors() {
    let f = Function {
        entry: 0,
        signature: params_and_results(3, 2),
        blocks: vec![
            Block {
                params: vec![i(7), i(9), i(11)],
                operations: vec![],
                fuel: 1,
                term: Term::Table {
                    index: 11,
                    arms: vec![edge(1, &[7, 9]), edge(1, &[9, 7])],
                    default: edge(1, &[7, 7]),
                },
            },
            Block {
                params: vec![i(24), i(25)],
                operations: vec![],
                fuel: 1,
                term: Term::Return(vec![24, 25]),
            },
        ],
    };
    let g = f.split_critical_edges().unwrap();
    assert_eq!((critical(&f), critical(&g), g.blocks.len()), (3, 0, 5));
    for (key, expect) in [
        (0, [42, 93]),
        (1, [93, 42]),
        (2, [42, 42]),
        (u32::MAX, [42, 42]),
    ] {
        let args = [WasmVal::I32(42), WasmVal::I32(93), WasmVal::I32(key)];
        for src in [&f, &g] {
            assert_eq!(
                src.execute(&args, &mut [], 12).unwrap(),
                returned(&expect, 10)
            );
        }
    }
}
const SUM: &[u8] = &[
    0x02, 0x7f, 0x41, 0xcd, 0, 0x20, 0, 0x41, 0, 0x48, 0x0d, 0, 0x1a, 0x41, 0, 0x21, 2, 0x03, 0x40,
    0x20, 2, 0x20, 0, 0x45, 0x0d, 1, 0x1a, 0x20, 1, 0x20, 2, 0x20, 0, 0x6a, 0x22, 2, 0x36, 2, 0,
    0x20, 0, 0x41, 1, 0x6b, 0x21, 0, 0x0c, 0, 0x0b, 0x00, 0x0b, 0x0b,
];
fn sum_reference(mut n: i32, addr: u32, memory: &mut [u8], mut fuel: u64) -> ExecutionOutcome {
    macro_rules! pay {
        ($n:expr) => {
            if fuel < $n {
                return ExecutionOutcome::Trapped {
                    reason: TrapReason::FuelExhausted,
                    remaining_fuel: 0,
                };
            } else {
                fuel -= $n;
            }
        };
    }
    pay!(6);
    if n < 0 {
        pay!(1);
        return returned(&[77], fuel);
    }
    pay!(4);
    let mut acc = 0u32;
    loop {
        pay!(4);
        if n == 0 {
            pay!(1);
            return returned(&[acc], fuel);
        }
        pay!(7);
        acc = acc.wrapping_add(n as u32);
        let at = addr as usize;
        if at > memory.len().saturating_sub(4) {
            return ExecutionOutcome::Trapped {
                reason: TrapReason::OutOfBoundsMemoryAccess,
                remaining_fuel: fuel,
            };
        }
        memory[at..at + 4].copy_from_slice(&acc.to_le_bytes());
        pay!(5);
        n -= 1;
    }
}
#[test]
fn validated_wasm_loop_has_exact_fuel_trap_and_memory_parity() {
    let sig = params_and_results(2, 1);
    let ctx = Context {
        memory_count: 1,
        ..Context::default()
    };
    let raw = lower_body(SUM, &ctx, &sig, &[ValType::I32]).unwrap();
    let f = compile_body(SUM, &ctx, &sig, &[ValType::I32]).unwrap();
    assert!(critical(&raw) > 0);
    assert_eq!(critical(&f), 0);
    let mut rng = SplitMix64::new(198337);
    let mut count = 0;
    for n in [-1, 0, 1, 3, 7, 11] {
        for addr in [0, 3, 29, u32::MAX] {
            for budget in [0, 6, 7, 14, 15, 20, 21, 27, 40, 75, 200] {
                let initial: [u8; 32] = std::array::from_fn(|_| rng.next_u64() as u8);
                let mut expected = initial;
                let outcome = sum_reference(n, addr, &mut expected, budget);
                for graph in [&raw, &f] {
                    let mut mem = initial;
                    let actual = graph
                        .execute(
                            &[WasmVal::I32(n as u32), WasmVal::I32(addr)],
                            &mut mem,
                            budget,
                        )
                        .unwrap();
                    assert_eq!(actual, outcome, "n={n} addr={addr} fuel={budget}");
                    assert_eq!(fnv1a64(&mem), fnv1a64(&expected));
                    assert_eq!(mem, expected);
                }
                count += 1;
            }
        }
    }
    println!(
        "{count} loop/fuel/trap/linear-memory cases, {} -> {} critical edges",
        critical(&raw),
        critical(&f)
    );
}

#[test]
fn typed_control_traps_and_rejected_forms() {
    let ctx = Context {
        types: vec![params_and_results(2, 2)],
        memory_count: 1,
        ..Context::default()
    };
    let sig = params_and_results(3, 2);
    // (block (param i32 i32) (result i32 i32) ... br_table 0 0)
    let typed = [
        0x20, 0, 0x20, 1, 0x02, 0, 0x20, 2, 0x0e, 1, 0, 0, 0x0b, 0x0b,
    ];
    let f = compile_body(&typed, &ctx, &sig, &[]).unwrap();
    assert_eq!(
        f.execute(
            &[WasmVal::I32(4), WasmVal::I32(9), WasmVal::I32(15)],
            &mut [],
            30
        )
        .unwrap(),
        returned(&[4, 9], 24)
    );
    let choose = [0x20, 0, 0x04, 0x7f, 0x41, 4, 0x05, 0x41, 9, 0x0b, 0x0b];
    let f = compile_body(&choose, &ctx, &params_and_results(1, 1), &[]).unwrap();
    for (a, result) in [(0, 9), (1, 4)] {
        assert_eq!(
            f.execute(&[WasmVal::I32(a)], &mut [], 20).unwrap(),
            returned(&[result], 15)
        );
    }
    let trap = [0x20, 0, 0x20, 1, 0x36, 2, 0, 0x41, 0, 0x41, 0, 0x6d, 0x0b];
    let f = compile_body(&trap, &ctx, &params_and_results(2, 1), &[]).unwrap();
    let mut mem = [0; 8];
    let actual = f
        .execute(&[WasmVal::I32(1), WasmVal::I32(0x12345678)], &mut mem, 10)
        .unwrap();
    assert_eq!(
        actual,
        ExecutionOutcome::Trapped {
            reason: TrapReason::IntegerDivideByZero,
            remaining_fuel: 4
        }
    );
    assert_eq!(&mem[1..5], &0x12345678u32.to_le_bytes());
    for body in [
        &[0x41][..],
        &[0x0c, 2, 0x0b],
        &[0x41, 1, 0x0b, 0x01],
        &[0x42, 0, 0x0b],
        &[0x06, 0x40, 0x0b, 0x0b],
    ] {
        assert!(compile_body(body, &ctx, &params_and_results(0, 1), &[]).is_err());
    }
    let valid_outside = [0x41, 1, 0x41, 2, 0x71, 0x0b];
    assert!(
        fcmp_instr_scalar::validate_body(&valid_outside, &ctx, &params_and_results(0, 1), &[])
            .is_ok()
    );
    assert!(compile_body(&valid_outside, &ctx, &params_and_results(0, 1), &[]).is_err());
}
#[test]
fn invalid_dominance_and_unmetered_cycles_fail_closed() {
    let mut f = Function {
        entry: 0,
        signature: params_and_results(1, 1),
        blocks: vec![
            Block {
                params: vec![i(0)],
                operations: vec![],
                fuel: 1,
                term: Term::If {
                    condition: 0,
                    yes: edge(1, &[]),
                    no: edge(2, &[]),
                },
            },
            Block {
                params: vec![],
                operations: vec![Op {
                    opcode: Opcode::Const(WasmVal::I32(3)),
                    inputs: vec![],
                    result: Some(i(1)),
                }],
                fuel: 1,
                term: Term::Goto(edge(2, &[])),
            },
            Block {
                params: vec![],
                operations: vec![],
                fuel: 1,
                term: Term::Return(vec![1]),
            },
        ],
    };
    assert!(f.split_critical_edges().is_err());
    f.blocks[2].term = Term::Goto(edge(2, &[]));
    f.blocks[2].fuel = 0;
    assert!(f.validate().is_err());
    f.blocks[2].term = Term::Goto(edge(5, &[]));
    assert!(f.validate().is_err());
}
