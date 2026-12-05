// Exercise the downstream CFG consumer already used to validate the workspace
// lifter. The source-level recurrence below supplies a separate semantic oracle.
#[allow(dead_code)]
#[path = "../../fcmp_cfg_lifter/tests/support/mod.rs"]
mod native;
use fcmp_abi::{
    fnv1a64, ExecutionOutcome as Outcome, SplitMix64, TrapReason as Trap, WasmVal as W,
};
use fcmp_ssa_ir::*;
use ValType::{I32, I64};

fn loop_binary() -> Vec<u8> {
    let expr = [
        0x20, 0, 0x20, 1, 0x03, 1, 0x21, 1, 0x21, 0, 0x20, 2, 0x20, 1, 0x36, 2, 0, 0x20, 0, 0x41,
        1, 0x6b, 0x20, 1, 0x20, 0, 0x6a, 0x20, 0, 0x41, 1, 0x4b, 0x0d, 0, 0x0b, 0x21, 1, 0x1a,
        0x20, 1, 0x0b,
    ];
    native::module(
        &[(&[0x7f; 3], &[0x7f]), (&[0x7f; 2], &[0x7f; 2])],
        &[0],
        &expr,
    )
}
fn oracle(mut n: u32, mut a: u32, addr: u32, mem: &mut [u8], mut fuel: u64) -> Outcome {
    macro_rules! charge {
        ($k:expr) => {
            if fuel < $k {
                return Outcome::Trapped {
                    reason: Trap::FuelExhausted,
                    remaining_fuel: 0,
                };
            } else {
                fuel -= $k
            }
        };
    }
    charge!(3);
    loop {
        charge!(5);
        if addr as u64 + 4 > mem.len() as u64 {
            return Outcome::Trapped {
                reason: Trap::OutOfBoundsMemoryAccess,
                remaining_fuel: fuel,
            };
        }
        mem[addr as usize..addr as usize + 4].copy_from_slice(&a.to_le_bytes());
        charge!(10);
        a = a.wrapping_add(n);
        if n <= 1 {
            break;
        }
        n -= 1;
    }
    charge!(5);
    Outcome::Values {
        results: vec![W::I32(a)],
        remaining_fuel: fuel,
    }
}
#[test]
fn parser_to_verified_backend_preserves_outcome_fuel_and_memory() {
    let f = from_wasm(&loop_binary()).unwrap().remove(0);
    let ir = verify(&f).unwrap().lower();
    let mut rng = SplitMix64::new(0x5534);
    for k in 0..512 {
        let n = (rng.next_u64() % 12) as u32;
        let a = rng.next_u64() as u32;
        let addr = if k % 5 == 0 {
            u32::MAX
        } else {
            (rng.next_u64() % 34) as u32
        };
        let fuel = if k % 3 == 0 {
            255
        } else {
            rng.next_u64() % 180
        };
        let mut l = [k as u8; 36];
        let mut r = l;
        let expected = oracle(n, a, addr, &mut l, fuel);
        let actual = native::execute(&ir, &[W::I32(n), W::I32(a), W::I32(addr)], &mut r, fuel);
        assert_eq!(actual, expected, "{n} {a} {addr} {fuel}");
        assert_eq!(fnv1a64(&r), fnv1a64(&l));
        assert_eq!(r, l);
    }
    // A same-typed semantic change is structurally legal, but execution must
    // expose it: exchange the two live carried words on the loop's taken edge.
    let mut changed = f.clone();
    let mut swapped = false;
    for b in &mut changed.blocks {
        if let Terminator::If { taken, .. } = &mut b.terminator {
            if taken.args.len() >= 2 {
                taken.args.swap(0, 1);
                swapped = true;
                break;
            }
        }
    }
    assert!(swapped);
    let mutant = verify(&changed).unwrap().lower();
    let (mut a, mut b) = ([0; 36], [0; 36]);
    let args = [W::I32(4), W::I32(100), W::I32(7)];
    let good = native::execute(&ir, &args, &mut a, 200);
    let bad = native::execute(&mutant, &args, &mut b, 200);
    assert_ne!(bad, good);
    assert_ne!(fnv1a64(&a), fnv1a64(&b));
}
fn target(b: usize, args: &[usize]) -> JumpTarget {
    JumpTarget {
        block: BlockId(b),
        args: args.iter().copied().map(ValueId).collect(),
    }
}
fn block(params: &[usize], term: Terminator) -> Block {
    Block {
        params: params.iter().map(|&i| (ValueId(i), I32)).collect(),
        instructions: vec![],
        terminator: term,
    }
}
fn swap_graph() -> Function {
    let mut f = from_wasm(&native::module(
        &[(&[0x7f; 3], &[0x7f; 2])],
        &[1, 1, 0x7f],
        &[0x20, 0, 0x20, 1, 0x0b],
    ))
    .unwrap()
    .remove(0);
    let z = f.zeros[0].0 .0;
    let a = f.arguments.iter().map(|x| x.0 .0).collect::<Vec<_>>();
    f.entry = BlockId(0);
    f.blocks = vec![
        block(&[], Terminator::Jump(target(1, &a))),
        block(
            &[10, 11, 12],
            Terminator::If {
                condition: ValueId(12),
                taken: target(2, &[10, 11]),
                otherwise: target(3, &[10, 11]),
            },
        ),
        block(&[13, 14], Terminator::Jump(target(1, &[14, 13, z]))),
        block(
            &[15, 16],
            Terminator::Return(vec![ValueId(15), ValueId(16)]),
        ),
    ];
    f
}
#[test]
fn simultaneous_arguments_through_mutually_recursive_blocks_and_self_edge() {
    let f = swap_graph();
    for self_edge in [false, true] {
        let mut f = f.clone();
        if self_edge {
            let z = f.zeros[0].0 .0;
            if let Terminator::If { taken, .. } = &mut f.blocks[1].terminator {
                *taken = target(1, &[11, 10, z])
            }
        }
        let ir = verify(&f).unwrap().lower();
        for (cond, expected) in [(0, [7, 91]), (1, [91, 7])] {
            let outcome = native::execute(&ir, &[W::I32(7), W::I32(91), W::I32(cond)], &mut [], 0);
            assert_eq!(
                outcome,
                Outcome::Values {
                    results: expected.map(W::I32).to_vec(),
                    remaining_fuel: 0
                }
            );
        }
    }
}
#[test]
fn verifier_checks_all_edges_definitions_uses_and_unreachable_cycles() {
    let orig = swap_graph();
    let invalid = |edit: fn(&mut Function)| {
        let mut f = orig.clone();
        edit(&mut f);
        assert!(verify(&f).is_err())
    };
    invalid(|f| f.blocks[0].terminator = Terminator::Jump(target(1, &[0, 1])));
    invalid(|f| f.blocks[2].params[0].1 = I64);
    invalid(|f| f.blocks[1].params[0].0 = f.arguments[0].0);
    invalid(|f| f.blocks[2].terminator = Terminator::Jump(target(1, &[13, 16, 0])));
    invalid(|f| f.blocks[2].terminator = Terminator::Jump(target(usize::MAX, &[])));
    invalid(|f| {
        f.blocks[3].terminator = Terminator::Return(vec![ValueId(usize::MAX), ValueId(16)])
    });
    invalid(|f| {
        f.blocks[1].terminator = Terminator::Table {
            selector: ValueId(12),
            arms: vec![target(2, &[10, 11])],
            default: target(3, &[10]),
        }
    });
    let mut f = orig.clone();
    f.blocks
        .push(block(&[40], Terminator::Jump(target(5, &[40]))));
    f.blocks.push(block(
        &[41],
        Terminator::If {
            condition: ValueId(41),
            taken: target(4, &[41]),
            otherwise: target(3, &[41, 41]),
        },
    ));
    verify(&f).unwrap(); // Valid unreachable SCC, including a dead incoming edge to a live block.
    f.blocks[5].terminator = Terminator::Jump(target(4, &[40]));
    assert!(verify(&f).is_err());
    let mut forward = from_wasm(&native::module(
        &[(&[], &[0x7f])],
        &[0],
        &[0x41, 2, 0x41, 3, 0x6a, 0x0b],
    ))
    .unwrap()
    .remove(0);
    let b = forward
        .blocks
        .iter_mut()
        .find(|b| b.instructions.len() >= 3)
        .unwrap();
    b.instructions.swap(0, 2);
    assert!(verify(&forward).is_err());
}

#[test]
fn exact_wasm_effects_and_operation_signatures() {
    use Effect::*;
    let mut body = vec![0x41, 0, 0x28, 2, 0, 0x41, 1, 0x6d, 0x1a, 0x41, 8, 0xfd, 12];
    body.extend([0u8; 16]);
    body.extend([0xfd, 11, 4, 0, 0x0b]);
    let module = native::module(&[(&[], &[])], &[0], &body);
    let f = from_wasm(&module).unwrap().remove(0);
    let mut found = 0;
    for i in f
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|i| i.operation)
    {
        let op = f.operation(i).unwrap();
        let fx = op.effects();
        let expected = match op.opcode() {
            Opcode::Scalar(s) => match s.opcode {
                0x41 | 0x1a => [true, false, false, false],
                0x28 => [false, true, true, false],
                0x6d => [false, true, false, false],
                _ => panic!("unexpected {s:?}"),
            },
            Opcode::Simd(s) => match s.opcode() {
                12 => [true, false, false, false],
                11 => [false, true, false, true],
                _ => panic!("unexpected {s:?}"),
            },
        };
        assert_eq!(
            [Pure, Trapping, ReadsMem, WritesMem].map(|e| fx.contains(e)),
            expected
        );
        found += 1;
    }
    assert!(found >= 7);
    let mut edited = f.clone();
    let op = edited
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.instructions)
        .find(|i| !i.results.is_empty())
        .unwrap();
    op.results[0].1 = I64;
    assert!(verify(&edited).is_err());
    let mut edited = f.clone();
    let b = edited
        .blocks
        .iter_mut()
        .find(|b| b.instructions.len() > 1)
        .unwrap();
    b.instructions[1].id = b.instructions[0].id;
    assert!(verify(&edited).is_err());
}
#[test]
fn wasm_polymorphic_floor_and_malformed_binaries_return_errors() {
    // Values popped from an unreachable floor are polymorphic, while a
    // concrete value pushed above that floor still has to match its consumer.
    let w = |body: &[u8]| native::module(&[(&[], &[0x7f])], &[0], body);
    for valid in [
        &[0x00, 0x6a, 0x0b][..],
        &[0x41, 9, 0x0f, 0x42, 3, 0x1a, 0x0b],
    ] {
        let f = from_wasm(&w(valid)).unwrap().remove(0);
        verify(&f).unwrap();
    }
    for invalid in [
        &[0x00, 0x42, 0, 0x6a, 0x0b][..],
        &[0x41, 0, 0x0c, 2, 0x0b],
        &[0x41, 0x80, 0x80, 0x80, 0x80, 0x80, 0],
        &[0xfd, 12, 1, 2, 3],
        &[0x42, 0, 0x0b],
    ] {
        assert!(from_wasm(&w(invalid)).is_err());
    }
    let bytes = loop_binary();
    for x in 0..bytes.len() {
        // Section boundaries can themselves be complete valid Wasm modules.
        let got = from_wasm(&bytes[..x]);
        if let Ok(fs) = got {
            for f in fs {
                verify(&f).unwrap();
            }
        }
    }
    let mut rng = SplitMix64::new(0x55a4);
    let mut rejected = 0;
    for _ in 0..500 {
        let mut mutated = bytes.clone();
        let k = (rng.next_u64() % mutated.len() as u64) as usize;
        mutated[k] ^= 1 << (rng.next_u64() % 8);
        match from_wasm(&mutated) {
            Ok(fs) => {
                for f in fs {
                    verify(&f).unwrap().lower();
                }
            }
            Err(_) => rejected += 1,
        }
    }
    assert!(rejected > 250);
}
