mod support;
use fcmp_abi::{
    fnv1a64, ExecutionOutcome as Outcome, SplitMix64, TrapReason as Trap, ValType, WasmVal as W,
};
use fcmp_cfg_lifter::{lift_module, Terminator};
use support::*;
const I: u8 = 0x7f;
const L: u8 = 0x7e;
fn loop_body() -> Vec<u8> {
    vec![
        0x20, 0, 0x20, 1, 3, 1, 0x21, 3, 0x21, 4, 0x20, 2, 0x20, 3, 0x36, 2, 0, 0x20, 4, 0x41, 1,
        0x6b, 0x20, 3, 0x20, 4, 0x6a, 0x20, 5, 0x41, 1, 0x6a, 0x21, 5, 0x20, 4, 0x41, 1, 0x4b,
        0x0d, 0, 0x0b, 0x21, 3, 0x1a, 0x20, 3, 0x20, 5, 0x6a, 0x0b,
    ]
}
fn loop_module(body: &[u8]) -> Vec<u8> {
    module(&[(&[I, I, I], &[I]), (&[I, I], &[I, I])], &[1, 3, I], body)
}
// Source-level recurrence counts the three prefix steps, 19 source steps per
// iteration, and seven suffix steps. The only memory access is the fifth
// instruction of each iteration, including the access that traps.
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
    let mut count = 0;
    loop {
        charge!(5);
        let addr = addr as usize;
        if addr.checked_add(4).is_none_or(|end| end > mem.len()) {
            return Outcome::Trapped {
                reason: Trap::OutOfBoundsMemoryAccess,
                remaining_fuel: fuel,
            };
        }
        mem[addr..addr + 4].copy_from_slice(&a.to_le_bytes());
        charge!(14);
        a = a.wrapping_add(n);
        count += 1;
        if n <= 1 {
            break;
        }
        n -= 1;
    }
    charge!(7);
    Outcome::Values {
        results: vec![W::I32(a.wrapping_add(count))],
        remaining_fuel: fuel,
    }
}
#[test]
fn loop_parameters_locals_critical_edges_and_memory() {
    let ir = lift_module(&loop_module(&loop_body()))
        .unwrap()
        .pop()
        .unwrap();
    invariants(&ir);
    let header = ir
        .blocks
        .iter()
        .find(|b| b.steps.first().is_some_and(|s| s.offset == 6))
        .unwrap();
    assert_eq!(
        header.parameters.len(),
        3,
        "two carried operands and accumulating local"
    );
    assert!(ir.blocks.iter().any(|b|matches!(&b.terminator,Terminator::If{taken,..} if std::ptr::eq(&ir.blocks[taken.target],header))));
    let mut rng = SplitMix64::new(0x63ee);
    for k in 0..352 {
        let n = (rng.next_u64() % 12) as u32;
        let a = rng.next_u64() as u32;
        let addr = match k % 7 {
            0 => 65534,
            1 => u32::MAX,
            _ => (rng.next_u64() % 65533) as u32,
        };
        let fuel = if k % 3 == 0 {
            300
        } else if k < 50 {
            k
        } else {
            rng.next_u64() % 240
        };
        let mut x = vec![k as u8; 65536];
        let mut y = x.clone();
        let expected = oracle(n, a, addr, &mut x, fuel);
        let got = execute(&ir, &[W::I32(n), W::I32(a), W::I32(addr)], &mut y, fuel);
        assert_eq!(got, expected, "n={n} fuel={fuel} addr={addr}");
        assert_eq!(fnv1a64(&x), fnv1a64(&y));
        assert_eq!(x, y);
    }
}
#[test]
fn table_routes_multivalue_and_drops_dead_polymorphic_values() {
    let expr = [
        2, 1, 2, 1, 0x41, 42, 0x41, 7, 0x42, 8, 0x20, 0, 0x0e, 2, 0, 1, 0, 0x6a, 0x1a, 0xb, 0x1a,
        0x1a, 0x41, 2, 0x42, 3, 0xb, 0xb,
    ];
    let ir = lift_module(&module(&[(&[I], &[I, L]), (&[], &[I, L])], &[0], &expr))
        .unwrap()
        .pop()
        .unwrap();
    invariants(&ir);
    let table = ir
        .blocks
        .iter()
        .find_map(|b| match &b.terminator {
            Terminator::Table { arms, default, .. } => Some((arms, default)),
            _ => None,
        })
        .unwrap();
    assert_eq!(table.0[0].target, table.1.target);
    assert_ne!(table.0[0].target, table.0[1].target);
    assert!(ir
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .all(|s| s.offset != 17 && s.offset != 18));
    for n in [0, 1, 2, u32::MAX] {
        let mut mem = [];
        let result = execute(&ir, &[W::I32(n)], &mut mem, 100);
        let (a, b, fuel) = if n == 1 { (7, 8, 92) } else { (2, 3, 87) };
        assert_eq!(
            result,
            Outcome::Values {
                results: vec![W::I32(a), W::I64(b)],
                remaining_fuel: fuel
            }
        )
    }
}
#[test]
fn implicit_else_retains_if_arguments_and_traps_keep_fuel() {
    let expr = [
        0x41, 7, 0x42, 8, 0x20, 0, 4, 1, 0x1a, 0x1a, 0x41, 5, 0x42, 6, 0xb, 0xb,
    ];
    let ir = lift_module(&module(&[(&[I], &[I, L]), (&[I, L], &[I, L])], &[0], &expr))
        .unwrap()
        .pop()
        .unwrap();
    invariants(&ir);
    for (n, a, b, fuel) in [(0, 7, 8, 15), (1, 5, 6, 10)] {
        assert_eq!(
            execute(&ir, &[W::I32(n)], &mut [], 20),
            Outcome::Values {
                results: vec![W::I32(a), W::I64(b)],
                remaining_fuel: fuel
            }
        )
    }
    let ir = lift_module(&module(&[(&[], &[I])], &[0], &[0, 0x6a, 0xb]))
        .unwrap()
        .pop()
        .unwrap();
    assert_eq!(ir.blocks.iter().map(|b| b.steps.len()).sum::<usize>(), 1);
    assert_eq!(
        execute(&ir, &[], &mut [], 9),
        Outcome::Trapped {
            reason: Trap::UnreachableExecuted,
            remaining_fuel: 8
        }
    );
}
#[test]
fn scalar_decoder_and_interpreter_differential_with_single_mutation() {
    let sig = fcmp_abi::FuncSig::new(vec![ValType::I32; 2], vec![ValType::I32]);
    let mut r = SplitMix64::new(971);
    for op in [0x6a, 0x6b, 0x6d, 0x70, 0x72] {
        let expr = [0x20, 0, 0x20, 1, op, 0xb];
        let scalar = fcmp_interp_alu::ScalarFunction::compile(&expr, sig.clone()).unwrap();
        let ir = lift_module(&module(&[(&[I, I], &[I])], &[0], &expr))
            .unwrap()
            .pop()
            .unwrap();
        invariants(&ir);
        for k in 0..180 {
            let args = [
                W::I32(r.next_u64() as u32),
                W::I32(if k % 5 == 0 { 0 } else { r.next_u64() as u32 }),
            ];
            let fuel = r.next_u64() % 12;
            assert_eq!(
                execute(&ir, &args, &mut [], fuel),
                scalar.execute(&args, fuel).unwrap()
            )
        }
    }
    let body = loop_body();
    let mut changed = body.clone();
    let i = changed.iter().position(|&b| b == 0x6a).unwrap();
    changed[i] = 0x6b;
    let mut x = vec![0; 65536];
    let mut y = x.clone();
    let a = [W::I32(5), W::I32(9), W::I32(21)];
    let before = execute(
        &lift_module(&loop_module(&body)).unwrap()[0],
        &a,
        &mut x,
        200,
    );
    let after = execute(
        &lift_module(&loop_module(&changed)).unwrap()[0],
        &a,
        &mut y,
        200,
    );
    assert_ne!(before, after);
    assert_ne!(fnv1a64(&x), fnv1a64(&y));
}
#[test]
fn malformed_and_unreachable_validation() {
    for expr in [
        &[0x0c, 1, 0xb][..],
        &[0, 0x42, 1, 0x45, 0xb],
        &[0x20, 1, 0xb],
        &[0x41, 0x80],
        &[0x41, 1, 5, 0xb],
        &[0x41, 1, 2, 0x40, 0x1a, 0xb, 0xb],
    ] {
        assert!(
            lift_module(&module(&[(&[], &[I])], &[0], expr)).is_err(),
            "{expr:?}"
        )
    }
    let valid = loop_module(&loop_body());
    for n in 0..valid.len() {
        let _ = lift_module(&valid[..n]);
    }
    let mut rng = SplitMix64::new(19);
    for _ in 0..1500 {
        let mut m = valid.clone();
        let j = rng.next_u64() as usize % m.len();
        m[j] ^= 1 << (rng.next_u64() % 8);
        if let Ok(fs) = lift_module(&m) {
            for f in fs {
                invariants(&f)
            }
        }
    }
}

#[test]
fn local_merge_and_early_return() {
    let expr = [
        0x20, 0, 4, 0x40, 0x41, 10, 0x21, 2, 0x41, 11, 0x20, 1, 0x0d, 1, 0x1a, 5, 0x41, 20, 0x21,
        2, 11, 0x20, 2, 11,
    ];
    let ir = lift_module(&module(&[(&[I, I], &[I])], &[1, 1, I], &expr))
        .unwrap()
        .pop()
        .unwrap();
    invariants(&ir);
    for (a, b, answer) in [(0, 0, 20), (0, 1, 20), (1, 0, 10), (1, 1, 11)] {
        let out = execute(&ir, &[W::I32(a), W::I32(b)], &mut [], 40);
        assert!(matches!(out,Outcome::Values{results,..} if results==[W::I32(answer)]));
    }
}
#[test]
fn multi_result_call_simd_and_long_single_predecessor_chains() {
    let expr = [0x20, 0, 0x10, 0, 0xb];
    let ir = lift_module(&module(&[(&[I], &[I, L])], &[0], &expr))
        .unwrap()
        .pop()
        .unwrap();
    invariants(&ir);
    let call = ir
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .find_map(|s| s.op.as_ref())
        .unwrap();
    assert_eq!(call.inputs, ir.arguments);
    assert_eq!(
        call.outputs
            .iter()
            .map(|&v| ir.value_types[v])
            .collect::<Vec<_>>(),
        [ValType::I32, ValType::I64]
    );
    let mut expr = vec![0xfd, 12];
    expr.extend(0..16);
    expr.push(0xb);
    let ir = lift_module(&module(&[(&[], &[0x7b])], &[0], &expr))
        .unwrap()
        .pop()
        .unwrap();
    invariants(&ir);
    assert!(ir
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter_map(|s| s.op.as_ref())
        .any(|op| matches!(op.opcode, fcmp_cfg_lifter::Opcode::Simd(_))
            && ir.value_types[op.outputs[0]] == ValType::V128));
    let mut expr = vec![];
    for _ in 0..4096 {
        expr.extend_from_slice(&[2, 0x40, 0x0c, 0, 0xb]);
    }
    expr.extend_from_slice(&[0x20, 0, 0xb]);
    let ir = lift_module(&module(&[(&[I], &[I])], &[0], &expr))
        .unwrap()
        .pop()
        .unwrap();
    assert!(ir.blocks.len() > 4096);
    assert!(ir.blocks.iter().all(|b| b.parameters.is_empty()));
    assert_eq!(
        execute(&ir, &[W::I32(17)], &mut [], 10000),
        Outcome::Values {
            results: vec![W::I32(17)],
            remaining_fuel: 10000 - 8192 - 2
        }
    );
}
