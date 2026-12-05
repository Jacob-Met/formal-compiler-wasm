use fcmp_abi::{ExecutionOutcome, SplitMix64, ValType, WasmVal};
use fcmp_ir_interp::{Opcode, Program};
use fcmp_sccp::{compile, optimize};
use fcmp_ssa_ir::{from_wasm, Block, BlockId, JumpTarget, Terminator, ValueId};

fn var(mut n: usize) -> Vec<u8> {
    let mut b = vec![];
    loop {
        let v = (n & 127) as u8;
        n >>= 7;
        b.push(if n == 0 { v } else { v | 128 });
        if n == 0 {
            return b;
        }
    }
}
fn section(m: &mut Vec<u8>, id: u8, p: &[u8]) {
    m.push(id);
    m.extend(var(p.len()));
    m.extend(p)
}
fn module(args: &[u8], ret: u8, locals: &[u8], ops: &[u8]) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    let mut ty = vec![1, 0x60, args.len() as u8];
    ty.extend(args);
    ty.extend([1, ret]);
    section(&mut m, 1, &ty);
    section(&mut m, 3, &[1, 0]);
    section(&mut m, 5, &[1, 0, 1]);
    let mut body = locals.to_vec();
    body.extend(ops);
    body.push(0x0b);
    let mut code = vec![1];
    code.extend(var(body.len()));
    code.extend(body);
    section(&mut m, 10, &code);
    m
}
fn run(p: &Program<'_>, args: &[WasmVal], fuel: u64) -> (ExecutionOutcome, u64) {
    let (s, _) = p.instantiate(10000).unwrap();
    let mut s = s.unwrap();
    let r = p.invoke(&mut s, 0, args, fuel).unwrap();
    (r, s.memory.unwrap().fnv1a64())
}
fn parity(bytes: &[u8], args: &[WasmVal], fuel: &[u64]) {
    let orig = Program::compile(bytes).unwrap();
    let (opt, _) = compile(bytes).unwrap();
    for &f in fuel {
        assert_eq!(
            run(&orig, args, f),
            run(&opt, args, f),
            "fuel {f} args {args:?}"
        );
    }
}

#[test]
fn constant_edges_and_phis_change_code_without_changing_memory_fuel_or_traps() {
    let mut rng = SplitMix64::new(0x52640026);
    for _ in 0..64 {
        let a = (rng.next_u64() % 30) as u8;
        let b = (rng.next_u64() % 30) as u8;
        let cond = (rng.next_u64() % 2) as u8;
        // Store the if result. Opposite arms depend on different inputs;
        // an unreachable divide by zero must not contribute a value to the join.
        let mut ops = vec![
            0x41, 0, 0x41, cond, 0x04, 0x7f, 0x41, a, 0x41, b, 0x6a, 0x05,
        ];
        if rng.next_u64() & 1 == 0 {
            ops.extend([0x20, 0, 0x41, 0, 0x6d]);
        } else {
            ops.extend([0x20, 0]);
        }
        ops.extend([0x0b, 0x41, 3, 0x6c, 0x36, 2, 0, 0x41, 0, 0x28, 2, 0]);
        let bytes = module(&[0x7f], 0x7f, &[0], &ops);
        let (_, c) = compile(&bytes).unwrap();
        assert!(c[0].branches_folded > 0);
        assert!(c[0].blocks_removed > 0);
        if cond == 1 {
            assert!(
                c[0].constants_materialized >= 2,
                "live join didn't propagate: {c:?}"
            );
        }
        parity(
            &bytes,
            &[WasmVal::I32(rng.next_u64() as u32)],
            &[0, 3, 7, 11, 12, 64],
        );
    }
}

#[test]
fn loop_formals_widen_after_the_first_backedge() {
    // local $n starts zero. The first iteration increments it, so it is not a loop invariant.
    let ops = [
        0x02, 0x40, 0x03, 0x40, 0x20, 1, 0x20, 0, 0x4f, 0x0d, 1, 0x20, 1, 0x41, 1, 0x6a, 0x21, 1,
        0x0c, 0, 0x0b, 0x0b, 0x20, 1,
    ];
    let bytes = module(&[0x7f], 0x7f, &[1, 1, 0x7f], &ops);
    let p = compile(&bytes).unwrap().0;
    for n in [0, 1, 5, 21] {
        let args = [WasmVal::I32(n)];
        parity(&bytes, &args, &[0, 7, 15, 42, 999]);
        assert!(
            matches!(run(&p,&args,999).0,ExecutionOutcome::Values{results,..} if results==args)
        );
    }
}

#[test]
fn constant_and_dynamic_table_arms_use_edge_occurrences() {
    // A single source and destination can have several distinct parallel edges.
    let bytes = module(&[0x7f, 0x7f, 0x7f], 0x7f, &[0], &[0x20, 0]);
    let mut f = from_wasm(&bytes).unwrap().remove(0);
    let ids = f.arguments.iter().map(|a| a.0).collect::<Vec<_>>();
    let p = ValueId(977);
    let dest = |arg| JumpTarget {
        block: BlockId(1),
        args: vec![arg],
    };
    f.entry = BlockId(0);
    f.blocks = vec![
        Block {
            params: vec![],
            instructions: vec![],
            terminator: Terminator::Table {
                selector: ids[2],
                arms: vec![dest(ids[0]), dest(ids[1])],
                default: dest(ids[0]),
            },
        },
        Block {
            params: vec![(p, ValType::I32)],
            instructions: vec![],
            terminator: Terminator::Return(vec![p]),
        },
    ];
    let (graph, _) = optimize(&f).unwrap();
    let mut transformed = Program::compile(&bytes).unwrap();
    transformed.functions = vec![graph];
    for (sel, expected) in [(0, 10), (1, 20), (2, 10), (u32::MAX, 10)] {
        let args = [WasmVal::I32(10), WasmVal::I32(20), WasmVal::I32(sel)];
        assert!(
            matches!(run(&transformed,&args,30).0,ExecutionOutcome::Values{results,..} if results==[WasmVal::I32(expected)])
        );
    }
    // Nested result blocks route a constant table selector through separate destinations.
    for sel in [0, 1, 2, 0x7f] {
        let body = [
            0x02, 0x7f, 0x02, 0x7f, 0x41, 7, 0x41, sel, 0x0e, 1, 0, 1, 0x0b, 0x41, 2, 0x6a, 0x0b,
        ];
        let m = module(&[], 0x7f, &[0], &body);
        let (_, c) = compile(&m).unwrap();
        assert_eq!(c[0].branches_folded, 1);
        parity(&m, &[], &[1, 4, 7, 45]);
    }
}

#[test]
fn select_aliases_preserve_eager_traps_and_exact_float_bits() {
    use WasmVal::*;
    for cond in [0, 1] {
        let m = module(
            &[0x7f, 0x7f],
            0x7f,
            &[0],
            &[0x20, 0, 0x20, 1, 0x41, cond, 0x1b, 0x41, 3, 0x6a],
        );
        let (_, c) = compile(&m).unwrap();
        assert_eq!(c[0].selects_eliminated, 1);
        parity(&m, &[I32(18), I32(93)], &[0, 4, 6, 100]);
        let mut f = vec![0x43];
        f.extend(0x7fa0_0111u32.to_le_bytes());
        f.push(0x43);
        f.extend(0x8000_0000u32.to_le_bytes());
        f.extend([0x41, cond, 0x1b, 0xbc]);
        parity(&module(&[], 0x7f, &[0], &f), &[], &[0, 3, 5, 20]);
    }
    // The unselected operand was computed before select. Its trap must survive.
    let m = module(
        &[],
        0x7f,
        &[0],
        &[0x41, 1, 0x41, 0, 0x6d, 0x41, 9, 0x41, 0, 0x1b],
    );
    let (prog, c) = compile(&m).unwrap();
    assert_eq!(c[0].selects_eliminated, 1);
    assert!(matches!(
        run(&prog, &[], 100).0,
        ExecutionOutcome::Trapped { .. }
    ));
    parity(&m, &[], &(0..10).collect::<Vec<_>>());
}

#[test]
fn malformed_modules_and_single_mutations_are_detected() {
    let good = module(&[], 0x7f, &[0], &[0x41, 7, 0x41, 5, 0x6b]);
    let opt = compile(&good).unwrap().0;
    for n in 0..good.len() {
        if Program::compile(&good[..n]).is_err() {
            assert!(compile(&good[..n]).is_err());
        }
    }
    for ops in [
        vec![0x41],
        vec![0x0c, 0x7f],
        vec![0x43, 0, 0, 0, 0],
        vec![0x41, 0, 0x04, 0x40, 0x42, 1, 0x0b, 0x41, 1],
        vec![0xff],
    ] {
        let bytes = module(&[], 0x7f, &[0], &ops);
        let r = compile(&bytes);
        assert!(r.is_err());
    }
    let mut mut_bytes = good.clone();
    let op = mut_bytes.iter_mut().rfind(|b| **b == 0x6b).unwrap();
    *op = 0x6a;
    let mutated = compile(&mut_bytes).unwrap().0;
    assert_ne!(run(&mutated, &[], 10), run(&opt, &[], 10));
    let mut corrupted = compile(&good).unwrap().0;
    let result = &mut corrupted.functions[0]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.steps)
        .filter_map(|s| s.op.as_mut())
        .filter(|o| matches!(o.opcode,Opcode::Scalar(ref i) if i.opcode==0x41))
        .last()
        .unwrap()
        .opcode;
    if let Opcode::Scalar(i) = result {
        i.immediate = fcmp_instr_scalar::Immediate::Bits32(99)
    }
    assert_ne!(run(&corrupted, &[], 10), run(&opt, &[], 10));
}

#[test]
fn parallel_constants_merge_only_executable_edges() {
    let bytes = module(&[0x7f], 0x7f, &[0], &[0x41, 7, 0x41, 11, 0x6a]);
    let mut f = from_wasm(&bytes).unwrap().remove(0);
    let ops: Vec<_> = f
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| i.operation.is_some())
        .cloned()
        .collect();
    let (a, b) = (ops[0].results[0].0, ops[1].results[0].0);
    let formal = ValueId(9000);
    let e = |v| JumpTarget {
        block: BlockId(1),
        args: vec![v],
    };
    let mut sum = ops[2].clone();
    sum.args = vec![formal, a];
    let result = sum.results[0].0;
    for dynamic in [true, false] {
        let selector = if dynamic { f.arguments[0].0 } else { a };
        f.entry = BlockId(0);
        f.blocks = vec![
            Block {
                params: vec![],
                instructions: ops[..2].to_vec(),
                terminator: Terminator::Table {
                    selector,
                    arms: vec![e(a)],
                    default: e(b),
                },
            },
            Block {
                params: vec![(formal, ValType::I32)],
                instructions: vec![sum.clone()],
                terminator: Terminator::Return(vec![result]),
            },
        ];
        let mut baseline = Program::compile(&bytes).unwrap();
        baseline.functions = vec![fcmp_ssa_ir::verify(&f).unwrap().lower()];
        let (optimized, c) = optimize(&f).unwrap();
        assert_eq!(c.constants_materialized, usize::from(!dynamic));
        let mut p = Program::compile(&bytes).unwrap();
        p.functions = vec![optimized];
        for n in [0, 1, 7, u32::MAX] {
            let args = [WasmVal::I32(n)];
            let out = run(&p, &args, 30);
            assert_eq!(out, run(&baseline, &args, 30));
            let expected = if dynamic && n == 0 { 14 } else { 18 };
            assert!(
                matches!(out.0,ExecutionOutcome::Values{results,..} if results==[WasmVal::I32(expected)])
            );
        }
    }
}

#[test]
fn dynamic_vector_select_folds_identical_bits_and_equal_floats_keep_signed_zero() {
    let lanes = [0x83; 16];
    let mut ops = vec![0xfd, 12];
    ops.extend(lanes);
    ops.extend([0xfd, 12]);
    ops.extend(lanes);
    ops.extend([0x20, 0, 0x1c, 1, 0x7b]);
    let m = module(&[0x7f], 0x7b, &[0], &ops);
    let (_, c) = compile(&m).unwrap();
    assert_eq!(c[0].constants_materialized, 1);
    parity(&m, &[WasmVal::I32(4)], &[0, 4, 100]);
    let mut ops = vec![0x43];
    ops.extend(0x80000000u32.to_le_bytes());
    ops.push(0x43);
    ops.extend([0; 4]);
    ops.extend([0x20, 0, 0x1b, 0xbc]);
    let m = module(&[0x7f], 0x7f, &[0], &ops);
    let (p, c) = compile(&m).unwrap();
    assert_eq!(c[0].constants_materialized, 0);
    assert_ne!(
        run(&p, &[WasmVal::I32(0)], 20),
        run(&p, &[WasmVal::I32(1)], 20)
    );
}

#[test]
fn a_trap_preserves_the_preceding_store_and_the_original_fuel_boundary() {
    // An out-of-bounds store after a folded arithmetic store must neither erase
    // the first write nor leak the impossible return value through the trap.
    let ops = [
        0x41, 0, 0x41, 4, 0x41, 9, 0x6c, 0x36, 2, 0, 0x41, 0x7f, 0x41, 1, 0x36, 2, 0, 0x41, 1,
    ];
    let m = module(&[], 0x7f, &[0], &ops);
    let (p, c) = compile(&m).unwrap();
    assert_eq!(c[0].constants_materialized, 1);
    parity(&m, &[], &(0..13).collect::<Vec<_>>());
    let fail = run(&p, &[], 64);
    assert!(matches!(fail.0, ExecutionOutcome::Trapped { .. }));
    assert_ne!(fail.1, run(&p, &[], 0).1);
}
