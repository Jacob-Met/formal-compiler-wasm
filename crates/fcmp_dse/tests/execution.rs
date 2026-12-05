use fcmp_abi::{ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_dse::{compile, compile_with, Executable, Options};
use fcmp_ir_interp::Program;
use fcmp_ssa_ir::{from_wasm, verify};

fn leb(mut x: u32) -> Vec<u8> {
    let mut v = vec![];
    loop {
        let b = (x & 127) as u8;
        x >>= 7;
        v.push(if x == 0 { b } else { b | 128 });
        if x == 0 {
            return v;
        }
    }
}
fn section(w: &mut Vec<u8>, kind: u8, data: &[u8]) {
    w.push(kind);
    w.extend(leb(data.len() as u32));
    w.extend(data);
}
fn module(functions: &[Vec<u8>], external: bool) -> Vec<u8> {
    let mut w = b"\0asm\x01\0\0\0".to_vec();
    section(&mut w, 1, &[1, 0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f]);
    if external {
        section(&mut w, 2, &[1, 1, b'h', 1, b'm', 2, 0, 1]);
    }
    let mut f = leb(functions.len() as u32);
    f.resize(f.len() + functions.len(), 0);
    section(&mut w, 3, &f);
    if !external {
        section(&mut w, 5, &[1, 0, 1]);
    }
    let mut code = leb(functions.len() as u32);
    for s in functions {
        code.extend(leb(s.len() as u32 + 1));
        code.push(0);
        code.extend(s);
    }
    section(&mut w, 10, &code);
    w
}
fn get(s: &mut Vec<u8>, n: u8) {
    s.extend([0x20, n]);
}
fn at(s: &mut Vec<u8>, n: u8) {
    s.extend([0x41, n]);
}
fn store(s: &mut Vec<u8>, base: u8, val: u8, op: u8, offset: u32) -> usize {
    get(s, base);
    get(s, val);
    let o = s.len();
    s.extend([op, 0]);
    s.extend(leb(offset));
    o
}
fn load(s: &mut Vec<u8>, base: u8, offset: u32) {
    get(s, base);
    s.extend([0x28, 0]);
    s.extend(leb(offset));
}
fn guard(s: &mut Vec<u8>) {
    load(s, 0, 16);
    s.push(0x1a);
}
fn end(s: &mut Vec<u8>) {
    at(s, 0);
    s.push(0x0b);
}
fn plain(p: &Program<'_>, a: [u32; 4], fuel: u64) -> (ExecutionOutcome, u64) {
    let (mut state, _) = p.instantiate(100).unwrap();
    let s = state.as_mut().unwrap();
    let o = p.invoke(s, 0, &a.map(WasmVal::I32), fuel).unwrap();
    (o, s.memory.as_ref().unwrap().fnv1a64())
}
fn optimized(p: &mut Executable<'_>, a: [u32; 4], fuel: u64) -> (ExecutionOutcome, u64) {
    let (mut state, _) = p.instantiate(100).unwrap();
    let s = state.as_mut().unwrap();
    let o = p.invoke(s, 0, &a.map(WasmVal::I32), fuel).unwrap();
    (o, s.memory.as_ref().unwrap().fnv1a64())
}
fn parity(w: &[u8], p: &mut Executable<'_>, args: &[[u32; 4]], fuels: &[u64]) {
    let reference = Program::compile(w).unwrap();
    for &a in args {
        for &fuel in fuels {
            assert_eq!(
                plain(&reference, a, fuel),
                optimized(p, a, fuel),
                "args={a:?}, fuel={fuel}"
            );
        }
    }
}
fn mutant<'a>(w: &'a [u8], offset: usize) -> Program<'a> {
    let mut p = Program::compile(w).unwrap();
    let mut f = from_wasm(w).unwrap().remove(0);
    let i = f
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.instructions)
        .find(|i| i.offset == offset)
        .unwrap();
    assert!(i.operation.is_some());
    i.operation = None;
    i.args.clear();
    p.functions[0] = verify(&f).unwrap().lower();
    p
}
#[test]
fn both_successors_overwrite_and_fuel_traps_preserve_intermediate_bytes() {
    let mut s = vec![];
    guard(&mut s);
    let erased = store(&mut s, 0, 1, 0x36, 0);
    get(&mut s, 3);
    s.extend([4, 0x40]);
    store(&mut s, 0, 2, 0x36, 0);
    s.push(5);
    store(&mut s, 0, 3, 0x36, 0);
    s.push(0x0b);
    load(&mut s, 0, 0);
    s.push(0x0b);
    let w = module(&[s], false);
    let mut p = compile(&w).unwrap();
    assert_eq!(p.removals.len(), 1);
    assert_eq!(p.removals[0].offset, erased);
    assert!(!p.removals[0].always);
    let threshold = p.fast_fuel_threshold(0).unwrap();
    let mut rng = SplitMix64::new(0x2a78_249b);
    let mut args = vec![[65516, 31, 90, 0], [65517, 31, 90, 1], [u32::MAX, 7, 8, 0]];
    for _ in 0..16 {
        args.push([
            (rng.next_u64() % 64000) as u32,
            rng.next_u64() as u32,
            rng.next_u64() as u32,
            (rng.next_u64() & 1) as u32,
        ]);
    }
    parity(&w, &mut p, &args, &(0..=threshold + 2).collect::<Vec<_>>());
    let original = Program::compile(&w).unwrap();
    let wrong = mutant(&w, erased);
    let a = [4, 0x77553311, 0xab, 1];
    assert!((0..threshold).any(|fuel| {
        let (o, h) = plain(&original, a, fuel);
        let (m, k) = plain(&wrong, a, fuel);
        matches!(
            o,
            ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                ..
            }
        ) && m == o
            && h != k
    }));
}
#[test]
fn width_and_observation_barriers_distinguish_killed_from_live_bytes() {
    for (write, w_off, read, expected) in [
        (0x36, 0, None, true),
        (0x3b, 0, None, false),
        (0x36, 1, None, false),
        (0x36, 0, Some((0, 4)), true),
        (0x36, 0, Some((0, 3)), false),
        (0x36, 0, Some((3, 0)), false),
    ] {
        let mut s = vec![];
        guard(&mut s);
        let old = store(&mut s, 0, 1, 0x36, 0);
        if let Some((base, off)) = read {
            load(&mut s, base, off);
            s.push(0x1a);
        }
        store(&mut s, 0, 2, write, w_off);
        load(&mut s, 0, 0);
        s.push(0x0b);
        let w = module(&[s], false);
        let mut p = compile(&w).unwrap();
        assert_eq!(
            p.removals.iter().any(|r| r.offset == old),
            expected,
            "{write:x} {w_off} {read:?}"
        );
        parity(
            &w,
            &mut p,
            &[[0, 0x55cc18aa, 0x99, 2], [65517, 1, 2, u32::MAX]],
            &[0, 7, 10, 100],
        );
        if write == 0x3b {
            let a = [0, 0x55cc18aa, 0x99, 2];
            assert_ne!(
                plain(&Program::compile(&w).unwrap(), a, 100),
                plain(&mutant(&w, old), a, 100)
            );
        }
    }
    let mut s = vec![];
    guard(&mut s);
    let kill = store(&mut s, 0, 1, 0x3b, 1);
    store(&mut s, 0, 2, 0x36, 0);
    end(&mut s);
    let w = module(&[s], false);
    assert_eq!(compile(&w).unwrap().removals[0].offset, kill);
}
#[test]
fn retained_exception_and_return_paths_are_observable() {
    for ret in [false, true] {
        let mut s = vec![];
        guard(&mut s);
        store(&mut s, 0, 1, 0x36, 0);
        get(&mut s, 3);
        s.extend([4, 0x40]);
        if ret {
            at(&mut s, 1);
            s.push(0x0f);
        } else {
            at(&mut s, 1);
            get(&mut s, 2);
            s.extend([0x6d, 0x1a]);
        }
        s.push(0x0b);
        store(&mut s, 0, 2, 0x36, 0);
        end(&mut s);
        let w = module(&[s], false);
        let mut p = compile(&w).unwrap();
        assert!(p.removals.is_empty());
        parity(
            &w,
            &mut p,
            &[[3, 0xf0, 0, 1], [3, 0xf3, 7, 1], [0, 0x44, 0, 0]],
            &[7, 15, 99],
        );
        if !ret {
            assert!(matches!(
                optimized(&mut p, [3, 0xfa, 0, 1], 99).0,
                ExecutionOutcome::Trapped {
                    reason: TrapReason::IntegerDivideByZero,
                    ..
                }
            ));
        }
    }
    let mut s = vec![];
    guard(&mut s);
    store(&mut s, 0, 1, 0x36, 0);
    for i in 0..4 {
        get(&mut s, i);
    }
    s.extend([0x10, 1, 0x21, 3]);
    store(&mut s, 0, 2, 0x36, 0);
    get(&mut s, 3);
    s.push(0x0b);
    for callee in [vec![0x20, 0, 0x28, 0, 0, 0x0b], vec![0x00, 0x0b]] {
        let w = module(&[s.clone(), callee], false);
        let mut p = compile(&w).unwrap();
        assert!(p.removals.is_empty());
        parity(&w, &mut p, &[[2, 93, 14, 0]], &[0, 11, 15, 200]);
    }
}
#[test]
fn loop_carried_state_needs_an_iteration_local_proof_at_every_fuel_cut() {
    let mut s = vec![3, 0x40];
    store(&mut s, 1, 2, 0x36, 0);
    let repeated = store(&mut s, 1, 2, 0x36, 0);
    store(&mut s, 1, 3, 0x36, 0);
    get(&mut s, 1);
    at(&mut s, 4);
    s.extend([0x6a, 0x21, 1]);
    get(&mut s, 0);
    at(&mut s, 1);
    s.extend([0x6b, 0x22, 0, 0x0d, 0, 0x0b]);
    end(&mut s);
    let w = module(&[s], false);
    let mut p = compile(&w).unwrap();
    assert!(p.fast_fuel_threshold(0).is_none());
    assert_eq!(
        p.removals
            .iter()
            .map(|r| (r.offset, r.always))
            .collect::<Vec<_>>(),
        vec![(repeated, true)]
    );
    parity(
        &w,
        &mut p,
        &[
            [2, 65528, 9, 10],
            [3, 65528, 29, 10],
            [0, 0, 0xa121, 12],
            [9, 4, 33, 14],
        ],
        &(0..110).collect::<Vec<_>>(),
    );
}
#[test]
fn observable_sites_imported_memory_unsafe_bounds_and_invalid_wasm() {
    let mut s = vec![];
    guard(&mut s);
    let old = store(&mut s, 0, 1, 0x36, 0);
    let fence = s.len();
    s.push(0x01);
    let next = store(&mut s, 0, 2, 0x36, 0);
    end(&mut s);
    let w = module(&[s.clone()], false);
    assert_eq!(compile(&w).unwrap().removals.len(), 1);
    for at in [old, fence, next] {
        let mut opts = Options::default();
        opts.observable.insert((0, at));
        let mut p = compile_with(&w, &opts).unwrap();
        assert!(p.removals.is_empty());
        parity(&w, &mut p, &[[4, 13, 99, 0]], &[0, 7, 300]);
    }
    assert!(compile(&module(&[s], true)).unwrap().removals.is_empty());
    let mut s = vec![];
    store(&mut s, 0, 1, 0x36, 2);
    store(&mut s, 0, 2, 0x36, 2);
    end(&mut s);
    let w = module(&[s], false);
    let mut p = compile(&w).unwrap();
    assert!(p.removals.is_empty());
    parity(
        &w,
        &mut p,
        &[[65531, 8, 9, 0], [u32::MAX, 8, 9, 0]],
        &[3, 4, 100],
    );
    for invalid in [
        vec![0xfe, 0x10, 2, 0, 0x0b],
        vec![0x36, 2, 0, 0x0b],
        vec![0x20, 127, 0x0b],
        vec![0x41, 0, 0x28, 0xff],
    ] {
        assert!(compile(&module(&[invalid], false)).is_err());
    }
    for n in [0, 1, 7, w.len() - 1] {
        assert!(compile(&w[..n]).is_err());
    }
}

#[test]
fn constant_minimum_uses_widened_addresses_and_wider_traps_observe_old_bytes() {
    // Positive signed LEBs for page-end addresses; i32.const -1 is 0x7f.
    for (address, write, offset, remove) in [
        (&[0xfc, 0xff, 3][..], 0x36, 0, true),
        (&[0xff, 0xff, 3][..], 0x36, 0, false),
        (&[0x7f][..], 0x3a, 1, false),
    ] {
        let mut expr = vec![];
        let mut emit = |opcode, val| {
            expr.push(0x41);
            expr.extend(address);
            get(&mut expr, val);
            let pos = expr.len();
            expr.extend([opcode, 0, offset]);
            pos
        };
        let old = emit(0x3a, 1);
        emit(write, 2);
        end(&mut expr);
        let w = module(&[expr], false);
        let mut p = compile(&w).unwrap();
        assert_eq!(p.removals.iter().any(|r| r.offset == old), remove);
        parity(
            &w,
            &mut p,
            &[[0, 0xa7, 0xfa, 0]],
            &(0..15).collect::<Vec<_>>(),
        );
        if address == [0xff, 0xff, 3] {
            let a = [0, 0xa7, 0xfa, 0];
            let (o, h) = optimized(&mut p, a, 200);
            let (m, wrong) = plain(&mutant(&w, old), a, 200);
            assert!(matches!(
                o,
                ExecutionOutcome::Trapped {
                    reason: TrapReason::OutOfBoundsMemoryAccess,
                    ..
                }
            ));
            assert_eq!(m, o);
            assert_ne!(h, wrong);
        }
    }
}
#[test]
fn phi_may_change_address_and_linked_import_keeps_external_memory() {
    let mut s = vec![];
    guard(&mut s);
    store(&mut s, 0, 1, 0x36, 0);
    get(&mut s, 2);
    s.extend([4, 0x40]);
    get(&mut s, 3);
    s.extend([0x21, 0, 0x0b]);
    store(&mut s, 0, 2, 0x36, 0);
    end(&mut s);
    let w = module(&[s.clone()], false);
    let mut p = compile(&w).unwrap();
    assert!(p.removals.is_empty());
    parity(
        &w,
        &mut p,
        &[[3, 44, 0, 100], [3, 44, 1, 100], [3, 44, 1, u32::MAX]],
        &(0..25).collect::<Vec<_>>(),
    );
    let w = module(&[s], true);
    let mut p = compile(&w).unwrap();
    let reference = Program::compile(&w).unwrap();
    fn linker() -> fcmp_ir_interp::Linker {
        let mut l = fcmp_ir_interp::Linker::default();
        l.memory(
            "h",
            "m",
            fcmp_ir_interp::Limits { min: 1, max: None },
            &[(20, &[11, 22, 33, 44])],
        )
        .unwrap();
        l
    }
    let (a, _) = reference.instantiate_with(linker(), 100).unwrap();
    let (b, _) = p.instantiate_with(linker(), 100).unwrap();
    let (mut a, mut b) = (a.unwrap(), b.unwrap());
    for fuel in [5, 9, 200] {
        let args = [3, 44, 1, 20].map(WasmVal::I32);
        assert_eq!(
            reference.invoke(&mut a, 0, &args, fuel).unwrap(),
            p.invoke(&mut b, 0, &args, fuel).unwrap()
        );
        assert_eq!(
            a.memory.as_ref().unwrap().fnv1a64(),
            b.memory.as_ref().unwrap().fnv1a64()
        );
    }
}
