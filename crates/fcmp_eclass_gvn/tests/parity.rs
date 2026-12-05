use fcmp_abi::{ExecutionOutcome, SplitMix64, WasmVal};
use fcmp_eclass_gvn::compile;
use fcmp_ir_interp::{Opcode, Program};
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::{path::Path, process::Command};

fn assemble(name: &str) -> Vec<u8> {
    let output = Command::new("wat2wasm")
        .arg(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests")
                .join(name),
        )
        .arg("--output=-")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn count(p: &Program<'_>, function: usize, scalar: u8) -> usize {
    p.functions[function]
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter_map(|s| s.op.as_ref())
        .filter(|op| matches!(&op.opcode, Opcode::Scalar(i) if i.opcode == scalar))
        .count()
}

#[test]
fn siblings_retire_and_dominators_survive_across_loop_edges() {
    let bytes = assemble("gvn.wat");
    let before = Program::compile(&bytes).unwrap();
    let (after, removed) = compile(&bytes).unwrap();
    assert_eq!((count(&before, 0, 0x6a), count(&after, 0, 0x6a)), (4, 3));
    assert_eq!((count(&before, 6, 0x6a), count(&after, 6, 0x6a)), (3, 2));
    assert_eq!(count(&after, 1, 0x28), 2, "load across a store");
    assert_eq!(count(&after, 1, 0x36), 1);
    assert_eq!(
        count(&after, 3, 0x23),
        3,
        "two mutable plus one immutable read"
    );
    assert_eq!(count(&after, 3, 0x10), 1);
    assert_eq!(count(&after, 4, 0x6d), 2, "both trapping divisions survive");
    assert_eq!(count(&after, 7, 0x6b), 2, "subtraction is ordered");
    let simd = |p: &Program<'_>, code| {
        p.functions[5]
            .blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter_map(|s| s.op.as_ref())
            .filter(|op| matches!(&op.opcode, Opcode::Simd(i) if i.opcode() == code))
            .count()
    };
    assert_eq!((simd(&before, 0xae), simd(&after, 0xae)), (2, 1));
    assert_eq!(simd(&after, 0x1b), 2, "different lane immediates");
    let active = |p: &Program<'_>| {
        p.functions
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.steps)
            .filter(|s| s.op.is_some())
            .count()
    };
    assert_eq!(active(&before) - active(&after), removed);
    assert!(removed >= 8);
    println!(
        "live operations {} -> {}, {} eliminated",
        active(&before),
        active(&after),
        removed
    );
    for (source, result) in before.functions.iter().zip(&after.functions) {
        let offsets = |f: &fcmp_ir_interp::FuncIr| {
            f.blocks
                .iter()
                .map(|b| b.steps.iter().map(|s| s.offset).collect::<Vec<_>>())
                .collect::<Vec<_>>()
        };
        assert_eq!(offsets(source), offsets(result));
    }
}

#[test]
fn imported_global_index_space_respects_declared_mutability() {
    let bytes = assemble("imports.wat");
    let before = Program::compile(&bytes).unwrap();
    let (after, removed) = compile(&bytes).unwrap();
    assert_eq!((count(&before, 0, 0x23), count(&after, 0, 0x23)), (6, 4));
    assert_eq!(removed, 2);
}

#[test]
fn optimized_interpreter_matches_independent_bytecode_outcomes_and_memory() {
    let bytes = assemble("gvn.wat");
    let (program, _) = compile(&bytes).unwrap();
    let (state, init) = program.instantiate(100).unwrap();
    let mut state = state.unwrap();
    let mut vm = Vm::new(Limits::default());
    assert_eq!(
        init,
        vm.instantiate("m", Module::compile(&bytes).unwrap(), 100)
            .unwrap()
    );
    let mut rng = SplitMix64::new(0x47564e);
    let mut calls = 0;
    for k in 0..128 {
        let a = rng.next_u64() as u32;
        let b = rng.next_u64() as u32;
        let n = k % 5;
        let addr = [0, 1, 65532, 65533, u32::MAX, b % 65533][k as usize % 6];
        let mut check = |index, export, raw: &[u32], fuel| {
            let args: Vec<_> = raw.iter().copied().map(WasmVal::I32).collect();
            let observed = program.invoke(&mut state, index, &args, fuel).unwrap();
            let expected = vm.invoke("m", export, &args, fuel).unwrap();
            assert_eq!(observed, expected, "{export} input={raw:?} fuel={fuel}");
            calls += 1;
        };
        for fuel in [u64::from(k % 20), 100] {
            check(0, "diamond", &[a, b, k % 2], fuel);
            check(1, "memory", &[a, b, addr], fuel);
            check(3, "globals", &[], fuel);
            check(4, "trap", &[a, if n == 0 { 0 } else { b }], fuel);
            check(4, "trap", &[1 << 31, u32::MAX], fuel);
            check(5, "lanes", &[a, b], fuel);
            check(6, "loop", &[a, b, n], fuel);
            check(7, "ordered", &[a, b], fuel);
            check(
                8,
                "dispatch",
                &[a, if n == 0 { 0u32.wrapping_sub(a) } else { b }],
                fuel,
            );
        }
        assert_eq!(
            state.memory.as_ref().unwrap().fnv1a64(),
            vm.memory_digest("m", "mem").unwrap()
        );
    }
    assert_eq!(calls, 2304);
}

#[test]
fn a_single_removed_live_store_changes_the_observed_memory_and_result() {
    let bytes = assemble("gvn.wat");
    let (mut mutant, _) = compile(&bytes).unwrap();
    let step = mutant.functions[1].blocks.iter_mut().flat_map(|b| &mut b.steps)
        .find(|s| matches!(s.op.as_ref().map(|o| &o.opcode), Some(Opcode::Scalar(i)) if i.opcode == 0x36))
        .unwrap();
    step.op = None;
    let mut state = mutant.instantiate(100).unwrap().0.unwrap();
    let mut vm = Vm::new(Limits::default());
    vm.instantiate("m", Module::compile(&bytes).unwrap(), 100)
        .unwrap();
    let args = [WasmVal::I32(3), WasmVal::I32(5), WasmVal::I32(4)];
    let result = mutant.invoke(&mut state, 1, &args, 100).unwrap();
    let expected = vm.invoke("m", "memory", &args, 100).unwrap();
    assert!(matches!(expected, ExecutionOutcome::Values { .. }));
    assert_ne!(result, expected);
    assert_ne!(
        state.memory.unwrap().fnv1a64(),
        vm.memory_digest("m", "mem").unwrap()
    );
}

#[test]
fn malformed_wasm_returns_errors() {
    let bytes = assemble("gvn.wat");
    for n in 0..8 {
        assert!(compile(&bytes[..n]).is_err());
    }
    for drop in 1..48 {
        assert!(compile(&bytes[..bytes.len() - drop]).is_err());
    }
    // Replacing the first i32.add with f32.add preserves all binary lengths.
    let mut mistyped = bytes;
    let at = mistyped
        .windows(5)
        .position(|s| s == [0x20, 0, 0x20, 1, 0x6a])
        .unwrap();
    mistyped[at + 4] = 0x92;
    assert!(compile(&mistyped).is_err());
}
