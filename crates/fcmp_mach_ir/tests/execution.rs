use fcmp_abi::{ExecutionOutcome, SplitMix64, TargetIsa, WasmVal};
use fcmp_ir_interp::Program;
use fcmp_mach_ir::{from_wasm, MachFunc, Opcode};
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::{path::Path, process::Command};
const TARGETS: [TargetIsa; 2] = [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon];
fn binary() -> Vec<u8> {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../fcmp_ir_interp/tests/reference.wat");
    let out = Command::new("wat2wasm")
        .arg(fixture)
        .arg("--output=-")
        .output()
        .unwrap();
    assert!(out.status.success());
    out.stdout
}
fn program<'a>(bytes: &'a [u8], machine: &[MachFunc]) -> Program<'a> {
    let mut p = Program::compile(bytes).unwrap();
    p.functions = machine
        .iter()
        .map(|m| {
            let recovered = m.to_ssa().unwrap();
            fcmp_ssa_ir::verify(&recovered).unwrap().lower()
        })
        .collect();
    p
}
#[test]
fn both_targets_match_stack_vm_for_effects_parallel_edges_calls_traps_and_fuel() {
    let bytes = binary();
    for target in TARGETS {
        let mach = from_wasm(&bytes, target).unwrap();
        let p = program(&bytes, &mach);
        let (state, start) = p.instantiate(150).unwrap();
        let mut state = state.unwrap();
        let mut vm = Vm::new(Limits::default());
        assert_eq!(
            start,
            vm.instantiate("m", Module::compile(&bytes).unwrap(), 150)
                .unwrap()
        );
        let mut rng = SplitMix64::new(0xA1B278);
        let mut trial = |idx, name, args: &[u32], fuel| {
            let vals = args.iter().copied().map(WasmVal::I32).collect::<Vec<_>>();
            let actual = p.invoke(&mut state, idx, &vals, fuel).unwrap();
            let expected = vm.invoke("m", name, &vals, fuel).unwrap();
            assert_eq!(
                actual, expected,
                "{target:?}: {name}({args:?}), fuel={fuel}"
            );
            assert_eq!(
                state.memory.as_ref().unwrap().fnv1a64(),
                vm.memory_digest("m", "mem").unwrap()
            );
        };
        for k in 0..32 {
            let x = rng.next_u64() as u32;
            let y = rng.next_u64() as u32;
            let place = if k % 4 == 0 { 65532 } else { x % 64000 };
            for fuel in [k % 9, 10, 400] {
                trial(3, "mix", &[x, y, (k % 7) as u32], fuel);
                trial(4, "branch", &[(k % 5) as u32, y], fuel);
                trial(7, "memop", &[place, y], fuel);
                trial(10, "simd", &[place, x], fuel);
                trial(11, "indirect", &[(k % 4) as u32, x], fuel);
            }
        }
        for &(a, b) in &[(0, 0), (1 << 31, u32::MAX), (u32::MAX, 1), (77, 3)] {
            for fuel in 0..=7 {
                trial(5, "div", &[a, b], fuel)
            }
        }
    }
}
#[test]
fn changed_machine_input_changes_execution() {
    let bytes = binary();
    let args = [WasmVal::I32(9), WasmVal::I32(3)];
    for target in TARGETS {
        let mut mach = from_wasm(&bytes, target).unwrap();
        let p = program(&bytes, &mach);
        let mut state = p.instantiate(100).unwrap().0.unwrap();
        let before = p.invoke(&mut state, 5, &args, 100).unwrap();
        let f = &mut mach[5];
        let where_div=f.blocks.iter().enumerate().find_map(|(b,block)|{
            block.insts.iter().position(|i|matches!(i.operation.and_then(|n|f.opcode(n)),Some(Opcode::Scalar(s)) if s.opcode==0x6d)).map(|i|(b,i))
        }).unwrap();
        let ops = &mut f.blocks[where_div.0].insts[where_div.1].operands;
        let (lhs, rhs) = (ops[0].value, ops[1].value);
        ops[0].value = rhs;
        ops[1].value = lhs;
        let p = program(&bytes, &mach);
        let mut state = p.instantiate(100).unwrap().0.unwrap();
        let after = p.invoke(&mut state, 5, &args, 100).unwrap();
        let value = |o: ExecutionOutcome| match o {
            ExecutionOutcome::Values {
                results,
                remaining_fuel,
            } => (results, remaining_fuel),
            _ => panic!("unexpected trap"),
        };
        let before = value(before);
        let after = value(after);
        assert_eq!(before.0, [WasmVal::I32(3)]);
        assert_eq!(after.0, [WasmVal::I32(0)]);
        assert_eq!(before.1, after.1);
    }
}
#[test]
fn malformed_and_ill_typed_inputs_return_frontend_error_and_never_lower() {
    // () -> i32 returning i32.const 1.
    let valid = [
        0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 127, 3, 2, 1, 0, 10, 6, 1, 4, 0, 65, 1, 11,
    ];
    let mut trials = vec![vec![], valid[..7].to_vec(), valid[..26].to_vec()];
    for (index, byte) in [
        (0, 1),
        (4, 7),
        (14, 0xff),
        (18, 1),
        (22, 5),
        (23, 1),
        (24, 66),
        (24, 0xfe),
        (26, 0x05),
    ] {
        let mut bad = valid.to_vec();
        bad[index] = byte;
        trials.push(bad);
    }
    for target in TARGETS {
        assert_eq!(from_wasm(&valid, target).unwrap().len(), 1);
        for bytes in &trials {
            let error = fcmp_ssa_ir::from_wasm(bytes).unwrap_err();
            assert_eq!(from_wasm(bytes, target).unwrap_err(), error);
            assert!(Module::compile(bytes).is_err());
        }
    }
}
