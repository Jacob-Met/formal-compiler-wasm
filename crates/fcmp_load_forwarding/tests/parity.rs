use fcmp_abi::{ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_ir_interp::{Opcode, Program};
use fcmp_load_forwarding::compile;
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::{path::Path, process::Command};

fn fixture() -> Vec<u8> {
    let o = Command::new("wat2wasm")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/access.wat"))
        .arg("--output=-")
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    o.stdout
}
fn count(p: &Program<'_>, i: usize, lo: u8, hi: u8) -> usize {
    p.functions[i]
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter_map(|s| s.op.as_ref())
        .filter(|op| matches!(&op.opcode,Opcode::Scalar(a) if (lo..=hi).contains(&a.opcode)))
        .count()
}
#[test]
fn conservative_clobbers_and_actual_eliminations() {
    let bytes = fixture();
    let base = Program::compile(&bytes).unwrap();
    let (p, stats) = compile(&bytes).unwrap();
    for (i, expected) in [
        (0, 0),
        (1, 0),
        (2, 1),
        (4, 1),
        (5, 1),
        (6, 1),
        (7, 1),
        (8, 0),
        (9, 1),
        (10, 1),
        (11, 0),
        (12, 1),
        (13, 1),
        (14, 1),
    ] {
        assert_eq!(count(&p, i, 0x28, 0x35), expected, "function {i}");
    }
    assert!(stats.redundant_loads >= 1 && stats.slices >= 2 && stats.forwarded_stores >= 4);
    assert_eq!(count(&p, 0, 0x76, 0x76), 1);
    assert_eq!(count(&p, 0, 0x71, 0x71), 1);
    for (a, b) in p.functions.iter().zip(&base.functions) {
        for (a, b) in a.blocks.iter().zip(&b.blocks) {
            assert_eq!(
                a.steps.iter().map(|s| s.offset).collect::<Vec<_>>(),
                b.steps.iter().map(|s| s.offset).collect::<Vec<_>>()
            );
        }
    }
}
#[test]
fn exact_outcomes_and_memory_against_independent_bytecode() {
    let bytes = fixture();
    let (p, _) = compile(&bytes).unwrap();
    let mut rng = SplitMix64::new(0xe67c3381);
    let mut probes = 0;
    for i in 0..24 {
        let (state, init) = p.instantiate(50).unwrap();
        let mut st = state.unwrap();
        let mut vm = Vm::new(Limits::default());
        assert_eq!(
            init,
            vm.instantiate("m", Module::compile(&bytes).unwrap(), 50)
                .unwrap()
        );
        let random = rng.next_u64();
        let v = random as u32;
        let ptr = [
            0,
            19,
            65528,
            65531,
            65532,
            65533,
            65534,
            65535,
            u32::MAX,
            (v % 65520),
        ][i % 10];
        let q = if i % 2 == 0 {
            ptr.wrapping_add(1)
        } else {
            ptr.wrapping_add(8)
        };
        let c = i as u32 % 2;
        let w = WasmVal::I32;
        for (idx, name, args) in [
            (0, "slice", vec![w(ptr), w(v)]),
            (1, "diamond", vec![w(ptr), w(v), w(c)]),
            (2, "clobber", vec![w(ptr), w(v), w(q)]),
            (4, "call", vec![w(ptr), w(v)]),
            (5, "repeat", vec![w(ptr)]),
            (6, "partial", vec![w(ptr), w(v)]),
            (7, "branch", vec![w(ptr), w(v), w(c)]),
            (8, "mixed", vec![w(ptr), WasmVal::I64(random)]),
            (9, "loop", vec![w(ptr), w(v), w(3)]),
            (10, "top", vec![w(v)]),
            (11, "absolute", vec![w(v)]),
            (12, "overlap", vec![w(ptr), w(v), w(c)]),
            (13, "uncovered", vec![w(ptr), w(v)]),
            (14, "mutable_addr", vec![w(ptr), w(v), w(3)]),
        ] {
            for fuel in [i as u64 % 16, 100] {
                let expected = vm.invoke("m", name, &args, fuel).unwrap();
                let observed = p.invoke(&mut st, idx, &args, fuel).unwrap();
                assert_eq!(observed, expected, "{name}, args={args:?}, fuel={fuel}");
                assert_eq!(
                    st.memory.as_ref().unwrap().fnv1a64(),
                    vm.memory_digest("m", "mem").unwrap(),
                    "{name}, fuel={fuel}"
                );
                if name == "top" && fuel == 100 {
                    assert!(matches!(
                        observed,
                        ExecutionOutcome::Trapped {
                            reason: TrapReason::OutOfBoundsMemoryAccess,
                            ..
                        }
                    ));
                }
                probes += 1;
            }
        }
    }
    assert_eq!(probes, 672);
}
#[test]
fn wrong_byte_shift_fails_oracle_and_invalid_binary_returns_error() {
    let bytes = fixture();
    let (mut p, _) = compile(&bytes).unwrap();
    let mut changed = 0;
    for step in p.functions[0].blocks.iter_mut().flat_map(|b| &mut b.steps) {
        if let Some(op) = &mut step.op {
            if let Opcode::Scalar(i) = &mut op.opcode {
                if i.opcode == 0x76 {
                    i.opcode = 0x74;
                    changed += 1;
                }
            }
        }
    }
    assert_eq!(changed, 1);
    let (mut state, _) = p.instantiate(50).unwrap();
    let args = [WasmVal::I32(0), WasmVal::I32(0x12345678)];
    let mut vm = Vm::new(Limits::default());
    vm.instantiate("m", Module::compile(&bytes).unwrap(), 50)
        .unwrap();
    let good = vm.invoke("m", "slice", &args, 50).unwrap();
    let mutant = p.invoke(state.as_mut().unwrap(), 0, &args, 50).unwrap();
    assert!(matches!(&good,ExecutionOutcome::Values{results,..} if results==&[WasmVal::I32(0x56)]));
    assert_ne!(good, mutant);
    for n in [0, 1, 5, 9, bytes.len() - 1] {
        assert!(compile(&bytes[..n]).is_err())
    }
    let mut mistyped = bytes.clone();
    let signature = [0x20, 0, 0x20, 1, 0x36, 2, 0];
    let start = mistyped
        .windows(signature.len())
        .position(|w| w == signature)
        .unwrap();
    mistyped[start + 4] = 0x37;
    assert!(compile(&mistyped).is_err());
}
