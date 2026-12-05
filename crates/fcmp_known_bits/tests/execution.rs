use fcmp_abi::{ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_instr_scalar::Immediate;
use fcmp_ir_interp::{Opcode, Program};
use fcmp_known_bits::compile;
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::{path::Path, process::Command};
fn fixture() -> Vec<u8> {
    let o = Command::new("wat2wasm")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/known.wat"))
        .arg("--output=-")
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    o.stdout
}
fn count(p: &Program<'_>, id: usize, code: u8) -> usize {
    p.functions[id]
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter_map(|s| s.op.as_ref())
        .filter(|op| matches!(&op.opcode,Opcode::Scalar(i) if i.opcode==code))
        .count()
}
#[test]
fn real_rewrites_keep_source_steps_and_effects() {
    let bytes = fixture();
    let raw = Program::compile(&bytes).unwrap();
    let (opt, s) = compile(&bytes).unwrap();
    assert_eq!((count(&raw, 0, 0x71), count(&opt, 0, 0x71)), (2, 1));
    for (id, code) in [
        (1, 0x49),
        (2, 0x49),
        (5, 0x49),
        (7, 0x49),
        (9, 0x54),
        (10, 0x54),
    ] {
        assert_eq!(
            (count(&raw, id, code), count(&opt, id, code)),
            (1, 0),
            "function {id}"
        )
    }
    for (id, code) in [
        (3, 0x49),
        (4, 0x49),
        (6, 0x6e),
        (6, 0x36),
        (5, 0x3a),
        (5, 0x2d),
    ] {
        assert_eq!(
            count(&opt, id, code),
            1,
            "observable effect or undecidable comparison {id}"
        )
    }
    assert!(s.redundant_ops >= 1 && s.constants >= 6 && s.branches >= 1);
    for (f, g) in raw.functions.iter().zip(&opt.functions) {
        for (b, c) in f.blocks.iter().zip(&g.blocks) {
            assert_eq!(
                b.steps.iter().map(|s| s.offset).collect::<Vec<_>>(),
                c.steps.iter().map(|s| s.offset).collect::<Vec<_>>()
            );
        }
    }
}
#[test]
fn differential_native_bytecode_outcomes_memory_and_fuel_cutoffs() {
    let bytes = fixture();
    let (p, _) = compile(&bytes).unwrap();
    let (mut state, init) = p.instantiate(100).unwrap();
    let st = state.as_mut().unwrap();
    let mut vm = Vm::new(Limits::default());
    assert_eq!(
        init,
        vm.instantiate("m", Module::compile(&bytes).unwrap(), 100)
            .unwrap()
    );
    let mut rng = SplitMix64::new(0x7813a42f);
    let mut probes = 0;
    for row in 0..96 {
        let random = rng.next_u64();
        let x = if row < 6 {
            [0, 1, 31, 32, 0x80000000, u32::MAX][row]
        } else {
            random as u32
        };
        let y = rng.next_u64() as u32;
        let ptr = [0, 17, 65532, 65533, 65535, 65536, u32::MAX][row % 7];
        let v = WasmVal::I32;
        for (id, name, args) in [
            (0, "redundant", vec![v(x)]),
            (1, "unsigned", vec![v(x)]),
            (2, "join", vec![v(x), v(y), v((row % 2) as u32)]),
            (3, "wrap", vec![v(x)]),
            (4, "loop", vec![v((row % 13) as u32), v(y)]),
            (5, "guard", vec![v(x), v(ptr)]),
            (6, "trap", vec![v(x), v(ptr)]),
            (7, "shift", vec![v(x), v(y)]),
            (8, "sext", vec![v(x)]),
            (9, "wide", vec![WasmVal::I64(random)]),
            (10, "zext", vec![v(x)]),
            (11, "ripple", vec![v(x)]),
        ] {
            for fuel in [row as u64 % 27, 250] {
                let baseline = vm.invoke("m", name, &args, fuel).unwrap();
                let out = p.invoke(st, id, &args, fuel).unwrap();
                assert_eq!(out, baseline, "{name} {row} {fuel}");
                assert_eq!(
                    st.memory.as_ref().unwrap().fnv1a64(),
                    vm.memory_digest("m", "mem").unwrap()
                );
                if name == "trap" && row == 0 && fuel == 250 {
                    assert!(matches!(
                        out,
                        ExecutionOutcome::Trapped {
                            reason: TrapReason::IntegerDivideByZero,
                            ..
                        }
                    ))
                }
                probes += 1;
            }
        }
    }
    assert_eq!(probes, 2304);
}
#[test]
fn mutated_unsigned_fold_and_invalid_binaries() {
    let bytes = fixture();
    let (mut p, _) = compile(&bytes).unwrap();
    let mut changed = 0;
    for s in p.functions[1].blocks.iter_mut().flat_map(|b| &mut b.steps) {
        if let Some(op) = &mut s.op {
            if let Opcode::Scalar(i) = &mut op.opcode {
                if i.opcode == 0x41 && i.immediate == Immediate::Bits32(0) {
                    i.immediate = Immediate::Bits32(1);
                    changed += 1
                }
            }
        }
    }
    assert_eq!(changed, 1);
    let (mut state, _) = p.instantiate(10).unwrap();
    let args = [WasmVal::I32(1)];
    let bad = p.invoke(state.as_mut().unwrap(), 1, &args, 100).unwrap();
    let mut vm = Vm::new(Limits::default());
    vm.instantiate("m", Module::compile(&bytes).unwrap(), 10)
        .unwrap();
    let expected = vm.invoke("m", "unsigned", &args, 100).unwrap();
    assert_ne!(expected, bad);
    for n in [0, 1, 7, 9, bytes.len() - 1] {
        assert!(compile(&bytes[..n]).is_err())
    }
    let mut bad = bytes.clone();
    let seq = [0x20, 0, 0x41, 0xff, 0x01, 0x71];
    let at = bad.windows(seq.len()).position(|w| w == seq).unwrap();
    bad[at + 5] = 0x83;
    assert!(compile(&bad).is_err());
}
