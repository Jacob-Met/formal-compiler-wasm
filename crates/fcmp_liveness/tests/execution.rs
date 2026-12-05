use fcmp_abi::{ExecutionOutcome, SplitMix64, TargetIsa, WasmVal};
use fcmp_ir_interp::Program;
use fcmp_liveness::{analyze, analyze_module, Analysis};
use fcmp_mach_ir::{MachFunc, Opcode};
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::{path::Path, process::Command};

fn fixture() -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../fcmp_ir_interp/tests/reference.wat");
    let output = Command::new("wat2wasm")
        .arg(path)
        .arg("--output=-")
        .output()
        .unwrap();
    assert!(output.status.success());
    output.stdout
}

fn executable<'a>(bytes: &'a [u8], functions: &[(MachFunc, Analysis)]) -> Program<'a> {
    let mut program = Program::compile(bytes).unwrap();
    program.functions = functions
        .iter()
        .map(|(f, _)| fcmp_ssa_ir::verify(&f.to_ssa().unwrap()).unwrap().lower())
        .collect();
    program
}

#[test]
fn analyzed_module_matches_independent_vm_after_each_invocation() {
    let bytes = fixture();
    for target in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let functions = analyze_module(&bytes, target).unwrap();
        let program = executable(&bytes, &functions);
        let (state, start) = program.instantiate(200).unwrap();
        let mut state = state.unwrap();
        let mut vm = Vm::new(Limits::default());
        assert_eq!(
            vm.instantiate("m", Module::compile(&bytes).unwrap(), 200)
                .unwrap(),
            start
        );
        let mut check = |idx, name, args: &[u32], fuel| {
            let args: Vec<_> = args.iter().copied().map(WasmVal::I32).collect();
            let actual = program.invoke(&mut state, idx, &args, fuel).unwrap();
            assert_eq!(
                actual,
                vm.invoke("m", name, &args, fuel).unwrap(),
                "{target:?} {name} {args:?} {fuel}"
            );
            assert_eq!(
                state.memory.as_ref().unwrap().fnv1a64(),
                vm.memory_digest("m", "mem").unwrap()
            );
        };
        let mut rng = SplitMix64::new(0x79cd0c6);
        for k in 0..32 {
            let x = rng.next_u64() as u32;
            let y = rng.next_u64() as u32;
            let ptr = if k % 8 == 0 { 65535 } else { x % 65530 };
            for fuel in [k % 11, 250] {
                check(3, "mix", &[x, y, (k % 7) as u32], fuel);
                check(4, "branch", &[(x % 5), y], fuel);
                check(7, "memop", &[ptr, x], fuel);
                check(5, "div", &[x, if k % 4 == 0 { 0 } else { y }], fuel);
            }
        }
    }
}

#[test]
fn one_typed_operand_mutation_changes_liveness_and_execution() {
    let bytes = fixture();
    for target in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let mut functions = analyze_module(&bytes, target).unwrap();
        let run = |fs: &[(MachFunc, Analysis)]| {
            let p = executable(&bytes, fs);
            let mut state = p.instantiate(100).unwrap().0.unwrap();
            match p
                .invoke(&mut state, 5, &[WasmVal::I32(9), WasmVal::I32(3)], 100)
                .unwrap()
            {
                ExecutionOutcome::Values {
                    results,
                    remaining_fuel,
                } => (results, remaining_fuel),
                unexpected => panic!("{unexpected:?}"),
            }
        };
        let before = run(&functions);
        let (f, a) = &mut functions[5];
        let (b,k)=f.blocks.iter().enumerate().find_map(|(b,bb)|bb.insts.iter().position(|inst|
            matches!(inst.operation.and_then(|op|f.opcode(op)),Some(Opcode::Scalar(s)) if s.opcode==0x6d)
        ).map(|k|(b,k))).unwrap();
        let inst = &mut f.blocks[b].insts[k];
        let numerator = inst.operands[0].value;
        let divisor = inst.operands[1].value;
        let input = a.blocks[b].steps[k].input;
        assert!(a.points[input].occupied.contains(&divisor));
        assert!(a.interference.interferes(numerator, divisor));
        inst.operands[1].value = numerator;
        *a = analyze(f).unwrap();
        assert!(!a.points[input].occupied.contains(&divisor));
        assert!(!a.interference.interferes(numerator, divisor));
        let after = run(&functions);
        assert_eq!(before.0, vec![WasmVal::I32(3)]);
        assert_eq!(after.0, vec![WasmVal::I32(1)]);
        assert_eq!(before.1, after.1);
    }
}
