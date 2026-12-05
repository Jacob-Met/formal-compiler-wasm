use fcmp_fuel_insert::*;
use fcmp_ir_interp::{GlobalType, Linker, Program, Value as RuntimeValue};
use std::{path::Path, process::Command};
fn binary() -> Vec<u8> {
    let r = Command::new("wat2wasm")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/start.wat"))
        .arg("--output=-")
        .output()
        .unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    r.stdout
}
fn bindings() -> Linker {
    let mut l = Linker::default();
    l.global(
        "env",
        "offset",
        GlobalType {
            value: ValType::I64,
            mutable: false,
        },
        RuntimeValue::Bits(WasmVal::I64(1000)),
    )
    .unwrap();
    l
}
fn ctx() -> Context {
    Context {
        types: vec![
            FuncSig::new(vec![], vec![]),
            FuncSig::new(vec![ValType::I32], vec![ValType::I32]),
        ],
        functions: vec![0, 1],
        globals: vec![
            fcmp_instr_scalar::Global {
                value: ValType::I64,
                mutable: false,
            },
            fcmp_instr_scalar::Global {
                value: ValType::I32,
                mutable: true,
            },
        ],
        memory_count: 1,
        ..Context::default()
    }
}
#[test]
fn start_uses_source_budget_and_traps_remain_distinct_across_invocations() {
    let bytes = binary();
    let module = CompilerModule::compile(&bytes, &[ctx(), ctx()]).unwrap();
    let exe = module.executable().unwrap();
    let original = Program::compile(&bytes).unwrap();
    for start_fuel in 0..=5 {
        let (actual, a) = exe.instantiate(bindings(), start_fuel).unwrap();
        let (reference, b) = original.instantiate_with(bindings(), start_fuel).unwrap();
        assert_eq!(a, b);
        assert_eq!(actual.is_some(), reference.is_some());
        if let (Some(mut s), Some(mut sref)) = (actual, reference) {
            for amount in 0..=8 {
                for n in [1, 0, 1] {
                    let args = [WasmVal::I32(n)];
                    assert_eq!(
                        exe.invoke(&mut s, 1, &args, amount).unwrap(),
                        original.invoke(&mut sref, 1, &args, amount).unwrap()
                    );
                }
            }
        }
    }
}
#[test]
fn consumer_pass_operates_on_the_executed_ssa_function() {
    let bytes = binary();
    let module = CompilerModule::compile(&bytes, &[ctx(), ctx()]).unwrap();
    let mut exe = module.executable().unwrap();
    let start = &mut exe.functions_mut()[0];
    let mut changed = 0;
    for step in start.blocks.iter_mut().flat_map(|b| &mut b.steps) {
        if let Some(Operation {
            opcode: Opcode::Scalar(i),
            ..
        }) = &mut step.op
        {
            if i.opcode == 0x41 && i.immediate == fcmp_instr_scalar::Immediate::Bits32(7) {
                i.immediate = fcmp_instr_scalar::Immediate::Bits32(12);
                changed += 1;
            }
        }
    }
    assert_eq!(changed, 1);
    let (state, start) = exe.instantiate(bindings(), 3).unwrap();
    assert_eq!(
        start,
        ExecutionOutcome::Values {
            results: vec![],
            remaining_fuel: 0
        }
    );
    assert!(
        matches!(exe.invoke(&mut state.unwrap(),1,&[WasmVal::I32(0)],20).unwrap(),ExecutionOutcome::Values{results,..} if results==vec![WasmVal::I32(12)])
    );
}
