//! Assemble WAT, run the multi-pass SSA optimization pipeline (`O0`..`O2`),
//! inspect pass checkpoints, and verify exact semantic + fuel equivalence.
//!
//! Run with:
//!   cargo run --locked --example ssa_pipeline_inspect

use formal_compiler_wasm::{
    FuncSig, ValType, WasmVal,
    interp::Program,
    opt::{Compiler, Context, Linker, OptLevel},
    wat,
};

const KERNEL_WAT: &str = "(module
  (func (export \"poly_loop\") (param i32) (result i32)
    (local i32 i32)
    i32.const 0
    local.set 1
    i32.const 0
    local.set 2
    block
      loop
        local.get 1
        i32.const 16
        i32.ge_s
        br_if 1
        local.get 2
        local.get 0
        i32.const 8
        i32.mul
        i32.const 3
        i32.const 5
        i32.add
        i32.const 8
        i32.sub
        i32.add
        local.get 0
        i32.const 8
        i32.mul
        i32.add
        local.set 2
        local.get 1
        i32.const 1
        i32.add
        local.set 1
        br 0
      end
    end
    local.get 2))";

fn main() {
    let wasm = wat::assemble(KERNEL_WAT).expect("assemble WAT");
    let baseline = Program::compile(&wasm).expect("compile baseline IR");

    let ctx = Context {
        types: vec![FuncSig::new(vec![ValType::I32], vec![ValType::I32])],
        functions: vec![0],
        memory_count: 0,
        ..Context::default()
    };
    let contexts = vec![ctx];

    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
        let compiler = Compiler::compile(&wasm, &contexts, level).expect("compile SSA pipeline");
        let (exe, report) = compiler.executable().expect("lower optimized SSA");
        let ops_before = report.checkpoints.first().map(|c| c.operations).unwrap_or(0);
        let ops_after = report.checkpoints.last().map(|c| c.operations).unwrap_or(0);

        let (opt_state, _) = exe.instantiate(Linker::default(), 10_000).expect("init opt");
        let (ref_state, _) = baseline.instantiate(10_000).expect("init baseline");
        let mut opt_state = opt_state.expect("live opt state");
        let mut ref_state = ref_state.expect("live baseline state");

        for &input in &[0_i32, 1, 7, -3, 1024] {
            let args = [WasmVal::I32(input as u32)];
            let got = exe.invoke(&mut opt_state, 0, &args, 5_000).expect("opt invoke");
            let want = baseline.invoke(&mut ref_state, 0, &args, 5_000).expect("ref invoke");
            assert_eq!(got, want, "mismatch at {level:?} input={input}");
        }

        println!(
            "level={level:?} rounds={} ops={}->{} consts={} gvn={} strength_red={} licm_hoisted={}",
            report.rounds,
            ops_before,
            ops_after,
            report.constants,
            report.commoned,
            report.strength_reduced,
            report.hoisted,
        );
    }
}
