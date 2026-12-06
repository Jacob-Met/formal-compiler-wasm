use formal_compiler_wasm::{
    ExecutionOutcome, FuncSig, ValType, WasmVal,
    aarch64, aarch64_emu, elf64,
    interp::Program,
    mem::LinearMemory,
    opt::{Compiler, Context, Linker, OptLevel},
    wat,
    workspace_abi_digest,
};

#[test]
fn end_to_end_ssa_opt_arm64_elf_and_jit_agree() {
    assert_ne!(workspace_abi_digest(), 0);
    let wasm = wat::assemble(
        r#"(module (func (export "calc") (param i32) (result i32)
             local.get 0 i32.const 4 i32.mul i32.const 10 i32.add))"#,
    )
    .unwrap();

    let ctx = Context {
        types: vec![FuncSig::new(vec![ValType::I32], vec![ValType::I32])],
        functions: vec![0],
        memory_count: 0,
        ..Context::default()
    };
    let compiler = Compiler::compile(&wasm, &[ctx], OptLevel::O2).unwrap();
    let (exe, rep) = compiler.executable().unwrap();
    assert!(rep.rounds >= 1);

    let (opt_state, _) = exe.instantiate(Linker::default(), 5_000).unwrap();
    let mut opt_state = opt_state.unwrap();
    let ir_prog = Program::compile(&wasm).unwrap();
    let (ir_state, _) = ir_prog.instantiate(5_000).unwrap();
    let mut ir_state = ir_state.unwrap();

    let arm_code = aarch64::compile_scalar(&wasm).unwrap();
    assert!(!arm_code[0].is_empty());
    let elf = elf64::emit_arm64_leaves(&wasm).unwrap();
    assert_eq!(&elf[0..4], b"\x7fELF");

    let args = [WasmVal::I32(9)];
    let want = ir_prog.invoke(&mut ir_state, 0, &args, 500).unwrap();
    let got_opt = exe.invoke(&mut opt_state, 0, &args, 500).unwrap();
    assert_eq!(got_opt, want);

    let mut mem = LinearMemory::new(0, Some(0)).unwrap();
    let got_arm = aarch64_emu::scalar_leaf(&wasm, 0, &args, 500, &mut mem).unwrap();
    assert_eq!(got_arm, want);

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let jit = formal_compiler_wasm::x64_jit::JitModule::compile(&wasm).unwrap();
        let mut inst = jit.instantiate().unwrap();
        let got_jit = inst.invoke(0, &args, 500).unwrap();
        assert_eq!(got_jit, want);
    }

    assert!(matches!(
        want,
        ExecutionOutcome::Values { ref results, .. } if results == &[WasmVal::I32(46)]
    ));
}
