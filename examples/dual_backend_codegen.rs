//! Dual-backend WebAssembly compilation to `AArch64` machine code, relocatable
//! `ELF64` object bytes, and native `x86_64` JIT execution, cross-checked for
//! bit-exact semantic and fuel agreement.
//!
//! Run with:
//!   cargo run --locked --example dual_backend_codegen

use formal_compiler_wasm::{
    ExecutionOutcome, WasmVal,
    aarch64, aarch64_emu, elf64,
    interp::Program,
    mem::LinearMemory,
    wat,
};

const HASH_WAT: &str = "(module
  (func (export \"mix32\") (param i32) (result i32)
    local.get 0
    i32.const 1664525
    i32.mul
    i32.const 1013904223
    i32.add
    local.tee 0
    local.get 0
    i32.const 65535
    i32.and
    i32.xor))";

fn main() {
    let wasm = wat::assemble(HASH_WAT).expect("assemble WAT");

    let ir_prog = Program::compile(&wasm).expect("compile reference IR");
    let (ir_state, _) = ir_prog.instantiate(10_000).expect("instantiate IR");
    let mut ir_state = ir_state.expect("live IR state");

    let arm64_funcs = aarch64::compile_scalar(&wasm).expect("emit AArch64 scalar machine code");
    let elf_bytes = elf64::emit_arm64_leaves(&wasm).expect("emit AArch64 ELF64 object");
    assert_eq!(&elf_bytes[0..4], b"\x7fELF");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    let jit = formal_compiler_wasm::x64_jit::JitModule::compile(&wasm).expect("compile x86_64 JIT");

    let mut sample_out = 0_u32;
    for &seed in &[0_u32, 1, 42, 0xDEAD_BEEF, u32::MAX] {
        let args = [WasmVal::I32(seed)];
        let ir_out = ir_prog.invoke(&mut ir_state, 0, &args, 1_000).expect("IR invoke");

        let mut arm_mem = LinearMemory::new(0, Some(0)).expect("empty linear mem");
        let arm_out = aarch64_emu::scalar_leaf(&wasm, 0, &args, 1_000, &mut arm_mem)
            .expect("AArch64 emulator invoke");
        assert_eq!(arm_out, ir_out, "AArch64 vs IR mismatch for seed={seed:#x}");

        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let mut inst = jit.instantiate().expect("instantiate x86_64 JIT");
            let jit_out = inst.invoke(0, &args, 1_000).expect("x86_64 JIT invoke");
            assert_eq!(jit_out, ir_out, "x86_64 JIT vs IR mismatch for seed={seed:#x}");
        }

        if seed == 42 {
            if let ExecutionOutcome::Values { ref results, .. } = ir_out {
                if let WasmVal::I32(v) = results[0] {
                    sample_out = v;
                }
            }
        }
    }

    println!(
        "wasm_bytes={} aarch64_code_bytes={} elf64_object_bytes={}",
        wasm.len(),
        arm64_funcs[0].len(),
        elf_bytes.len()
    );
    println!("mix32(42)={sample_out:#010x} cross_isa_equivalence=exact");
}
