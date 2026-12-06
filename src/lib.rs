//! Optimizing WebAssembly-to-`x86_64` and `AArch64` block-argument SSA compiler
//! in Rust, paired with 16 zero-`sorry` Lean 4 proof modules in `formal_specs/`.
//!
//! # Pipeline Stages
//!
//! - [`wat`] (`fcmp_wat_encoder`): Text-format (`.wat`) assembler and binary module builder.
//! - [`frontend`] (`fcmp_cfg_lifter`): Structured WebAssembly control-flow lifter into
//!   block-argument SSA form ([`ssa`]).
//! - [`opt`] (`fcmp_opt_pipeline`): Fixed-point optimization pipeline combining fuel
//!   instrumentation, sparse conditional constant propagation (`SCCP`), bitvector
//!   `InstCombine`, e-class `GVN`, strength reduction, `LICM`, and critical-edge splitting.
//! - [`interp`] (`fcmp_ir_interp`) & [`tv_smt`] (`fcmp_tv_smt_checker`): Reference IR
//!   interpreter and SMT/symbolic translation validation oracle.
//! - [`regalloc`] (`fcmp_irc_regalloc`) & [`mach`] (`fcmp_mach_ir`): Target-independent
//!   machine IR and Iterated Register Coalescing (`IRC`) allocator.
//! - [`x86_64`] (`fcmp_emit_x64`), [`aarch64`] (`fcmp_emit_arm64`), [`aarch64_emu`]
//!   (`fcmp_arm64_emu`), [`elf64`] (`fcmp_elf64_writer`), and `x64_jit` (`fcmp_x64_jit_exec`
//!   on `x86_64` Linux): Dual native code generators, ELF64 object writer, user-space
//!   AArch64 machine-code emulator, and `mmap`/`mprotect` `x86_64` JIT runtime.
//!
//! # Quick Example
//!
//! ```rust
//! use formal_compiler_wasm::{wat, interp::Program, ExecutionOutcome, WasmVal};
//!
//! let wasm = wat::assemble(
//!     "(module (func (export \"triple_plus_one\") (param i32) (result i32)
//!        local.get 0 i32.const 3 i32.mul i32.const 1 i32.add))",
//! ).unwrap();
//! let program = Program::compile(&wasm).unwrap();
//! let (state, _) = program.instantiate(10_000).unwrap();
//! let mut state = state.unwrap();
//! let out = program.invoke(&mut state, 0, &[WasmVal::I32(13)], 1_000).unwrap();
//! assert!(matches!(out, ExecutionOutcome::Values { ref results, .. } if results == &[WasmVal::I32(40)]));
//! ```

pub use fcmp_abi;
pub use fcmp_abi as abi;
pub use fcmp_arm64_emu as aarch64_emu;
pub use fcmp_cfg_lifter as frontend;
pub use fcmp_elf64_writer as elf64;
pub use fcmp_emit_arm64 as aarch64;
pub use fcmp_emit_x64 as x86_64;
pub use fcmp_interp_mem as mem;
pub use fcmp_ir_interp as interp;
pub use fcmp_irc_regalloc as regalloc;
pub use fcmp_mach_ir as mach;
pub use fcmp_opt_pipeline as opt;
pub use fcmp_ssa_ir as ssa;
pub use fcmp_tv_smt_checker as tv_smt;
pub use fcmp_wat_encoder as wat;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub use fcmp_x64_jit_exec as x64_jit;

pub use fcmp_abi::{
    CompileError, ExecutionOutcome, FuncSig, TargetIsa, TrapReason, ValType, WasmVal,
};

/// Compute the deterministic FNV-1a workspace ABI tag.
pub fn workspace_abi_digest() -> u64 {
    fcmp_abi::fnv1a64(b"formal-compiler-wasm:v0.1.0")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn root_reexport_smoke() {
        assert_ne!(workspace_abi_digest(), 0);
    }
}
