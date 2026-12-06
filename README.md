# formal-compiler-wasm

[![CI](https://github.com/Jacob-Met/formal-compiler-wasm/actions/workflows/ci.yml/badge.svg)](https://github.com/Jacob-Met/formal-compiler-wasm/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](./LICENSE)
[![Lean 4 Proofs](https://img.shields.io/badge/Lean_4-305_theorems_(0_sorry)-blueviolet.svg)](./formal_specs)

Optimizing WebAssembly-to-`x86_64` and `AArch64` block-argument SSA compiler in Rust (`63` workspace crates), paired with `16` zero-`sorry` Lean 4 proof modules (`305` theorems and lemmas), SMT translation validation, relocatable `ELF64` emission, an in-tree `AArch64` machine-code emulator, and a Linux `x86_64` JIT runtime.

## Quickstart

Run the self-contained SSA optimization inspector and cross-ISA backend codegen examples with a standard Rust toolchain:

```sh
cargo run --locked --example ssa_pipeline_inspect
cargo run --locked --example dual_backend_codegen
cargo test --locked -p formal_compiler_wasm --all-targets
```

Sample output on `x86_64` Linux:

```text
level=O0 rounds=0 ops=96->96 consts=0 gvn=0 strength_red=0 licm_hoisted=0
level=O1 rounds=1 ops=96->75 consts=2 gvn=15 strength_red=0 licm_hoisted=7
level=O2 rounds=2 ops=96->75 consts=2 gvn=15 strength_red=0 licm_hoisted=7

wasm_bytes=62 aarch64_code_bytes=68 elf64_object_bytes=1104
mix32(42)=0x40990000 cross_isa_equivalence=exact
```

To type-check all `16` standalone Lean 4 soundness proof modules directly (requires Lean 4 via `elan`) and run the full compiler + differential oracle test suite (LLVM/LLD, QEMU, WABT, Node/V8, Z3):

```sh
for f in formal_specs/*.lean; do lean "$f"; done
cargo test --workspace --locked --all-targets
```

## Library Usage

```rust
use formal_compiler_wasm::{
    ExecutionOutcome, WasmVal, aarch64, aarch64_emu, elf64, interp::Program, mem::LinearMemory, wat,
};

fn compile_and_verify() -> Result<(), formal_compiler_wasm::CompileError> {
    let wasm = wat::assemble(
        r#"(module (func (export "affine") (param i32) (result i32)
             local.get 0 i32.const 7 i32.mul i32.const 3 i32.add))"#,
    )?;

    // Emit native AArch64 machine code and a relocatable ELF64 object
    let a64_code = aarch64::compile_scalar(&wasm)?;
    let elf_obj = elf64::emit_arm64_leaves(&wasm)?;
    assert!(!a64_code[0].is_empty() && elf_obj.starts_with(b"\x7fELF"));

    // Cross-check reference IR against the AArch64 machine-code emulator
    let prog = Program::compile(&wasm)?;
    let (state, _) = prog.instantiate(10_000)?;
    let mut state = state.unwrap();
    let mut mem = LinearMemory::new(0, Some(0))?;

    let args = [WasmVal::I32(6)];
    let ir_out = prog.invoke(&mut state, 0, &args, 500)?;
    let a64_out = aarch64_emu::scalar_leaf(&wasm, 0, &args, 500, &mut mem)?;
    assert_eq!(ir_out, a64_out);
    assert!(matches!(ir_out, ExecutionOutcome::Values { ref results, .. } if results == &[WasmVal::I32(45)]));
    Ok(())
}
```

## Compilation & Verification Pipeline

```mermaid
flowchart TD
    WAT[".wat / .wasm Binary"] --> DEC["Validation & Decoding<br/>fcmp_leb128 · fcmp_module_sections · fcmp_type_stack"]
    DEC --> LIFT["Structured CFG Lifter<br/>fcmp_cfg_lifter → fcmp_ssa_ir (Block-Arg SSA)"]
    LIFT --> OPT["Fixed-Point Mid-End Optimizer (fcmp_opt_pipeline)<br/>FuelInsert · SCCP · InstCombine · E-Class GVN · StrengthReduce · LICM · BCE · DSE"]
    OPT <--> TV["Translation Validation & Mutation Kill<br/>fcmp_tv_smt_checker (Z3/BDD) · fcmp_opt_mutation_suite"]
    OPT --> MACH["Machine IR & Register Allocation<br/>fcmp_mach_ir · fcmp_liveness · fcmp_irc_regalloc · fcmp_spill_coalesce"]
    MACH --> X64["x86_64 AVX2/SIMD Backend<br/>fcmp_isel_x64_* · fcmp_emit_x64 · fcmp_x64_jit_exec"]
    MACH --> A64["AArch64 Scalar/NEON Backend<br/>fcmp_isel_arm64_* · fcmp_emit_arm64 · fcmp_arm64_emu"]
    X64 & A64 --> ELF["Relocatable Object & Disassembly Oracles<br/>fcmp_elf64_writer · fcmp_disasm_verify"]
```

## Mechanized Lean 4 Proofs (`formal_specs/`)

Every proof module in [`formal_specs/`](./formal_specs) is standalone core Lean 4 (`0` `sorry`, `0` custom axioms—verified down to `[propext, Classical.choice, Quot.sound]`), discharging the subtle bitvector, lattice, ABI, and machine-encoding invariants most prone to silent miscompilation:

| Proof Module | Theorems | Paired Crate(s) | Mechanized Soundness Property |
| :--- | :---: | :--- | :--- |
| [`InstCombineBitVecSoundness.lean`](./formal_specs/InstCombineBitVecSoundness.lean) | 43 | `fcmp_instcombine`, `fcmp_known_bits` | 32/64-bit algebraic identities, De Morgan laws, known-bits masks, and shift-mask canonicalization. |
| [`SccpLatticeMonotonicity.lean`](./formal_specs/SccpLatticeMonotonicity.lean) | 26 | `fcmp_sccp` | 3-level constant-propagation lattice partial order, meet monotonicity, and finite-height convergence. |
| [`TruncSatClampingSoundness.lean`](./formal_specs/TruncSatClampingSoundness.lean) | 23 | `fcmp_float_nan_cg` | Saturating float-to-int (`trunc_sat_*`) NaN mapping and signed/unsigned boundary clamping. |
| [`Arm64BitfieldEncodingProof.lean`](./formal_specs/Arm64BitfieldEncodingProof.lean) | 22 | `fcmp_emit_arm64` | A64 logical/bitfield (`N:immr:imms`) immediate encoding bijectivity and decode roundtrip soundness. |
| [`BlockArgSsaWellFormed.lean`](./formal_specs/BlockArgSsaWellFormed.lean) | 22 | `fcmp_ssa_ir`, `fcmp_cfg_lifter` | Dominance-scoped SSA definition-before-use and block-parameter arity preservation. |
| [`MemoryOverlapCopySoundness.lean`](./formal_specs/MemoryOverlapCopySoundness.lean) | 22 | `fcmp_interp_mem` | `memory.copy` forward/backward directional equivalence to atomic snapshot semantics on aliased ranges. |
| [`BoundsCheckCoalesceProof.lean`](./formal_specs/BoundsCheckCoalesceProof.lean) | 20 | `fcmp_bce` | Guarded `wasm32` `u64`-widened `[base + offset, +width)` bounds-check subsumption without overflow. |
| [`IselAddressingAndFlagsProof.lean`](./formal_specs/IselAddressingAndFlagsProof.lean) | 20 | `fcmp_isel_x64_alu`, `fcmp_isel_arm64_alu` | Scaled-index addressing mode folding (`LEA`/shifted-register) and condition-flag preservation. |
| [`UnsignedMagicDivProof.lean`](./formal_specs/UnsignedMagicDivProof.lean) | 18 | `fcmp_strength_reduce` | Granlund–Montgomery unsigned constant-divisor reciprocal multiplication and shift exactness. |
| [`ParallelMoveCycleSoundness.lean`](./formal_specs/ParallelMoveCycleSoundness.lean) | 16 | `fcmp_spill_coalesce`, `fcmp_irc_regalloc` | SSA edge parallel-move serialization across arbitrary register transfer trees and permutation cycles. |
| [`Leb128BoundsSoundness.lean`](./formal_specs/Leb128BoundsSoundness.lean) | 15 | `fcmp_leb128` | Canonical `u32`/`u64`/`i32`/`i64` LEB128 byte-length bounds and overlong/unused-bit rejection. |
| [`SignedMagicDivProof.lean`](./formal_specs/SignedMagicDivProof.lean) | 15 | `fcmp_strength_reduce` | Signed magic-multiplier division rounding toward zero (`INT_MIN / -1` and sign-bias adjustment). |
| [`WasmStackTypeSafety.lean`](./formal_specs/WasmStackTypeSafety.lean) | 15 | `fcmp_type_stack`, `fcmp_ctrl_validator` | Polymorphic unreachable-stack typing progress, preservation, and absence of operand underflow. |
| [`Simd128LaneAlgebraProof.lean`](./formal_specs/Simd128LaneAlgebraProof.lean) | 12 | `fcmp_isel_x64_simd`, `fcmp_isel_arm64_neon` | `v128.bitselect`, lane-splat, and shuffle mask algebraic equivalence across AVX2 and NEON lowerings. |
| [`WasmShiftMaskSemantics.lean`](./formal_specs/WasmShiftMaskSemantics.lean) | 12 | `fcmp_instr_scalar` | Modulo-width (`& 31`, `& 63`) WebAssembly shift count semantics vs. hardware shift masks. |
| [`FuelMonotonicTermination.lean`](./formal_specs/FuelMonotonicTermination.lean) | 4 | `fcmp_fuel_model`, `fcmp_fuel_insert` | Basic-block entry fuel debit monotonicity and guaranteed finite-step termination on back-edges. |

## Workspace Crate Map (`63` Crates)

- **Decoding, Validation & WAT Frontend (`10`)**: `fcmp_abi`, `fcmp_leb128`, `fcmp_module_sections`, `fcmp_type_stack`, `fcmp_ctrl_validator`, `fcmp_simd_validator`, `fcmp_mem_table_valid`, `fcmp_global_init_valid`, `fcmp_malformed_wasm`, `fcmp_wat_encoder`.
- **Block-Argument SSA & Reference Semantics (`10`)**: `fcmp_instr_scalar`, `fcmp_instr_simd128`, `fcmp_ssa_ir`, `fcmp_cfg_lifter`, `fcmp_domtree`, `fcmp_interp_alu`, `fcmp_interp_mem`, `fcmp_interp_simd`, `fcmp_ir_interp`, `fcmp_fuel_model`.
- **Mid-End SSA Optimizations (`15`)**: `fcmp_fuel_insert`, `fcmp_known_bits`, `fcmp_sccp`, `fcmp_instcombine`, `fcmp_eclass_gvn`, `fcmp_alias_analysis`, `fcmp_load_forwarding`, `fcmp_dse`, `fcmp_bce`, `fcmp_strength_reduce`, `fcmp_licm`, `fcmp_inliner_dce`, `fcmp_if_conversion`, `fcmp_critical_edge`, `fcmp_opt_pipeline`.
- **Machine IR & Register Allocation (`7`)**: `fcmp_mach_ir`, `fcmp_abi_calling_conv`, `fcmp_multivalue_abi`, `fcmp_liveness`, `fcmp_linear_scan`, `fcmp_irc_regalloc`, `fcmp_spill_coalesce`.
- **`x86_64`, `AArch64`, ELF64 & Native JIT Backends (`13`)**: `fcmp_isel_x64_alu`, `fcmp_isel_x64_simd`, `fcmp_isel_arm64_alu`, `fcmp_isel_arm64_neon`, `fcmp_br_table_cg`, `fcmp_call_indirect_cg`, `fcmp_float_nan_cg`, `fcmp_mach_peephole`, `fcmp_emit_x64`, `fcmp_emit_arm64`, `fcmp_elf64_writer`, `fcmp_arm64_emu`, `fcmp_x64_jit_exec`.
- **Translation Validation & Differential Oracles (`8`)**: `fcmp_tv_smt_checker`, `fcmp_regalloc_checker`, `fcmp_opt_mutation_suite`, `fcmp_disasm_verify`, `fcmp_shadow_vm`, `fcmp_spec_gen_core`, `fcmp_typecheck_suite`, `fcmp_suite_041_050_locals`.

## License

Licensed under the [Apache License, Version 2.0](./LICENSE).
