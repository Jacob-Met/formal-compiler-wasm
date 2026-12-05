//! AArch64 ELF assembly for verified SSA functions in the supported SIMD subset.
//! The C entry is u32 f(slots, memory, byte_len, &fuel, results). Slots/results
//! are packed 16-byte little-endian cells. Per-edge temporaries give parallel
//! assignment semantics. A caller owns all buffers for an invocation.
#![forbid(unsafe_code)]
mod neon;
use fcmp_abi::{CompileError, ExecutionOutcome, TrapReason, ValType, WasmVal};
use fcmp_instr_simd128::Immediate;
use fcmp_ssa_ir::{Function, JumpTarget, Opcode, Terminator, ValueId};
use std::{collections::BTreeMap, fmt::Write};
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}

pub struct Compiled {
    pub assembly: String,
    pub symbol: String,
    cells: usize,
    arguments: Vec<(usize, ValType)>,
    results: Vec<ValType>,
}
impl Compiled {
    pub fn frame(&self, args: &[WasmVal]) -> Result<Vec<[u8; 16]>> {
        if args.len() != self.arguments.len() {
            return Err(bad("argument count"));
        }
        let mut cells = vec![[0u8; 16]; self.cells];
        for (&value, &(slot, ty)) in args.iter().zip(&self.arguments) {
            if value.val_type() != ty {
                return Err(bad("argument type"));
            }
            let data = &mut cells[slot];
            match value {
                WasmVal::V128(v) => *data = v,
                WasmVal::I32(v) | WasmVal::F32Bits(v) => {
                    data[..4].copy_from_slice(&v.to_le_bytes())
                }
                WasmVal::I64(v) | WasmVal::F64Bits(v) => {
                    data[..8].copy_from_slice(&v.to_le_bytes())
                }
            }
        }
        Ok(cells)
    }
    pub fn result_count(&self) -> usize {
        self.results.len()
    }
    pub fn outcome(&self, status: u32, fuel: u64, cells: &[[u8; 16]]) -> Result<ExecutionOutcome> {
        let reason = match status {
            0 => None,
            1 => Some(TrapReason::FuelExhausted),
            2 => Some(TrapReason::OutOfBoundsMemoryAccess),
            3 => Some(TrapReason::UnreachableExecuted),
            _ => return Err(bad("unknown target status")),
        };
        if let Some(reason) = reason {
            return Ok(ExecutionOutcome::Trapped {
                reason,
                remaining_fuel: fuel,
            });
        }
        if cells.len() != self.results.len() {
            return Err(bad("return cell count"));
        }
        let mut out = Vec::new();
        for (&ty, &c) in self.results.iter().zip(cells) {
            let lo32 = u32::from_le_bytes(c[..4].try_into().unwrap());
            let lo64 = u64::from_le_bytes(c[..8].try_into().unwrap());
            out.push(match ty {
                ValType::I32 => WasmVal::I32(lo32),
                ValType::I64 => WasmVal::I64(lo64),
                ValType::F32 => WasmVal::F32Bits(lo32),
                ValType::F64 => WasmVal::F64Bits(lo64),
                ValType::V128 => WasmVal::V128(c),
                _ => return Err(bad("reference result")),
            })
        }
        Ok(ExecutionOutcome::Values {
            results: out,
            remaining_fuel: fuel,
        })
    }
}
/// Parse and validate the entire module before selecting any function.
pub fn compile_module(bytes: &[u8]) -> Result<Vec<Compiled>> {
    fcmp_ssa_ir::from_wasm(bytes)?.iter().map(compile).collect()
}

pub fn compile(f: &Function) -> Result<Compiled> {
    fcmp_ssa_ir::verify(f)?;
    if f.signature
        .params
        .iter()
        .chain(&f.signature.results)
        .any(|t| matches!(t, ValType::FuncRef | ValType::ExternRef))
    {
        return Err(bad("reference ABI unsupported"));
    }
    let mut slots = BTreeMap::new();
    let mut reserve = |v: ValueId| {
        let n = slots.len();
        slots.entry(v).or_insert(n);
    };
    for &(v, _) in f.arguments.iter().chain(&f.zeros) {
        reserve(v)
    }
    let mut temporaries = 0;
    for b in &f.blocks {
        temporaries = temporaries.max(b.params.len());
        for &(v, _) in &b.params {
            reserve(v)
        }
        for inst in &b.instructions {
            for &(v, _) in &inst.results {
                reserve(v)
            }
        }
    }
    let cells = slots
        .len()
        .checked_add(temporaries)
        .ok_or_else(|| bad("frame overflow"))?;
    if cells > 4096 || f.signature.results.len() > 4096 {
        return Err(bad("frame exceeds NEON immediate addressing"));
    }
    let symbol = format!("fcmp_neon_{}", f.function_index);
    let prefix = format!(".Lneon{}_", f.function_index);
    let mut out =
        format!(".text\n.p2align 2\n.global {symbol}\n.type {symbol}, %function\n{symbol}:\n");
    // Force IEEE subnormals/rounding for Wasm. Restore FP environment on every exit.
    writeln!(
        out,
        " mrs x13, fpcr\n mrs x14, fpsr\n msr fpcr, xzr\n isb\n ldr x9, [x3]\n b {prefix}b{}",
        f.entry.0
    )
    .unwrap();
    let index = |v: &ValueId| {
        slots
            .get(v)
            .copied()
            .ok_or_else(|| bad("unallocated SSA value"))
    };
    for (block_id, b) in f.blocks.iter().enumerate() {
        writeln!(out, "{prefix}b{block_id}:").unwrap();
        for s in &b.instructions {
            writeln!(out, " cbz x9, {prefix}fuel\n sub x9, x9, #1").unwrap();
            let Some(op) = s.operation else { continue };
            let o = f.operation(op).ok_or_else(|| bad("SSA operation index"))?;
            let Opcode::Simd(simd) = o.opcode() else {
                return Err(bad("scalar operation outside selected SIMD subset"));
            };
            for (k, v) in s.args.iter().enumerate() {
                writeln!(out, " ldr q{}, [x0, #{}]", k + 1, 16 * index(v)?).unwrap()
            }
            match simd.immediate() {
                Immediate::Constant(value) => neon::constant(&mut out, 0, &value),
                Immediate::Memory { offset, .. } if matches!(simd.opcode(), 0 | 11) => {
                    // Zero-extend the i32 address, add u32 offset in 64 bits,
                    // and check all 16 bytes before touching linear memory.
                    writeln!(out, " umov w10, v1.s[0]").unwrap();
                    neon::imm64(&mut out, "x11", offset as u64);
                    writeln!(out," add x10, x10, x11\n cmp x2, #16\n b.lo {prefix}memory\n sub x11, x2, #16\n cmp x10, x11\n b.hi {prefix}memory").unwrap();
                    if simd.opcode() == 0 {
                        writeln!(out, " ldr q0, [x1, x10]").unwrap()
                    } else {
                        writeln!(out, " str q2, [x1, x10]").unwrap()
                    }
                }
                _ => neon::emit(simd, &mut out)?,
            }
            if let Some((v, _)) = s.results.first() {
                writeln!(out, " str q0, [x0, #{}]", 16 * index(v)?).unwrap()
            }
        }
        let edge = |out: &mut String, e: &JumpTarget| -> Result<()> {
            let dest = f
                .blocks
                .get(e.block.0)
                .ok_or_else(|| bad("invalid target"))?;
            for (i, v) in e.args.iter().enumerate() {
                writeln!(
                    out,
                    " ldr q0, [x0, #{}]\n str q0, [x0, #{}]",
                    16 * index(v)?,
                    16 * (slots.len() + i)
                )
                .unwrap()
            }
            for (i, (v, _)) in dest.params.iter().enumerate() {
                writeln!(
                    out,
                    " ldr q0, [x0, #{}]\n str q0, [x0, #{}]",
                    16 * (slots.len() + i),
                    16 * index(v)?
                )
                .unwrap()
            }
            writeln!(out, " b {prefix}b{}", e.block.0).unwrap();
            Ok(())
        };
        match &b.terminator {
            Terminator::Jump(e) => edge(&mut out, e)?,
            Terminator::If {
                condition,
                taken,
                otherwise,
            } => {
                writeln!(
                    out,
                    " ldr q0, [x0, #{}]\n umov w10, v0.s[0]\n cbnz w10, {prefix}take{block_id}",
                    16 * index(condition)?
                )
                .unwrap();
                edge(&mut out, otherwise)?;
                writeln!(out, "{prefix}take{block_id}:").unwrap();
                edge(&mut out, taken)?;
            }
            Terminator::Table {
                selector,
                arms,
                default,
            } => {
                writeln!(
                    out,
                    " ldr q0, [x0, #{}]\n umov w10, v0.s[0]",
                    16 * index(selector)?
                )
                .unwrap();
                for i in 0..arms.len() {
                    neon::imm64(&mut out, "x11", i as u64);
                    writeln!(out, " cmp x10, x11\n b.eq {prefix}case{block_id}_{i}").unwrap()
                }
                edge(&mut out, default)?;
                for (i, e) in arms.iter().enumerate() {
                    writeln!(out, "{prefix}case{block_id}_{i}:").unwrap();
                    edge(&mut out, e)?
                }
            }
            Terminator::Return(values) => {
                for (i, v) in values.iter().enumerate() {
                    writeln!(
                        out,
                        " ldr q0, [x0, #{}]\n str q0, [x4, #{}]",
                        16 * index(v)?,
                        16 * i
                    )
                    .unwrap()
                }
                writeln!(out, " mov w0, #0\n b {prefix}done").unwrap()
            }
            Terminator::Trap => writeln!(out, " mov w0, #3\n b {prefix}done").unwrap(),
        }
    }
    writeln!(out,"{prefix}fuel:\n mov w0, #1\n b {prefix}done\n{prefix}memory:\n mov w0, #2\n{prefix}done:\n str x9, [x3]\n msr fpcr, x13\n msr fpsr, x14\n ret\n.size {symbol}, .-{symbol}").unwrap();
    let arguments = f
        .arguments
        .iter()
        .map(|(v, t)| Ok((index(v)?, *t)))
        .collect::<Result<Vec<_>>>()?;
    Ok(Compiled {
        assembly: out,
        symbol,
        cells,
        arguments,
        results: f.signature.results.clone(),
    })
}
