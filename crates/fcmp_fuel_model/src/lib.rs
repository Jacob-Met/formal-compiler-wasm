//! Deterministic fuel metering for validated WebAssembly function expressions.
//! The shadow engine enters each executed header, including loop reentries.
//! Native backends compile the instrumented expression. Both debit before
//! executing its block. An insufficient budget becomes zero and traps.
//! Control transfers, observable effects, and instructions that may trap
//! end pure runs and are charged separately. Skipped instructions cost zero.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, FuncSig, TrapReason, ValType};
pub use fcmp_instr_scalar::Context;
use fcmp_instr_scalar::{decode_one, validate_body, Immediate, Instruction};
use std::ops::Range;
mod native;
pub use native::NativeBody;

fn invalid(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn index(n: usize) -> Result<u32, CompileError> {
    u32::try_from(n).map_err(|_| invalid("index outside wasm32 space"))
}
fn uleb(mut n: u32, out: &mut Vec<u8>) {
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        out.push(if n == 0 { b } else { b | 128 });
        if n == 0 {
            break;
        }
    }
}
fn indexed(code: u8, n: u32, out: &mut Vec<u8>) {
    out.push(code);
    uleb(n, out);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Charge {
    Fixed(u64),
    BulkBytes,
}
impl Charge {
    pub fn cost(self, top_i32: impl FnOnce() -> u32) -> u64 {
        match self {
            Self::Fixed(n) => n,
            Self::BulkBytes => 1 + u64::from(top_i32() >> 6),
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub bytes: Range<usize>,
    pub charge: Charge,
}
impl Block {
    /// A shadow interpreter calls this before the first instruction in this
    /// block. Reading the bulk byte count leaves the original stack untouched.
    pub fn enter(&self, fuel: &mut u64, top_i32: impl FnOnce() -> u32) -> Result<(), TrapReason> {
        let cost = self.charge.cost(top_i32);
        if *fuel < cost {
            *fuel = 0;
            return Err(TrapReason::FuelExhausted);
        }
        *fuel -= cost;
        Ok(())
    }
}

enum Kind {
    Pure,
    Single(Charge),
}
fn classify(i: &Instruction) -> Kind {
    use Kind::*;
    match (i.opcode, i.subopcode) {
        (0x10 | 0x11, _) => Single(Charge::Fixed(2)),
        (0xfc, Some(8 | 10 | 11)) => Single(Charge::BulkBytes),
        (0x6d..=0x70 | 0x7f..=0x82 | 0xa8..=0xab | 0xae..=0xb1, _) => Single(Charge::Fixed(1)),
        (0x01 | 0x1a..=0x1c | 0x20 | 0x23 | 0x41..=0xc4 | 0xd0..=0xd2, _) | (0xfc, Some(0..=7)) => {
            Pure
        }
        _ => Single(Charge::Fixed(1)),
    }
}
const TYPES: [ValType; 7] = [
    ValType::I32,
    ValType::I64,
    ValType::F32,
    ValType::F64,
    ValType::V128,
    ValType::FuncRef,
    ValType::ExternRef,
];
fn type_slot(t: ValType) -> u32 {
    match t {
        ValType::I32 => 0,
        ValType::I64 => 1,
        ValType::F32 => 2,
        ValType::F64 => 3,
        ValType::V128 => 4,
        ValType::FuncRef => 5,
        ValType::ExternRef => 6,
    }
}

#[derive(Debug, Clone)]
pub struct FuelPlan {
    bytes: Vec<u8>,
    blocks: Vec<Block>,
    local_base: u32,
    global_base: u32,
}
impl FuelPlan {
    /// The expression starts after the local declarations and includes its
    /// final end. Context indices and local types refer to the original module.
    pub fn compile(
        bytes: &[u8],
        ctx: &Context,
        sig: &FuncSig,
        locals: &[ValType],
    ) -> Result<Self, CompileError> {
        let base = sig
            .params
            .len()
            .checked_add(locals.len())
            .ok_or_else(|| invalid("local count overflow"))?;
        let local_base = index(base)?;
        let global_base = index(ctx.globals.len())?;
        global_base
            .checked_add(1)
            .ok_or_else(|| invalid("no room for metering globals"))?;
        let mut blocks: Vec<Block> = Vec::new();
        let mut previous_pure = false;
        let mut validation = Vec::new();
        let mut at = 0;
        let mut simd = false;
        while at < bytes.len() {
            let (kind, n) = if bytes[at] == 0xfd {
                simd = true;
                local_base
                    .checked_add(6)
                    .ok_or_else(|| invalid("no room for SIMD validation locals"))?;
                let (i, n) = fcmp_instr_simd128::decode(&bytes[at..])?;
                let memory = matches!(i.immediate(), fcmp_instr_simd128::Immediate::Memory { .. });
                if memory && ctx.memory_count == 0 {
                    return Err(CompileError::UnknownIndex {
                        kind: "memory",
                        index: 0,
                    });
                }
                // Model the validated SIMD operand/result types in the existing
                // scalar control-stack validator. Scratch locals occur only in
                // this validation stream. All source local indices are checked
                // against the original namespace below.
                let (args, result) = i.signature();
                for t in args.into_iter().rev() {
                    indexed(0x21, local_base + type_slot(t), &mut validation);
                }
                if let Some(t) = result {
                    indexed(0x20, local_base + type_slot(t), &mut validation);
                }
                (
                    if memory {
                        Kind::Single(Charge::Fixed(1))
                    } else {
                        Kind::Pure
                    },
                    n,
                )
            } else {
                let (i, n) = decode_one(&bytes[at..])?;
                if let (0x20..=0x22, Immediate::Index(k)) = (i.opcode, &i.immediate) {
                    if *k >= local_base {
                        return Err(CompileError::UnknownIndex {
                            kind: "local",
                            index: *k,
                        });
                    }
                }
                validation.extend_from_slice(&bytes[at..at + n]);
                (classify(&i), n)
            };
            let stop = at + n;
            match kind {
                Kind::Pure if previous_pure => {
                    let b = blocks
                        .last_mut()
                        .ok_or_else(|| invalid("missing preceding block"))?;
                    if let Charge::Fixed(c) = &mut b.charge {
                        *c += 1;
                    }
                    b.bytes.end = stop;
                }
                Kind::Pure => blocks.push(Block {
                    bytes: at..stop,
                    charge: Charge::Fixed(1),
                }),
                Kind::Single(charge) => blocks.push(Block {
                    bytes: at..stop,
                    charge,
                }),
            }
            previous_pure = matches!(kind, Kind::Pure);
            at = stop;
        }
        let mut local_types = locals.to_vec();
        if simd {
            local_types.extend(TYPES);
        }
        validate_body(&validation, ctx, sig, &local_types)?;
        Ok(Self {
            bytes: bytes.to_vec(),
            blocks,
            local_base,
            global_base,
        })
    }
    pub fn blocks(&self) -> &[Block] {
        &self.blocks
    }
    /// Byte-offset lookup for branch entry and backedges. Bytes inside a
    /// block have no additional charge.
    pub fn header(&self, offset: usize) -> Option<&Block> {
        self.blocks
            .binary_search_by_key(&offset, |b| b.bytes.start)
            .ok()
            .map(|i| &self.blocks[i])
    }
}
