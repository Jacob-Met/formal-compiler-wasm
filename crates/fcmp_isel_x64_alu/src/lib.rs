//! System V AMD64 instruction selection for validated integer Wasm SSA.
//! Output is GNU assembler source. Each `fcmp_fn_N` accepts five arguments:
//! pointers to u64 argument and result slots, byte-addressable memory, its u64
//! length, and a mutable u64 source-fuel counter. The caller supplies the
//! declared number of slots, properly sized spans, and the advertised CPU ISA.
//! Status zero means success; decode nonzero status using `decode_outcome`.
//! Module loading, imports, and unsupported scalar/SIMD operations belong to
//! the enclosing runtime. Selection rejects unsupported function operations.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, ExecutionOutcome, TrapReason, ValType, WasmVal};
use fcmp_instr_scalar::{Immediate, Instruction as Scalar};
use fcmp_ssa_ir::{
    Function, Instruction as Inst, JumpTarget, Opcode, Terminator as Term, ValueId as V,
};
use fcmp_strength_reduce::{Context, Width};
mod emit;
mod select;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn width(t: ValType) -> Result<Width> {
    match t {
        ValType::I32 => Ok(Width::I32),
        ValType::I64 => Ok(Width::I64),
        _ => Err(bad("expected integer type")),
    }
}
fn scalar<'a>(f: &'a Function, i: &Inst) -> Result<Option<&'a Scalar>> {
    let Some(k) = i.operation else {
        return Ok(None);
    };
    match f
        .operation(k)
        .ok_or_else(|| bad("invalid SSA operation"))?
        .opcode()
    {
        Opcode::Scalar(s) if matches!(s.opcode,0x01|0x1a..=0x1c|0x28|0x29|0x2c..=0x37|0x3a..=0x3e|0x41|0x42|0x45..=0x5a|0x67..=0x8a|0xa7|0xac|0xad|0xc0..=0xc4) => {
            Ok(Some(s))
        }
        _ => Err(bad("operation outside integer x64 selector")),
    }
}
#[derive(Clone, Copy, Debug, Default)]
pub struct Features {
    pub bmi1: bool,
    pub lzcnt: bool,
    pub popcnt: bool,
}
impl Features {
    #[cfg(target_arch = "x86_64")]
    pub fn host() -> Self {
        Self {
            bmi1: std::is_x86_feature_detected!("bmi1"),
            lzcnt: std::is_x86_feature_detected!("lzcnt"),
            popcnt: std::is_x86_feature_detected!("popcnt"),
        }
    }
}
/// Produces one separately callable native symbol per defined function, after
/// whole-module validation and attaching the runtime's original charge plan.
pub fn select_module(bytes: &[u8], contexts: &[Context], features: Features) -> Result<String> {
    let funcs = fcmp_ssa_ir::from_wasm(bytes)?;
    let metered = fcmp_fuel_insert::instrument_module(bytes, contexts)?;
    emit_module(&funcs, &metered, features)
}

/// Select from the validated declarations of a single module without making
/// a separate copy of every type signature for every function.
pub fn select_shared(bytes: &[u8], context: &Context, features: Features) -> Result<String> {
    let funcs = fcmp_ssa_ir::from_wasm(bytes)?;
    let metered = fcmp_fuel_insert::instrument_shared(bytes, context)?;
    emit_module(&funcs, &metered, features)
}

fn emit_module(
    funcs: &[Function],
    metered: &[fcmp_fuel_insert::MeteredFunction],
    features: Features,
) -> Result<String> {
    if funcs.len() != metered.len() {
        return Err(bad("metering function count mismatch"));
    }
    let mut e = emit::Emit {
        text: ".intel_syntax noprefix\n.text\n".into(),
        name: String::new(),
        features,
    };
    for (f, m) in funcs.iter().zip(metered) {
        fcmp_ssa_ir::verify(f)?;
        if f.function_index != m.function_index {
            return Err(bad("metered function mismatch"));
        }
        e.name = format!("fcmp_fn_{}", f.function_index);
        e.function(f, m)?;
    }
    e.text.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    Ok(e.text)
}
pub fn decode_outcome(
    status: u32,
    left: u64,
    types: &[ValType],
    slots: &[u64],
) -> Result<ExecutionOutcome> {
    if status != 0 {
        let reason = match status {
            1 => TrapReason::IntegerDivideByZero,
            2 => TrapReason::IntegerConversionOverflow,
            3 => TrapReason::OutOfBoundsMemoryAccess,
            4 => TrapReason::UnreachableExecuted,
            5 => TrapReason::FuelExhausted,
            _ => return Err(bad("unknown native status")),
        };
        return Ok(ExecutionOutcome::Trapped {
            reason,
            remaining_fuel: left,
        });
    }
    if types.len() != slots.len() {
        return Err(bad("incorrect result slot count"));
    }
    let results = types
        .iter()
        .zip(slots)
        .map(|(t, &v)| match t {
            ValType::I32 => Ok(WasmVal::I32(v as u32)),
            ValType::I64 => Ok(WasmVal::I64(v)),
            _ => Err(bad("noninteger result")),
        })
        .collect::<Result<_>>()?;
    Ok(ExecutionOutcome::Values {
        results,
        remaining_fuel: left,
    })
}
