//! Positive controls for the workspace Wasm type-conformance suite.
use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
use fcmp_wat_encoder::{Export, Op, WasmModuleBuilder};

/// Construct a typed module directly from encoder operations. A test can
/// validate the intact module and compare its straight-line SIMD body with
/// the byte-independent lane arithmetic below.
pub fn lane_sum_module(left: [u8; 16], right: [u8; 16], lane: u8) -> Result<Vec<u8>, CompileError> {
    let mut m = WasmModuleBuilder::new();
    let id = m.function(
        FuncSig::new(vec![], vec![ValType::I32]),
        &[],
        vec![
            Op::V128Const(left),
            Op::V128Const(right),
            Op::I32x4Add,
            Op::I32x4Extract(lane),
        ],
    )?;
    m.export("lane_sum", Export::Function(id));
    m.encode()
}
pub fn lane_sum_outcome(
    left: [u8; 16],
    right: [u8; 16],
    lane: u8,
    fuel: u64,
) -> Result<ExecutionOutcome, CompileError> {
    if lane >= 4 {
        return Err(CompileError::TranslationValidationFailure(
            "i32x4 lane must be below four".into(),
        ));
    }
    if fuel < 4 {
        return Ok(ExecutionOutcome::Trapped {
            reason: TrapReason::FuelExhausted,
            remaining_fuel: 0,
        });
    }
    let first = 4 * usize::from(lane);
    let word =
        |v: [u8; 16]| u32::from_le_bytes([v[first], v[first + 1], v[first + 2], v[first + 3]]);
    Ok(ExecutionOutcome::Values {
        results: vec![WasmVal::I32(word(left).wrapping_add(word(right)))],
        remaining_fuel: fuel - 4,
    })
}
