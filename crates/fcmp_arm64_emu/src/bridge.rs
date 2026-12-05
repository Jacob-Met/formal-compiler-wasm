use super::*;
use fcmp_abi::{ExecutionOutcome, TrapReason, ValType, WasmVal};
use fcmp_isel_arm64_neon::Compiled;

/// Execute the scalar selector's physical leaf ABI (W1 status, X16 fuel).
pub fn scalar_leaf(
    wasm: &[u8],
    index: u32,
    args: &[WasmVal],
    fuel: u64,
    memory: &mut LinearMemory,
) -> Result<ExecutionOutcome> {
    let program = fcmp_ir_interp::Program::compile(wasm)?;
    let (ordinal, f) = program
        .functions
        .iter()
        .enumerate()
        .find(|(_, f)| f.function_index == index)
        .ok_or(CompileError::UnknownIndex {
            kind: "function",
            index,
        })?;
    if !args
        .iter()
        .map(WasmVal::val_type)
        .eq(f.signature.params.iter().copied())
    {
        return Err(bad("leaf argument signature"));
    }
    let compiled = fcmp_isel_arm64_alu::compile(wasm)?;
    let code = compiled
        .get(ordinal)
        .ok_or_else(|| bad("missing selector output"))?;
    let text = code
        .words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    let mut cpu = Machine::new(Image::raw(TEXT, &text)?, memory, 4096)?;
    for (r, v) in cpu.x.iter_mut().zip(args) {
        *r = match v {
            WasmVal::I32(x) => u64::from(*x),
            WasmVal::I64(x) => *x,
            _ => return Err(bad("noninteger leaf argument")),
        };
    }
    cpu.x[16] = fuel;
    cpu.run(code.words.len() as u64 + 1)?;
    let remaining_fuel = cpu.x[16];
    Ok(match cpu.x[1] as u32 {
        0 => ExecutionOutcome::Values {
            results: vec![match code.result_type {
                ValType::I32 => WasmVal::I32(cpu.x[0] as u32),
                ValType::I64 => WasmVal::I64(cpu.x[0]),
                _ => return Err(bad("noninteger leaf result")),
            }],
            remaining_fuel,
        },
        s => ExecutionOutcome::Trapped {
            reason: match s {
                1 => TrapReason::IntegerDivideByZero,
                2 => TrapReason::IntegerConversionOverflow,
                3 => TrapReason::FuelExhausted,
                _ => return Err(bad("undefined scalar return status")),
            },
            remaining_fuel,
        },
    })
}

/// Validate Wasm source before selecting its NEON entry points.
pub fn compile_simd(wasm: &[u8]) -> Result<Vec<Compiled>> {
    fcmp_ir_interp::Program::compile(wasm)?;
    fcmp_isel_arm64_neon::compile_module(wasm)
}

/// Execute a linked NEON selector function using its slot-frame ABI.
pub fn simd_leaf(
    code: &Compiled,
    mut image: Image,
    args: &[WasmVal],
    fuel: u64,
    memory: &mut LinearMemory,
    step_limit: u64,
) -> Result<ExecutionOutcome> {
    const FRAME: u64 = 0x3000_0000;
    const FUEL: u64 = 0x3800_0000;
    const OUTPUT: u64 = 0x3900_0000;
    let slots = code.frame(args)?;
    let frame = slots.into_iter().flatten().collect::<Vec<_>>();
    image.data(FRAME, &frame, frame.len().max(16), true)?;
    image.data(FUEL, &fuel.to_le_bytes(), 8, true)?;
    let count = code.result_count();
    let bytes = count
        .checked_mul(16)
        .ok_or_else(|| bad("result area overflow"))?;
    image.data(OUTPUT, &[], bytes.max(16), true)?;
    let len = memory.byte_len();
    let mut cpu = Machine::new(image, memory, 4096)?;
    cpu.x[..5].copy_from_slice(&[FRAME, VM, len, FUEL, OUTPUT]);
    cpu.run(step_limit)?;
    let mut left = [0; 8];
    cpu.read(FUEL, &mut left)?;
    let mut cells = vec![[0; 16]; count];
    for (j, c) in cells.iter_mut().enumerate() {
        cpu.read(OUTPUT + 16 * j as u64, c)?;
    }
    code.outcome(cpu.x[0] as u32, u64::from_le_bytes(left), &cells)
}
