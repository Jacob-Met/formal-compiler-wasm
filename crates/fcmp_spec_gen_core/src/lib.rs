//! Core conformance catalog. Each assertion starts from a fresh instance.
//! Fuel charges one unit per executed instruction (including function end
//! and a trapping instruction); linear memory uses WebAssembly little endian.
//! IDs 1–24 cover integer arithmetic, 25–32 multi-value control, 33–36
//! loops, 37–40 branch tables, 41–48 memory, and 49–50 SIMD lane arithmetic.
#![forbid(unsafe_code)]
mod control;
mod integer;
mod memory;
use fcmp_abi::fnv1a64;
pub use fcmp_abi::{
    CompileError, ExecutionOutcome, FuncSig, SplitMix64, TrapReason, ValType, WasmVal,
};
use fcmp_wat_encoder::{Export, Op, WasmModuleBuilder};
pub type WasmBinary = Vec<u8>;
pub type SpecSuite = (WasmBinary, Vec<SpecAssertion>);
type Result<T> = std::result::Result<T, CompileError>;
const EMPTY: u64 = 0xcbf29ce484222325;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observation {
    pub outcome: ExecutionOutcome,
    pub memory_fnv1a64: u64,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecAssertion {
    pub export: &'static str,
    pub arguments: Vec<WasmVal>,
    pub fuel: u64,
    pub expected: Observation,
}
fn invalid(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.to_owned())
}
fn module(sig: FuncSig, ops: Vec<Op>) -> Result<Vec<u8>> {
    let mut b = WasmModuleBuilder::new();
    let f = b.function(sig, &[], ops)?;
    b.export("run", Export::Function(f));
    b.encode()
}
fn result(
    fuel: u64,
    cost: u64,
    v: std::result::Result<Vec<WasmVal>, TrapReason>,
) -> ExecutionOutcome {
    if fuel < cost {
        return ExecutionOutcome::Trapped {
            reason: TrapReason::FuelExhausted,
            remaining_fuel: 0,
        };
    }
    match v {
        Ok(results) => ExecutionOutcome::Values {
            results,
            remaining_fuel: fuel - cost,
        },
        Err(reason) => ExecutionOutcome::Trapped {
            reason,
            remaining_fuel: fuel - cost,
        },
    }
}
fn assertion(
    args: Vec<WasmVal>,
    fuel: u64,
    outcome: ExecutionOutcome,
    digest: u64,
) -> SpecAssertion {
    SpecAssertion {
        export: "run",
        arguments: args,
        fuel,
        expected: Observation {
            outcome,
            memory_fnv1a64: digest,
        },
    }
}
fn probes(
    args: Vec<WasmVal>,
    cost: u64,
    value: std::result::Result<Vec<WasmVal>, TrapReason>,
    out: &mut Vec<SpecAssertion>,
) {
    for fuel in [0, cost.saturating_sub(1), cost, cost + 13] {
        out.push(assertion(
            args.clone(),
            fuel,
            result(fuel, cost, value.clone()),
            EMPTY,
        ));
    }
}
/// The ID selects a stable grammar production; the seed adds cases without
/// replacing fixed integer extrema, target depths, trap or fuel boundaries.
pub fn generate(id: u16, seed: u64) -> Result<SpecSuite> {
    let mut rng = SplitMix64::new(seed ^ u64::from(id).wrapping_mul(0x9e3779b97f4a7c15));
    match id {
        1..=24 => integer::suite(id, &mut rng),
        25..=40 => control::suite(id, &mut rng),
        41..=48 => memory::suite(id, &mut rng),
        49 | 50 => {
            let mut v = [[0u8; 16]; 2];
            for word in v.iter_mut().flat_map(|v| v.chunks_exact_mut(8)) {
                word.copy_from_slice(&rng.next_u64().to_le_bytes());
            }
            let lane = if id == 49 { 0 } else { 3 };
            let b = fcmp_typecheck_suite::lane_sum_module(v[0], v[1], lane)?;
            let mut assertions = vec![];
            for fuel in [0, 3, 4, 5, 19] {
                let ops = fcmp_typecheck_suite::lane_sum_outcome(v[0], v[1], lane, fuel)?;
                let outcome = match ops {
                    ExecutionOutcome::Values {
                        results,
                        remaining_fuel,
                    } => {
                        if remaining_fuel == 0 {
                            ExecutionOutcome::Trapped {
                                reason: TrapReason::FuelExhausted,
                                remaining_fuel: 0,
                            }
                        } else {
                            ExecutionOutcome::Values {
                                results,
                                remaining_fuel: remaining_fuel - 1,
                            }
                        }
                    }
                    t => t,
                };
                assertions.push(SpecAssertion {
                    export: "lane_sum",
                    arguments: vec![],
                    fuel,
                    expected: Observation {
                        outcome,
                        memory_fnv1a64: fnv1a64(&[]),
                    },
                });
            }
            Ok((b, assertions))
        }
        _ => Err(invalid("core suite ID must be in 001..050")),
    }
}
/// A backend receives only the binary and invocation, never the expected
/// result. The error identifies the complete deterministic replay coordinates.
pub fn run_suite(
    id: u16,
    seed: u64,
    mut invoke: impl FnMut(&[u8], &str, &[WasmVal], u64) -> Result<Observation>,
) -> Result<usize> {
    let (bytes, assertions) = generate(id, seed)?;
    for (case, a) in assertions.iter().enumerate() {
        let actual = invoke(&bytes, a.export, &a.arguments, a.fuel)
            .map_err(|e| invalid(&format!("suite {id:03} seed {seed} case {case}: {e:?}")))?;
        if actual != a.expected {
            return Err(invalid(&format!(
                "suite {id:03} seed {seed} case {case}: expected {:?}, observed {:?}",
                a.expected, actual
            )));
        }
    }
    Ok(assertions.len())
}
