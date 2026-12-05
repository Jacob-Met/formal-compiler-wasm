# Source-metered optimization pipeline

`Compiler::compile(wasm, contexts, OptLevel::O2)` owns the validated module image.
`compiler.executable()` returns the live interpreter executable and a report.
Contexts follow defined-function order, as in `fcmp_fuel_insert`.

O0 inserts source fuel barriers and verifies the resulting graph. O1 performs
one round of SCCP, InstCombine, GVN, StrengthReduce, LICM and critical-edge/RPO
normalization. O2 repeats that order until the full graph is unchanged or three
rounds have completed. The report distinguishes reaching the round limit from
observing a fixed point.

Every pass consumes the preceding graph. FuelInsert, InstCombine and
StrengthReduce use their existing executable APIs. The source-only SCCP, GVN
and LICM entry points cannot consume the lowered representation, so this crate
implements their graph-native counterparts using the shared lattice and
dominator analysis. It also splits critical edges with fresh forwarding
parameters. It never recompiles the original Wasm between passes.

Verification checks definition uniqueness, dominance, operand bounds, edge and
return types, function signatures, and each scalar operation through the real
Wasm decoder and type validator. SIMD retains its validated decoder objects.
Fuel globals, calls, loads and trapping arithmetic cannot be commoned or moved.
Source charges remain observable even when an arithmetic operation disappears.

The tests compare exact outcomes (including traps and remaining fuel) and the
FNV-1a hash of all linear memory across persistent invocations, start functions,
bulk memory, loop argument swaps, SIMD, NaN bit patterns and 64-bit arithmetic.
Malformed binaries and deliberately corrupted graphs exercise error paths.

This is a bounded optimization pipeline, not an optimality proof or a native
speed benchmark. Constant division expansion can increase operation count;
a target-aware profitability model remains separate work.
