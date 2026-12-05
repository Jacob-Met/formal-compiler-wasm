# Optimizer mutation audit

This crate makes deliberate incorrect transformations of real fuel-metered
SSA, then replays independent symbolic and differential witnesses. It imports
the actual optimizer, bytecode interpreter, load-forwarding, dead-store and
bounds-proof implementations. It is a test library, not a replacement compiler.

## Coverage and accounting

The fixed catalog contains 50 proposed transformations: 49 executable SSA
mutations and one rejected bounds certificate. Integer cases cover 32- and
64-bit arithmetic, comparisons, bit operations, a target shift that zeroes
oversized counts after the Wasm mask is omitted, and signed division by two
replaced with arithmetic shift without its rounding bias. IEEE cases cover
NaNs, infinities, subnormals, signed zero, and invalid self-subtraction/division
identities. Remaining mutations corrupt select, a dead division trap, store
forwarding, an observable final store, and byte sign extension.

The bounds case is a mathematical counterexample to a narrowed end-address
calculation. The live bounds-proof checker rejects its certificate, and the
unchanged checked bytecode interpreter confirms the ordinary bounds trap.
No unchecked access is executed. Reports distinguish this one rejection from
the 49 executable mutations; `Witness::mutated` is `None` only for this case.

## Two witness paths

* Integer arithmetic, bitwise operations, shifts, comparisons and bounds
  predicates use reduced ordered BDDs built from bit-vector circuits.
  Inputs are sign-extended four-bit symbolic values.
* Floating operations and general division use exact finite decision tables
  over selected input classes and reduce those predicates to BDDs.
* Every symbolic model must replay on actual compiler IR and the independent
  bytecode VM. A separate deterministic SplitMix64 stream plus boundary values
  searches for differential witnesses at eight fuel budgets.

These are bounded counterexample searches. A missing model is an audit error,
never a proof of unrestricted equivalence. Finite IEEE classes do not establish
complete floating-point verification. Native in this report means the repository
SSA execution path, not emitted machine code.

Clean O2 output must match the bytecode VM's exact `ExecutionOutcome`, including
fuel and traps, and the FNV-1a digest of all linear-memory bytes. Mutations retain
the original charge barriers, so removing an observable store can be caught
solely by the memory digest. The three memory rewrite cases also traverse the
live load-forwarding, dead-store and bounds-checking stage APIs.

Ordinary truncated modules, a type mismatch and an invalid local index must
return `CompileError` without unwinding. These are fixed conformance cases,
not an input fuzzer.

## Run

```sh
cargo test -p fcmp_opt_mutation_suite --offline --all-targets -- --nocapture
```

The integration audit emits its generated counterexamples, seed-independent
symbolic models, observation counts and largest BDD. It rejects a missed
mutation instead of lowering the required kill rate. Disabling an actual SSA
rewrite is also tested as an external source-mutation check during verification.
