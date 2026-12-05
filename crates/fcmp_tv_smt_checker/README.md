# Budgeted translation validation

This crate supplies an independent, std-only symbolic checker and an adapter for
the compiler's real typed SSA graphs. It has no SMT process or registry dependency.
It bit-blasts finite integer and memory relations into an iterative reduced ordered
BDD. The query asks whether any shared input state can distinguish the two programs.
An empty satisfying set is Equivalent; a satisfying assignment is Different.
Resource exhaustion and unsupported semantics are Unproved, never acceptance.

## Proof contract

The block API covers i32/i64 modular arithmetic, signed and unsigned division and
remainder with ordered traps, comparisons, masked shifts/rotates, bit counts,
integer extensions, selects, mutable integer globals, fuel charges, and little
endian loads/stores. It compares normal results, trap reason, remaining fuel,
globals, and final memory even when execution traps.

The caller supplies a fixed memory byte length and any input/fuel assumptions.
Those are proof preconditions, not facts inferred about all possible Wasm instances.
Unchecked accesses are permitted only when a supplied contract proves them safe.
Effective addresses use nonwrapping 64-bit addition of a wasm32 base and offset.
A fresh symbolic byte address witnesses any final-memory difference. Initial reads
obey pairwise array-congruence constraints; writes use ordered, path-sensitive
read-over-write. The proof therefore covers every initial byte array, not only
zero-filled test memory. Countermodels include concrete input, fuel, globals and
initial reads, plus a memory witness when relevant.

The default limits are 150,000 BDD nodes, 1,500,000 apply steps, 2,048 Boolean
variables and 48 initial-byte reads. Arbitrary multiply/divide formulas can exceed
these limits. Exhaustion is explicit and preserves the candidate rejection.
The solver is a checker implementation, not a machine-checked metatheorem.

## Actual compiler interface

validate_wasm runs the repository's full module and typed SSA validation and
returns CompileError for malformed bytes. validate_function checks both typed
graphs, coalesces maximal straight-line single-predecessor chains, and proves every
resulting region with matching control interfaces. It tracks all cross-region
values and rejects unsupported correspondence changes. It propagates immutable
literal facts and a small set of exact total integer identities across fuel
branches without deleting source operations or charges.

SourceOffsets retains and compares every source step, charging one unit before
each step. This is a conservative prefix-observation contract for the supported
source operations; it is not a model of opaque bulk/call charging.
ExplicitGlobals compares the actual lowered fuel globals and branch/trap graph.
The apply_checked guard runs the real proposed pass on a separate executable,
validates against the original graphs, then copies back only proved graphs.
Rejected, errored, panicking, or whole-executable replacement proposals cannot
mutate the original executable. Missing functions fail before proof iteration.

Real producer tests exercise InstCombine, GVN, LoadForward, StrengthReduce, BCE
certificates and DSE removal descriptors. Always-safe DSE descriptors receive
unconditional proofs. Opaque fuel-threshold-only alternate bodies are not claimed
universally equivalent: deleting their stores without the threshold produces
both a symbolic countermodel and six concrete partial-fuel memory mismatches.

Calls, SIMD, floating point, bulk memory, memory growth, changed CFG correspondence
and unhandled live-value relations fail closed. The adapter does not certify the
entire optimizing compiler or arbitrary Wasm programs.

## Reproducible validation

Run cargo test -p fcmp_tv_smt_checker --offline --all-targets, then the unchanged
repository `cargo test --workspace --locked`.

The tests include 6,400 exhaustive four-bit arithmetic pairs over 25 operations,
256 wide-dividend/carry checks, universal 32/64-bit identities, trap/fuel cases,
aliasing and partial-store witnesses, address overflow, mutable-global effects,
invalid IR and budget exhaustion. Four real source producers receive 2,240 exact
outcome/fuel/full-memory interpreter comparisons. Guarded InstCombine and
StrengthReduce add 492 comparisons across edge inputs and fuel budgets.
Three real BCE certificates are checked independently; 264 malformed Wasm
prefix/mutation cases are rejected without panic.

A local source mutation that removed final-memory differences from the proof
query was killed by the partial-store/trap-memory test, then restored. The guard
also rejects a real deleted fuel update, pass errors, unwind after graph mutation,
and a replacement executable with no source functions. These are semantic tests,
not hardcoded verdicts or skipped verification commands.
