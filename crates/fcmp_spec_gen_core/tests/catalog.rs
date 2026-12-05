#[path = "support/runner.rs"]
mod runner;
use fcmp_spec_gen_core::*;
use fcmp_wat_encoder::{Numeric, Op, WasmModuleBuilder};
use std::collections::{BTreeMap, HashSet};
#[test]
fn all_fifty_suites_match_live_first_party_backends() {
    let mut totals = BTreeMap::new();
    let mut kinds = HashSet::new();
    for seed in [0u64, 73, 0xa3c0_1539_f237_65dc, u64::MAX] {
        let mut unique = HashSet::new();
        for id in 1..=50 {
            let (bytes, cases) = generate(id, seed).unwrap();
            assert!(!cases.is_empty());
            assert!(unique.insert(bytes.clone()), "duplicate suite {id}");
            let module = fcmp_module_sections::parse_module(&bytes).unwrap();
            let r = runner::Runner::compile(&bytes).unwrap();
            let n = run_suite(id, seed, |b, name, args, fuel| {
                assert_eq!(b, bytes);
                assert!(module
                    .exports()
                    .iter()
                    .any(|x| x.kind == 0 && x.name == name));
                r.invoke(args, fuel)
            })
            .unwrap();
            *totals.entry(id).or_insert(0usize) += n;
            for c in cases {
                if let ExecutionOutcome::Trapped { reason, .. } = c.expected.outcome {
                    kinds.insert(reason);
                }
            }
        }
    }
    for reason in [
        TrapReason::FuelExhausted,
        TrapReason::IntegerDivideByZero,
        TrapReason::IntegerConversionOverflow,
        TrapReason::OutOfBoundsMemoryAccess,
    ] {
        assert!(kinds.contains(&reason));
    }
    let largest = totals.iter().max_by_key(|p| p.1).unwrap();
    eprintln!(
        "50 distinct suites across 4 seeds, {} exact assertions, largest suite {} with {} cases",
        totals.values().sum::<usize>(),
        largest.0,
        largest.1
    );
}
#[test]
fn replay_and_local_type_rejection() {
    for id in 1..=50 {
        let first = generate(id, 121).unwrap();
        assert_eq!(first, generate(id, 121).unwrap());
        assert_ne!(
            first,
            generate(id, 223).unwrap(),
            "seed insensitive suite {id}"
        );
        assert!(fcmp_module_sections::parse_module(&first.0[..7]).is_err());
    }
    for id in [0, 51, u16::MAX] {
        assert!(generate(id, 0).is_err());
    }
    // The negative is an ordinary declared-result type mismatch. Only the
    // local loader sees it; successful unaltered suite bytes drive execution.
    let (positive, _) = generate(1, 0).unwrap();
    let mut bad = positive.clone();
    let mut at = 8;
    assert_eq!(bad[at], 1);
    at += 1;
    let len = bad[at] as usize;
    at += 1;
    assert_eq!(bad[at + len - 1], 0x7f);
    bad[at + len - 1] = 0x7e;
    assert!(matches!(
        fcmp_module_sections::parse_module(&bad),
        Err(CompileError::OperandStackTypeMismatch { .. })
    ));
    let mut b = WasmModuleBuilder::new();
    b.function(
        FuncSig::new(vec![], vec![ValType::I32]),
        &[],
        vec![
            Op::I64Const(1),
            Op::I32Const(2),
            Op::Numeric(Numeric::I32Add),
        ],
    )
    .unwrap();
    assert!(b.encode().is_err());
}
#[test]
fn runner_diagnostics_identify_the_assertion() {
    let e = run_suite(14, 987, |_, _, _, _| {
        Ok(Observation {
            outcome: ExecutionOutcome::Values {
                results: vec![],
                remaining_fuel: 99,
            },
            memory_fnv1a64: 0,
        })
    })
    .unwrap_err();
    assert!(
        matches!(e,CompileError::TranslationValidationFailure(s) if s.contains("suite 014 seed 987 case 0"))
    );
}
