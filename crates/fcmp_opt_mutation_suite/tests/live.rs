use fcmp_opt_mutation_suite::{audit, catalog};
use fcmp_opt_pipeline::{Compiler, OptLevel};
use fcmp_shadow_vm::Module;
#[test]
fn all_mutations_have_replayed_symbolic_and_differential_witnesses() {
    let specs = catalog();
    assert_eq!(specs.len(), 50);
    let names: std::collections::BTreeSet<_> = specs.iter().map(|m| m.name.clone()).collect();
    assert_eq!(names.len(), 50);
    let report = audit(0x6b5e_d92a_18f3_c047, 32).expect("actual compiler audit");
    assert_eq!(report.findings.len(), 50);
    assert_eq!(report.native_rewrite_kills, 49);
    assert_eq!(report.rejected_bounds_claims, 1);
    assert_eq!(report.stage_observations, 9);
    for finding in &report.findings {
        assert!(finding.decision_nodes > 0);
        if !finding.bounds_certificate_rejected {
            assert_ne!(
                Some(&finding.symbolic.reference),
                finding.symbolic.mutated.as_ref()
            );
            assert_ne!(
                Some(&finding.differential.reference),
                finding.differential.mutated.as_ref()
            );
            assert_eq!(finding.tested_observations, 256);
        }
    }
    let store = report
        .findings
        .iter()
        .find(|f| f.name == "drop_observable_final_store")
        .unwrap();
    assert_eq!(
        store.symbolic.reference.outcome,
        store.symbolic.mutated.as_ref().unwrap().outcome
    );
    assert_ne!(
        store.symbolic.reference.memory_fnv,
        store.symbolic.mutated.as_ref().unwrap().memory_fnv
    );
    eprintln!(
        "AUDIT native={} bounds={} clean={} stage={} max_bdd_nodes={} circuit_mutants={}",
        report.native_rewrite_kills,
        report.rejected_bounds_claims,
        report.clean_observations,
        report.stage_observations,
        report
            .findings
            .iter()
            .map(|f| f.decision_nodes)
            .max()
            .unwrap(),
        report
            .findings
            .iter()
            .filter(|f| f.bit_vector_circuit)
            .count()
    );
    for finding in report.findings {
        eprintln!(
            "WITNESS {} {} symbolic={:?} differential={:?} fuel={}",
            finding.id,
            finding.name,
            finding.symbolic.arguments,
            finding.differential.arguments,
            finding.differential.fuel
        );
    }
}
#[test]
fn ordinary_validation_failures_return_errors_without_panics() {
    let spec = catalog().remove(0);
    let good = spec.module();
    assert!(Module::compile(&good).is_ok());
    assert!(Compiler::compile(&good, &[spec.context()], OptLevel::O2).is_ok());
    let mut cases = Vec::new();
    for cut in [0, 4, 9, good.len() - 1] {
        cases.push(good[..cut].to_vec());
    }
    let mut wrong_type = good.clone();
    let arithmetic = wrong_type.len() - 2;
    assert_eq!(wrong_type[arithmetic], 0x6a);
    wrong_type[arithmetic] = 0x92;
    cases.push(wrong_type);
    let mut missing_local = good.clone();
    missing_local[arithmetic - 1] = 7;
    cases.push(missing_local);
    for bytes in cases {
        let outcome = std::panic::catch_unwind(|| {
            let shadow: Result<_, fcmp_abi::CompileError> = Module::compile(&bytes);
            let native: Result<_, fcmp_abi::CompileError> =
                Compiler::compile(&bytes, &[spec.context()], OptLevel::O2);
            assert!(shadow.is_err());
            assert!(native.is_err());
        });
        assert!(outcome.is_ok(), "validation must return CompileError");
    }
}
