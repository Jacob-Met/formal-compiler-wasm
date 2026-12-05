use fcmp_abi::{FuncSig, SplitMix64, ValType, WasmVal};
use fcmp_fuel_insert::{CompilerModule, Context};
use fcmp_ir_interp::{Linker, Program};
use fcmp_tv_smt_checker::*;
use std::{path::Path, process::Command};
fn binary(name: &str) -> Vec<u8> {
    let r = Command::new("wat2wasm")
        .arg(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures")
                .join(format!("{name}.wat")),
        )
        .arg("--output=-")
        .output()
        .unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    r.stdout
}
fn context() -> Context {
    Context {
        types: vec![FuncSig::new(vec![ValType::I32], vec![ValType::I32])],
        functions: vec![0],
        memory_count: 1,
        ..Context::default()
    }
}
fn prove_and_replay(bytes: &[u8], candidate: Program<'_>, label: &str) {
    let baseline = Program::compile(bytes).unwrap();
    let report = validate_function(
        &baseline.functions[0],
        &candidate.functions[0],
        &context(),
        65536,
        FuelMode::SourceOffsets,
        Limits::default(),
    )
    .unwrap();
    if !report.accepted {
        for (tag, f) in [
            ("before", &baseline.functions[0]),
            ("after", &candidate.functions[0]),
        ] {
            for (i, b) in f.blocks.iter().enumerate() {
                println!(
                    "{tag} block{i} params={:?} ops={:?} term={:?}",
                    b.parameters,
                    b.steps
                        .iter()
                        .filter_map(|s| s.op.as_ref())
                        .map(|o| (&o.opcode, &o.inputs, &o.outputs))
                        .collect::<Vec<_>>(),
                    b.terminator
                );
            }
        }
    }
    assert!(report.accepted, "{label}: {report:?}");
    let (a, ao) = baseline.instantiate(1000).unwrap();
    let (b, bo) = candidate.instantiate(1000).unwrap();
    assert_eq!(ao, bo);
    let mut a = a.unwrap();
    let mut b = b.unwrap();
    let mut random = SplitMix64::new(0x7a115a7);
    let mut inputs = vec![0, 1, u32::MAX, 1 << 31];
    inputs.extend((0..12).map(|_| random.next_u64() as u32));
    for x in inputs {
        for fuel in (0..=32).chain([64, 256]) {
            let args = [WasmVal::I32(x)];
            assert_eq!(
                baseline.invoke(&mut a, 0, &args, fuel).unwrap(),
                candidate.invoke(&mut b, 0, &args, fuel).unwrap()
            );
            assert_eq!(
                a.memory.as_ref().unwrap().fnv1a64(),
                b.memory.as_ref().unwrap().fnv1a64()
            );
        }
    }
    println!(
        "LIVE {label}: {} blocks proved; 560 outcome/fuel/full-memory replays",
        report.blocks.len()
    );
}
#[test]
fn real_instcombine_gvn_and_load_forwarding_are_symbolically_checked() {
    let bytes = binary("combine");
    let (p, s) = fcmp_instcombine::compile(&bytes).unwrap();
    assert!(!s.rewrites.is_empty());
    prove_and_replay(&bytes, p, "InstCombine");
    let bytes = binary("gvn");
    let (p, n) = fcmp_eclass_gvn::compile(&bytes).unwrap();
    assert!(n > 0);
    prove_and_replay(&bytes, p, "GVN");
    let bytes = binary("loads");
    let (p, s) = fcmp_load_forwarding::compile(&bytes).unwrap();
    assert!(s.forwarded_stores + s.redundant_loads > 0);
    prove_and_replay(&bytes, p, "LoadForward");
}
#[test]
fn real_dse_descriptors_and_bce_certificates_receive_independent_memory_proofs() {
    let bytes = binary("stores");
    let eliminated = fcmp_dse::compile(&bytes).unwrap();
    let mut candidate = Program::compile(&bytes).unwrap();
    let mut count = 0;
    // The producer exports always-safe removals. Fuel-threshold-only alternatives
    // remain opaque and are not mislabeled as universally proved by this adapter.
    for removal in eliminated.removals.iter().filter(|r| r.always) {
        for f in &mut candidate.functions {
            if f.function_index == removal.function {
                for step in f.blocks.iter_mut().flat_map(|b| &mut b.steps) {
                    if step.offset == removal.offset {
                        let op = step.op.take().expect("removal must delete a real store");
                        assert!(
                            matches!(op.opcode,fcmp_cfg_lifter::Opcode::Scalar(i) if matches!(i.opcode,0x36|0x37|0x3a..=0x3e))
                        );
                        count += 1;
                    }
                }
            }
        }
    }
    assert!(count > 0, "removals={:?}", eliminated.removals);
    prove_and_replay(&bytes, candidate, "DSE always-removal descriptors");
    let original = Program::compile(&bytes).unwrap();
    let mut unsafe_candidate = Program::compile(&bytes).unwrap();
    assert!(eliminated.removals.iter().any(|r| !r.always));
    for removal in &eliminated.removals {
        for f in &mut unsafe_candidate.functions {
            if f.function_index == removal.function {
                for step in f.blocks.iter_mut().flat_map(|b| &mut b.steps) {
                    if step.offset == removal.offset {
                        step.op = None;
                    }
                }
            }
        }
    }
    let rejected = validate_function(
        &original.functions[0],
        &unsafe_candidate.functions[0],
        &context(),
        65536,
        FuelMode::SourceOffsets,
        Limits::default(),
    )
    .unwrap();
    assert!(!rejected.accepted);
    assert!(rejected
        .blocks
        .iter()
        .any(|(_, v)| matches!(v, Verdict::Different { .. })));
    let mut mismatches = 0;
    for fuel in 0..=32 {
        let mut a = original.instantiate(1000).unwrap().0.unwrap();
        let mut b = unsafe_candidate.instantiate(1000).unwrap().0.unwrap();
        let ao = original
            .invoke(&mut a, 0, &[WasmVal::I32(0x12345678)], fuel)
            .unwrap();
        let bo = unsafe_candidate
            .invoke(&mut b, 0, &[WasmVal::I32(0x12345678)], fuel)
            .unwrap();
        if ao != bo || a.memory.as_ref().unwrap().fnv1a64() != b.memory.as_ref().unwrap().fnv1a64()
        {
            mismatches += 1;
        }
    }
    assert!(
        mismatches > 0,
        "unconditional DSE must expose a partial-fuel memory difference"
    );
    println!("DSE negative: {mismatches} concrete partial-fuel mismatches");
    let bytes = binary("loads");
    let bce = fcmp_bce::compile(&bytes).unwrap();
    let mut proofs = 0;
    for access in bce.accesses() {
        if let fcmp_bce::Guard::Proven(proof) = access.guard {
            assert!(bce.accepts(access.site, proof));
            if let fcmp_bce::Base::Constant(address) = access.base {
                let width = if access.width <= 4 {
                    Width::I32
                } else {
                    Width::I64
                };
                let before = Block {
                    instructions: vec![
                        Inst::Const {
                            dst: 0,
                            width: Width::I32,
                            bits: address as u64,
                        },
                        Inst::Load {
                            dst: 1,
                            width,
                            bytes: access.width,
                            signed: false,
                            address: 0,
                            offset: access.offset,
                            checked: true,
                        },
                    ],
                    outputs: vec![1],
                };
                let mut after = before.clone();
                if let Inst::Load { checked, .. } = &mut after.instructions[1] {
                    *checked = false;
                }
                let c = Contract {
                    memory_bytes: 65536,
                    ..Contract::default()
                };
                assert!(check(&c, &before, &after, Limits::default())
                    .unwrap()
                    .is_proved());
                proofs += 1;
            }
        }
    }
    assert!(proofs > 0);
    println!("LIVE BCE: {proofs} producer certificates checked independently");
}
#[test]
fn guarded_live_passes_commit_only_proved_graphs_and_restore_every_rejection() {
    for (name, strength) in [("combine", false), ("strength", true)] {
        let bytes = binary(name);
        let module = CompilerModule::compile(&bytes, &[context()]).unwrap();
        let empty_bytes = binary("empty");
        let empty_module = CompilerModule::compile(&empty_bytes, &[]).unwrap();
        let mut exe = module.executable().unwrap();
        let accepted = if strength {
            matches!(
                diagnostic(
                    apply_checked(
                        &mut exe,
                        &module,
                        &[context()],
                        65536,
                        Limits::default(),
                        fcmp_strength_reduce::reduce_executable
                    )
                    .unwrap()
                ),
                GuardResult::Applied { .. }
            )
        } else {
            matches!(
                diagnostic(
                    apply_checked(
                        &mut exe,
                        &module,
                        &[context()],
                        65536,
                        Limits::default(),
                        fcmp_instcombine::combine_executable
                    )
                    .unwrap()
                ),
                GuardResult::Applied { .. }
            )
        };
        assert!(accepted, "{name} was not proved");
        let original = Program::compile(&bytes).unwrap();
        let (a, _) = exe.instantiate(Linker::default(), 1000).unwrap();
        let (b, _) = original.instantiate(1000).unwrap();
        let mut a = a.unwrap();
        let mut b = b.unwrap();
        for x in [0, 1, 7, 8, u32::MAX, 1 << 31] {
            for fuel in 0..=40 {
                let args = [WasmVal::I32(x)];
                assert_eq!(
                    exe.invoke(&mut a, 0, &args, fuel).unwrap(),
                    original.invoke(&mut b, 0, &args, fuel).unwrap()
                );
                assert_eq!(
                    a.memory.as_ref().unwrap().fnv1a64(),
                    b.memory.as_ref().unwrap().fnv1a64()
                );
            }
        }
        let before = format!("{:?}", exe.functions_mut());
        let result = apply_checked(
            &mut exe,
            &module,
            &[context()],
            65536,
            Limits::default(),
            |e| {
                for op in e
                    .functions_mut()
                    .iter_mut()
                    .flat_map(|f| &mut f.blocks)
                    .flat_map(|b| &mut b.steps)
                {
                    if matches!(op.op.as_ref().map(|o|&o.opcode),
                    Some(fcmp_cfg_lifter::Opcode::Scalar(i)) if i.opcode==0x24)
                    {
                        op.op = None;
                        return Ok(());
                    }
                }
                panic!("missing live fuel update")
            },
        )
        .unwrap();
        match result {
            GuardResult::Rejected { proofs, .. } => assert!(proofs
                .iter()
                .flat_map(|p| &p.blocks)
                .any(|(_, v)| matches!(v, Verdict::Different { .. }))),
            _ => panic!("invalid fuel edit was accepted"),
        };
        assert_eq!(format!("{:?}", exe.functions_mut()), before);
        let error = apply_checked(
            &mut exe,
            &module,
            &[context()],
            65536,
            Limits::default(),
            |e| {
                e.functions_mut()[0].entry = usize::MAX;
                Err::<(), _>(CompileError::TranslationValidationFailure(
                    "injected pass failure".into(),
                ))
            },
        );
        assert!(error.is_err());
        assert_eq!(format!("{:?}", exe.functions_mut()), before);
        let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _: Result<GuardResult<()>, CompileError> = apply_checked(
                &mut exe,
                &module,
                &[context()],
                65536,
                Limits::default(),
                |candidate| {
                    candidate.functions_mut()[0].entry = usize::MAX;
                    panic!("injected pass unwind");
                },
            );
        }));
        assert!(unwind.is_err());
        assert_eq!(format!("{:?}", exe.functions_mut()), before);
        let replaced = apply_checked(
            &mut exe,
            &module,
            &[context()],
            65536,
            Limits::default(),
            |candidate| {
                *candidate = empty_module.executable()?;
                Ok(())
            },
        );
        assert!(
            replaced.is_err(),
            "a missing function cannot be proved by empty zip"
        );
        assert_eq!(format!("{:?}", exe.functions_mut()), before);
        let result = apply_checked(
            &mut exe,
            &module,
            &[context()],
            65536,
            Limits {
                nodes: 1,
                ..Limits::default()
            },
            |_| Ok(()),
        )
        .unwrap();
        assert!(matches!(result, GuardResult::Rejected { .. }));
        assert_eq!(format!("{:?}", exe.functions_mut()), before);
    }
}
#[test]
fn unsupported_proofs_and_malformed_modules_never_become_acceptance() {
    let bytes = binary("unsupported");
    validate_wasm(&bytes).unwrap();
    let p = Program::compile(&bytes).unwrap();
    let report = validate_function(
        &p.functions[0],
        &p.functions[0],
        &context(),
        65536,
        FuelMode::SourceOffsets,
        Limits::default(),
    )
    .unwrap();
    assert!(!report.accepted);
    assert!(report
        .blocks
        .iter()
        .any(|(_, v)| matches!(v, Verdict::Unproved { .. })));
    let bytes = binary("combine");
    let mut checked = 0;
    for n in 0..bytes.len() {
        let r = std::panic::catch_unwind(|| validate_wasm(&bytes[..n]));
        assert!(r.is_ok());
        if Program::compile(&bytes[..n]).is_err() {
            assert!(r.unwrap().is_err());
            checked += 1;
        }
    }
    let mut random = SplitMix64::new(0x8bad_1deb);
    for _ in 0..256 {
        let mut b = bytes.clone();
        let i = random.next_u64() as usize % b.len();
        b[i] ^= 1u8.wrapping_shl((random.next_u64() % 8) as u32);
        let r = std::panic::catch_unwind(|| validate_wasm(&b));
        assert!(r.is_ok());
        if Program::compile(&b).is_err() {
            assert!(r.unwrap().is_err());
            checked += 1;
        }
    }
    assert!(checked > 100);
    println!("CONFORMANCE {checked} malformed cases rejected without panic");
}

fn diagnostic<T>(r: GuardResult<T>) -> GuardResult<T> {
    if let GuardResult::Rejected { proofs, .. } = &r {
        println!("REJECTED {proofs:?}");
    }
    r
}
