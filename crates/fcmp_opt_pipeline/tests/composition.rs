use fcmp_abi::{SplitMix64, ValType};
use fcmp_ir_interp::Program;
use fcmp_opt_pipeline::*;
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
fn configuration(name: &str) -> (Vec<Context>, u32) {
    let sig = FuncSig::new(vec![ValType::I32], vec![ValType::I32]);
    let mut c = Context {
        types: vec![sig],
        functions: vec![0],
        memory_count: if matches!(name, "simd" | "nan") { 0 } else { 1 },
        ..Context::default()
    };
    let index = if name == "calls" {
        c.functions.push(0);
        1
    } else if name == "start" {
        c.types.insert(0, FuncSig::new(vec![], vec![]));
        c.functions = vec![0, 1];
        1
    } else {
        0
    };
    (vec![c; index as usize + 1], index)
}
fn hash(s: &State<'_>) -> Option<u64> {
    s.memory.as_ref().map(|m| m.fnv1a64())
}
#[test]
fn all_levels_preserve_exact_outcome_fuel_and_full_memory_under_composition() {
    let mut random = SplitMix64::new(0xc01d_0f71_5eed);
    let mut args = vec![0, 1, 7, 8, 65535, 65536, 0x7fff_ffff, 0x8000_0000, u32::MAX];
    args.extend((0..7).map(|_| random.next_u64() as u32));
    let fuels = (0..=32).chain([40, 64, 128, 512]).collect::<Vec<_>>();
    let mut tested = 0;
    let mut effects = [0usize; 6];
    for name in [
        "arithmetic",
        "loop",
        "traps",
        "memory",
        "bulk",
        "swap",
        "calls",
        "start",
        "simd",
        "nan",
    ] {
        let bytes = binary(name);
        let (contexts, index) = configuration(name);
        let original = Program::compile(&bytes).unwrap();
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let compiler = Compiler::compile(&bytes, &contexts, level).unwrap();
            let (exe, r) = compiler
                .executable()
                .unwrap_or_else(|e| panic!("{name} {level:?}: {e:?}"));
            assert_eq!(r.checkpoints[0].pass, Pass::FuelInsert);
            assert!(
                r.rounds
                    <= if level == OptLevel::O2 {
                        3
                    } else if level == OptLevel::O1 {
                        1
                    } else {
                        0
                    }
            );
            assert_eq!(r.checkpoints.len(), 1 + 6 * r.rounds);
            for round in r.checkpoints[1..].chunks_exact(6) {
                assert_eq!(
                    round.iter().map(|c| c.pass).collect::<Vec<_>>(),
                    [
                        Pass::Sccp,
                        Pass::InstCombine,
                        Pass::Gvn,
                        Pass::StrengthReduce,
                        Pass::Licm,
                        Pass::CriticalEdgeRpo
                    ]
                );
            }
            for (v, n) in effects.iter_mut().zip([
                r.constants,
                r.branches,
                r.commoned,
                r.strength_reduced,
                r.hoisted,
                r.split_edges,
            ]) {
                *v += n;
            }
            let (a, init_a) = exe.instantiate(Linker::default(), 10_000).unwrap();
            let (b, init_b) = original.instantiate(10_000).unwrap();
            assert_eq!(init_a, init_b);
            let mut a = a.unwrap();
            let mut b = b.unwrap();
            for &x in &args {
                for &fuel in &fuels {
                    let inputs = [WasmVal::I32(x)];
                    let actual = exe.invoke(&mut a, index, &inputs, fuel).unwrap();
                    let expected = original.invoke(&mut b, index, &inputs, fuel).unwrap();
                    assert_eq!(actual, expected, "{name} {level:?} x={x:#x} fuel={fuel}");
                    assert_eq!(
                        hash(&a),
                        hash(&b),
                        "{name} {level:?} memory x={x:#x} fuel={fuel}"
                    );
                    tested += 1;
                }
            }
            println!(
                "PIPELINE {name} {level:?}: rounds={} converged={} operations={} -> {}",
                r.rounds,
                r.converged,
                r.checkpoints[0].operations,
                r.checkpoints.last().unwrap().operations
            );
        }
    }
    assert!(
        effects.iter().all(|&n| n > 0),
        "inactive production transformation: {effects:?}"
    );
    println!("PARITY cases={tested} transformations={effects:?}");
}
#[test]
fn bounded_rounds_are_deterministic_and_start_budget_is_observable() {
    for name in ["loop", "swap", "start"] {
        let bytes = binary(name);
        let (contexts, _) = configuration(name);
        let compiler = Compiler::compile(&bytes, &contexts, OptLevel::O2).unwrap();
        let (mut a, ra) = compiler.executable().unwrap();
        let (mut b, rb) = compiler.executable().unwrap();
        assert_eq!(
            format!("{:?}", a.functions_mut()),
            format!("{:?}", b.functions_mut())
        );
        assert_eq!(ra.rounds, rb.rounds);
        assert_eq!(ra.converged, rb.converged);
        assert!(ra.rounds <= 3);
    }
    let bytes = binary("start");
    let (contexts, _) = configuration("start");
    let original = Program::compile(&bytes).unwrap();
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
        let compiler = Compiler::compile(&bytes, &contexts, level).unwrap();
        let (exe, _) = compiler.executable().unwrap();
        for fuel in 0..=20 {
            let (a, ao) = exe.instantiate(Linker::default(), fuel).unwrap();
            let (b, bo) = original.instantiate(fuel).unwrap();
            assert_eq!(ao, bo);
            assert_eq!(a.is_some(), b.is_some());
            assert_eq!(a.as_ref().and_then(hash), b.as_ref().and_then(hash));
        }
    }
}
#[test]
fn malformed_binaries_return_errors_without_panics() {
    let bytes = binary("arithmetic");
    let (contexts, _) = configuration("arithmetic");
    for n in 0..bytes.len() {
        let r =
            std::panic::catch_unwind(|| Compiler::compile(&bytes[..n], &contexts, OptLevel::O2));
        assert!(r.is_ok(), "panic at truncation {n}");
        assert!(r.unwrap().is_err(), "truncation {n}");
    }
    let mut random = SplitMix64::new(0x1bad_5eed);
    let mut rejected = 0;
    for _ in 0..512 {
        let mut b = bytes.clone();
        let at = random.next_u64() as usize % b.len();
        b[at] ^= 1u8.wrapping_shl((random.next_u64() % 8) as u32);
        let expected = Program::compile(&b);
        let r = std::panic::catch_unwind(|| Compiler::compile(&b, &contexts, OptLevel::O2));
        assert!(r.is_ok(), "decoder panicked at byte {at}");
        if expected.is_err() {
            assert!(r.unwrap().is_err());
            rejected += 1;
        }
    }
    assert!(rejected > 100);
    println!(
        "MALFORMED truncations={} invalid_mutations={rejected}/512",
        bytes.len()
    );
}
#[test]
fn wide_integer_expansions_keep_wrapping_signedness_and_memory() {
    let bytes = binary("wide");
    let contexts = [Context {
        types: vec![FuncSig::new(vec![ValType::I64], vec![ValType::I64])],
        functions: vec![0],
        memory_count: 1,
        ..Context::default()
    }];
    let original = Program::compile(&bytes).unwrap();
    let mut random = SplitMix64::new(0x61de_4ee9);
    let mut args = vec![
        0,
        1,
        7,
        8,
        u64::MAX,
        i64::MIN as u64,
        i64::MAX as u64,
        1 << 32,
    ];
    args.extend((0..12).map(|_| random.next_u64()));
    let mut count = 0;
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
        let compiler = Compiler::compile(&bytes, &contexts, level).unwrap();
        let (exe, r) = compiler.executable().unwrap();
        if level != OptLevel::O0 {
            assert!(r.strength_reduced >= 2);
        }
        let (a, ao) = exe.instantiate(Linker::default(), 1000).unwrap();
        let (b, bo) = original.instantiate(1000).unwrap();
        assert_eq!(ao, bo);
        let mut a = a.unwrap();
        let mut b = b.unwrap();
        for &x in &args {
            for fuel in (0..=40).chain([64, 128, 512]) {
                let args = [WasmVal::I64(x)];
                assert_eq!(
                    exe.invoke(&mut a, 0, &args, fuel).unwrap(),
                    original.invoke(&mut b, 0, &args, fuel).unwrap(),
                    "{level:?} x={x:#x} fuel={fuel}"
                );
                assert_eq!(hash(&a), hash(&b));
                count += 1;
            }
        }
        println!(
            "WIDE {level:?}: {} -> {} operations",
            r.checkpoints[0].operations,
            r.checkpoints.last().unwrap().operations
        );
    }
    println!("WIDE_PARITY cases={count}");
}
