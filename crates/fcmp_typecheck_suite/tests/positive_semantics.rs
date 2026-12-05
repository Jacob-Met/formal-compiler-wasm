//! Only intact encoder positives and a fixed, well-typed store instruction
//! enter first-party execution in this test. Validation-only fixtures are
//! private to the separate conformance test binary.
use fcmp_abi::{fnv1a64, ExecutionOutcome, FuncSig, SplitMix64, TrapReason, ValType, WasmVal};
use fcmp_instr_simd128::{interpret, CompiledBlock};
use fcmp_module_sections::parse_module;
use fcmp_typecheck_suite::{lane_sum_module, lane_sum_outcome};

fn bytes16(rng: &mut SplitMix64) -> [u8; 16] {
    let mut bytes = [0; 16];
    for chunk in bytes.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    bytes
}
#[test]
fn original_typed_module_outcomes_match_lane_specification() {
    let mut rng = SplitMix64::new(0xd00b_5907);
    let mut covered = [[false; 6]; 4];
    for round in 0..384 {
        let (left, right) = (bytes16(&mut rng), bytes16(&mut rng));
        let lane = (round % 4) as u8;
        let fuel = ((round / 4) % 6) as u64;
        let original = lane_sum_module(left, right, lane).unwrap();
        let module = parse_module(&original).unwrap();
        let body = module.bodies()[0];
        assert_eq!((body[0], body.last()), (0, Some(&0x0b)));
        let code = &body[1..body.len() - 1];
        let sig = FuncSig::new(vec![], vec![ValType::I32]);
        let expected = lane_sum_outcome(left, right, lane, fuel).unwrap();
        assert_eq!(
            interpret(code, &sig, &[], false, &mut [], fuel).unwrap(),
            expected
        );
        assert_eq!(
            CompiledBlock::compile(code, sig, false)
                .unwrap()
                .execute(&[], &mut [], fuel)
                .unwrap(),
            expected
        );
        covered[lane as usize][fuel as usize] = true;
    }
    assert!(covered.into_iter().flatten().all(|v| v));
}
#[test]
fn fixed_typed_store_compares_full_memory_and_trap_outcomes() {
    // v128.store align=1 byte, offset=0. Arguments and fuel vary; its
    // instruction bytes are constant for every run.
    let code = [0xfd, 0x0b, 0, 0];
    let sig = FuncSig::new(vec![ValType::I32, ValType::V128], vec![]);
    let lowered = CompiledBlock::compile(&code, sig.clone(), true).unwrap();
    let mut rng = SplitMix64::new(0x72dc_2102);
    let mut success = 0;
    let mut exhausted = 0;
    let mut oob = 0;
    for i in 0..192 {
        let vector = bytes16(&mut rng);
        let mut initial = vec![0; 65536];
        initial[16..32].copy_from_slice(&bytes16(&mut rng));
        initial[65520..].fill(0xa5);
        let address = match i % 5 {
            0 => 65520,
            1 => 65521,
            2 => u32::MAX,
            3 => 1,
            _ => (rng.next_u64() % 65000) as u32,
        };
        let fuel = (i % 4) as u64;
        let args = [WasmVal::I32(address), WasmVal::V128(vector)];
        let mut expected_memory = initial.clone();
        let expected = if fuel == 0 {
            exhausted += 1;
            ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                remaining_fuel: 0,
            }
        } else if address > 65520 {
            oob += 1;
            ExecutionOutcome::Trapped {
                reason: TrapReason::OutOfBoundsMemoryAccess,
                remaining_fuel: fuel - 1,
            }
        } else {
            success += 1;
            let start = address as usize;
            expected_memory[start..start + 16].copy_from_slice(&vector);
            ExecutionOutcome::Values {
                results: vec![],
                remaining_fuel: fuel - 1,
            }
        };
        let mut interpreted = initial.clone();
        let mut compiled = initial;
        assert_eq!(
            interpret(&code, &sig, &args, true, &mut interpreted, fuel).unwrap(),
            expected
        );
        assert_eq!(
            lowered.execute(&args, &mut compiled, fuel).unwrap(),
            expected
        );
        let hash = fnv1a64(&expected_memory);
        assert_eq!(fnv1a64(&interpreted), hash);
        assert_eq!(fnv1a64(&compiled), hash);
        assert_eq!(compiled, expected_memory);
        assert_eq!(interpreted, expected_memory);
    }
    assert!(success > 0 && exhausted > 0 && oob > 0);
    eprintln!("192 fixed local store controls: {success} commits, {exhausted} fuel stops, {oob} bounds traps, exact full-page byte and FNV equality");
}
