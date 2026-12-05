//! Local Wasm 2.0 typing judgments. Each case uses a prescribed signature,
//! operand tag, alignment or lane according to its family. Only the workspace
//! loader reads these pairs; they are never dispatched for execution.
#[path = "support/binary.rs"]
mod binary;
#[path = "support/probe.rs"]
mod probe;
use fcmp_abi::{CompileError, FuncSig, SplitMix64, ValType::*};
use fcmp_module_sections::parse_module;
use fcmp_wat_encoder::{Export, Op, WasmModuleBuilder};
use std::collections::HashSet;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(msg: &str) -> CompileError {
    CompileError::TranslationValidationFailure(msg.to_owned())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Family {
    Unreachable,
    MultiIf,
    MultiLoop,
    ReferenceSelect,
    NumericSelect,
    Memory,
    BoundsTrap,
    VectorLane,
    BranchTable,
    ImplicitElse,
    BranchFloor,
}
const FAMILIES: [Family; 11] = [
    Family::Unreachable,
    Family::MultiIf,
    Family::MultiLoop,
    Family::ReferenceSelect,
    Family::NumericSelect,
    Family::Memory,
    Family::BoundsTrap,
    Family::VectorLane,
    Family::BranchTable,
    Family::ImplicitElse,
    Family::BranchFloor,
];

fn pair(family: Family, rng: &mut SplitMix64) -> Result<(Vec<u8>, Vec<u8>, usize)> {
    let mut data = [0u8; 32];
    for word in data.chunks_exact_mut(8) {
        word.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    let a = probe::Inputs {
        x: rng.next_u64() as i32,
        y: rng.next_u64() as i32,
        wide: rng.next_u64() as i64,
        condition: (rng.next_u64() % 2) as i32,
        iterations: (1 + rng.next_u64() % 5) as i32,
        bytes: data,
        lane: (rng.next_u64() % 4) as usize,
        alignment: (rng.next_u64() % 3) as u8,
        start: (1 + 2 * (rng.next_u64() % 8)) as usize,
        offset: (rng.next_u64() % 3) as u32,
    };

    let mut m = WasmModuleBuilder::new();
    m.memory(1, Some(1))?;
    let swap = m.intern_type(FuncSig::new(vec![I32, I64], vec![I64, I32]))?;
    let identity = m.intern_type(FuncSig::new(vec![I32], vec![I32]))?;
    m.function(FuncSig::new(vec![], vec![]), &[], vec![])?;
    let index = m.function(
        FuncSig::new(vec![], vec![I32]),
        &[I32, FuncRef],
        vec![Op::I32Const(0)],
    )?;
    m.export("probe", Export::Function(index));
    m.data(16, a.bytes.to_vec());
    let body = probe::build(family, &a, swap, identity)?;
    let (positive, mark) = binary::install(&m.encode()?, &body.bytes, body.mark)?;
    let mut negative = positive.clone();
    negative[mark] = body.invalid;
    Ok((positive, negative, mark))
}
#[test]
fn complete_local_module_type_matrix() {
    let mut rng = SplitMix64::new(0xe192_00f3_ab47_1c57);
    let mut seen = HashSet::new();
    for round in 0..40 {
        for family in FAMILIES {
            let (positive, negative, mark) = pair(family, &mut rng).unwrap();
            let clean = parse_module(&positive)
                .unwrap_or_else(|e| panic!("positive {family:?} #{round}: {e:?}"));
            assert_eq!(clean.encode(), positive);
            assert_eq!(clean.bodies().len(), 2);
            assert_eq!(clean.exports()[0].name, "probe");
            assert_eq!(positive.len(), negative.len());
            assert_eq!(
                positive
                    .iter()
                    .zip(&negative)
                    .enumerate()
                    .filter(|(_, (a, b))| a != b)
                    .map(|(i, _)| i)
                    .collect::<Vec<_>>(),
                vec![mark]
            );
            let error = parse_module(&negative)
                .expect_err("ill-typed local fixture must fail before execution");
            assert!(
                matches!(
                    error,
                    CompileError::OperandStackTypeMismatch { .. }
                        | CompileError::TranslationValidationFailure(_)
                        | CompileError::ControlFrameUnbalanced { .. }
                ),
                "{family:?}: {error:?}"
            );
            assert!(seen.insert(positive));
            assert!(seen.insert(negative));
        }
    }
    assert_eq!(seen.len(), 880);
    eprintln!("local loader accepted 440 unique positives and rejected 440 one-site type changes in 11 families, 40 pairs each");
}
#[test]
fn deterministic_inputs_and_ordinary_framing_errors() {
    let mut a = SplitMix64::new(342);
    let mut b = SplitMix64::new(342);
    for family in FAMILIES {
        let (bytes, _, _) = pair(family, &mut a).unwrap();
        assert_eq!(bytes, pair(family, &mut b).unwrap().0);
        assert!(matches!(
            parse_module(&bytes[..7]),
            Err(CompileError::MalformedModuleHeader)
        ));
        assert!(matches!(
            parse_module(&bytes[..bytes.len() - 1]),
            Err(CompileError::SectionBoundsMismatch { .. })
        ));
    }
}
