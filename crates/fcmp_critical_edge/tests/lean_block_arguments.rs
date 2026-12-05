use fcmp_critical_edge::*;
use std::fmt::Write;
use std::process::Command;

// Export the compiled IDs, successor occurrences and argument vectors.
// Unsupported fixture operations must fail rather than acquire made-up behavior.
fn project(out: &mut String, name: &str, f: &Function) {
    let mut choices = String::new();
    writeln!(out, "def {name} : Program").unwrap();
    for (bid, block) in f.blocks.iter().enumerate() {
        let params: Vec<_> = block.params.iter().map(|d| d.id).collect();
        let mut ops = vec![];
        for op in &block.operations {
            let tag = match op.opcode {
                Opcode::Add => 0,
                Opcode::Sub => 1,
                Opcode::Const(WasmVal::I32(x)) => 100 + u64::from(x),
                opcode => panic!("unsupported fixture opcode {opcode:?}"),
            };
            let dest = op
                .result
                .map_or("none".into(), |d| format!("some {}", d.id));
            ops.push(format!("⟨{tag},{:?},{dest}⟩", op.inputs));
        }
        let (reads, edges, choice) = match &block.term {
            Term::Return(ids) => (ids.clone(), vec![], "none".into()),
            Term::Goto(e) => (vec![], vec![e], "some 0".into()),
            Term::If { condition, yes, no } => (
                vec![*condition],
                vec![yes, no],
                "some (if vs.headD 0 == 0 then 1 else 0)".into(),
            ),
            Term::Table {
                index,
                arms,
                default,
            } => (
                vec![*index],
                arms.iter().chain([default]).collect(),
                format!("some (min (vs.headD 0) {})", arms.len()),
            ),
            Term::Trap(TrapReason::UnreachableExecuted) => {
                ops.push("⟨3,[],none⟩".into());
                (vec![], vec![], "none".into())
            }
            term => panic!("unsupported fixture terminator {term:?}"),
        };
        let edges: Vec<_> = edges
            .iter()
            .map(|e| format!("⟨{},{:?}⟩", e.target, e.args))
            .collect();
        writeln!(
            out,
            "  | {bid} => ⟨{params:?},[{}],{reads:?},[{}]⟩",
            ops.join(","),
            edges.join(",")
        )
        .unwrap();
        writeln!(choices, "  | {bid} => {choice}").unwrap();
    }
    writeln!(out,"  | _ => emptyBlock\ndef {name}Choice : Choose := fun b vs => match b with\n{choices}  | _ => none").unwrap();
}

// Rust and Lean must both agree with the independently specified observation.
// The two interpreters charge different fuel units; these finite examples have
// ample budget in both, and compare values or the reached guest trap.
fn compare(out: &mut String, name: &str, f: &Function, cases: &[(Vec<u32>, Option<Vec<u32>>)]) {
    project(out, name, f);
    for (input, expected) in cases {
        let args: Vec<_> = input.iter().copied().map(WasmVal::I32).collect();
        let actual = f.execute(&args, &mut [], 128).unwrap();
        let result = match actual {
            ExecutionOutcome::Values { results, .. } => {
                let values: Vec<_> = results
                    .into_iter()
                    .map(|v| match v {
                        WasmVal::I32(x) => x,
                        _ => panic!("non-i32 fixture result"),
                    })
                    .collect();
                assert_eq!(Some(&values), expected.as_ref());
                format!(".returned {values:?}")
            }
            ExecutionOutcome::Trapped {
                reason: TrapReason::UnreachableExecuted,
                ..
            } => {
                assert!(expected.is_none());
                ".trap".into()
            }
            other => panic!("unexpected execution outcome {other:?}"),
        };
        writeln!(
            out,
            "#guard entered {name} {} semantics {name}Choice 128 {input:?} == {result}",
            f.entry
        )
        .unwrap();
    }
}

#[test]
fn actual_lowered_and_split_graphs_agree_with_lean() {
    let mut out = String::from(include_str!(
        "../../../formal_specs/BlockArgSsaWellFormed.lean"
    ));
    out.push_str(
        r#"
namespace CompilerParity
open BlockArgSsaWellFormed
def semantics : Meaning
  | 0, [a,b] => some ((a.toUInt32 + b.toUInt32).toNat)
  | 1, [a,b] => some ((a.toUInt32 - b.toUInt32).toNat)
  | tag, [] => if tag >= 100 then some (tag-100) else none
  | _, _ => none
"#,
    );
    let sig = FuncSig::new(vec![ValType::I32; 3], vec![ValType::I32]);
    // Taken br_if returns argument 1. Fallthrough drops the branch operand
    // and computes wrapping addition of arguments 1 and 2.
    let body = [
        0x02, 0x7f, 0x20, 1, 0x20, 0, 0x0d, 0, 0x1a, 0x20, 1, 0x20, 2, 0x6a, 0x0b, 0x0b,
    ];
    let cases = [
        (vec![0, u32::MAX, 2], Some(vec![1])),
        (vec![1, 93, 42], Some(vec![93])),
        (vec![0, 93, 42], Some(vec![135])),
        (vec![u32::MAX, 42, 93], Some(vec![42])),
    ];
    let ctx = Context::default();
    let raw = lower_body(&body, &ctx, &sig, &[]).unwrap();
    let split = compile_body(&body, &ctx, &sig, &[]).unwrap();
    compare(&mut out, "raw", &raw, &cases);
    compare(&mut out, "split", &split, &cases);
    let trap = compile_body(&[0x00, 0x0b], &ctx, &sig, &[]).unwrap();
    compare(&mut out, "unreachableBody", &trap, &[(vec![0, 0, 0], None)]);

    // All three branch occurrences name one target, but carry distinct pairs.
    let param = |id| Def {
        id,
        ty: ValType::I32,
    };
    let edge = |args| Edge { target: 1, args };
    let table = Function {
        entry: 0,
        signature: FuncSig::new(vec![ValType::I32; 3], vec![ValType::I32; 2]),
        blocks: vec![
            Block {
                params: vec![param(7), param(9), param(11)],
                operations: vec![],
                fuel: 1,
                term: Term::Table {
                    index: 11,
                    arms: vec![edge(vec![7, 9]), edge(vec![9, 7])],
                    default: edge(vec![7, 7]),
                },
            },
            Block {
                params: vec![param(24), param(25)],
                operations: vec![],
                fuel: 1,
                term: Term::Return(vec![24, 25]),
            },
        ],
    };
    let relays = table.split_critical_edges().unwrap();
    assert_eq!(relays.blocks.len(), table.blocks.len() + 3);
    let pairs: Vec<_> = [
        (0, [42, 93]),
        (1, [93, 42]),
        (2, [42, 42]),
        (u32::MAX, [42, 42]),
    ]
    .into_iter()
    .map(|(key, pair)| (vec![42, 93, key], Some(pair.to_vec())))
    .collect();
    compare(&mut out, "table", &table, &pairs);
    compare(&mut out, "relays", &relays, &pairs);
    out.push_str("end CompilerParity\n");
    let path =
        std::env::temp_dir().join(format!("fcmp-block-arguments-{}.lean", std::process::id()));
    std::fs::write(&path, out).unwrap();
    let checked = Command::new("lean").arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let checked = checked.expect("workspace Lean verifier");
    assert!(
        checked.status.success(),
        "{}{}",
        String::from_utf8_lossy(&checked.stdout),
        String::from_utf8_lossy(&checked.stderr)
    );
}
