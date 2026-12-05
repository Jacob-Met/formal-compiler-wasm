use fcmp_abi::{
    fnv1a64, CompileError, ExecutionOutcome, FuncSig, SplitMix64, TrapReason, ValType, WasmVal,
};
use fcmp_instr_scalar::{Immediate, Instruction};
use fcmp_module_sections::parse_module;
use fcmp_type_stack::{analyze_defined, analyze_expression};
use std::io::Write;
use std::process::{Command, Output, Stdio};
use ValType::{I32, I64};
fn run(exe: &str, args: &[&str], input: &[u8]) -> Output {
    let mut p = Command::new(exe)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    p.stdin.take().unwrap().write_all(input).unwrap();
    p.wait_with_output().unwrap()
}
fn types() -> Vec<FuncSig> {
    vec![
        FuncSig::new(vec![], vec![I32]),
        FuncSig::new(vec![I32, I64], vec![I32, I64]),
        FuncSig::new(vec![], vec![I32, I64]),
    ]
}
fn leb(mut n: usize) -> Vec<u8> {
    let mut v = vec![];
    while n >= 128 {
        v.push((n as u8 & 127) | 128);
        n >>= 7;
    }
    v.push(n as u8);
    v
}
fn section(b: &mut Vec<u8>, id: u8, p: &[u8]) {
    b.push(id);
    b.extend(leb(p.len()));
    b.extend(p);
}
fn module(expr: &[u8]) -> Vec<u8> {
    let mut b = b"\0asm\x01\0\0\0".to_vec();
    section(
        &mut b,
        1,
        &[
            3, 96, 0, 1, 127, 96, 2, 127, 126, 2, 127, 126, 96, 0, 2, 127, 126,
        ],
    );
    section(&mut b, 3, &[1, 0]);
    let mut payload = vec![1];
    payload.extend(leb(expr.len() + 1));
    payload.push(0);
    payload.extend(expr);
    section(&mut b, 10, &payload);
    b
}
type Effect = (&'static [ValType], &'static [ValType]);
fn no_effect(i: &Instruction) -> Result<Effect, CompileError> {
    Err(CompileError::TranslationValidationFailure(format!(
        "unexpected ordinary opcode {}",
        i.opcode
    )))
}
fn hex(bs: &[u8]) -> String {
    bs.iter().map(|b| format!("{b:02x}")).collect()
}
#[test]
fn control_conformance_matches_wabt_and_v8() {
    let cases: &[(&[u8], bool)] = &[
        (&[0, 0x1b, 0x0b], true),
        (&[0, 0x42, 0, 0x0b], false),
        (&[0, 2, 127, 0x0b, 0x0b], false),
        (&[0x41, 7, 0x42, 9, 2, 1, 0x0c, 0, 0x0b, 0x1a, 0x0b], true),
        (&[0x41, 7, 0x41, 9, 2, 1, 0x0c, 0, 0x0b, 0x1a, 0x0b], false),
        (&[0x41, 7, 0x42, 9, 0x41, 1, 4, 1, 0x0b, 0x1a, 0x0b], true),
        (&[0x41, 1, 4, 127, 0x41, 2, 0x0b, 0x0b], false),
        (&[0x41, 1, 4, 127, 0x41, 2, 5, 0x41, 3, 0x0b, 0x0b], true),
        (&[0x41, 1, 4, 127, 0x41, 2, 5, 0x42, 3, 0x0b, 0x0b], false),
        (&[0, 0x41, 1, 0x0d, 0, 0x0b], true),
        (
            &[
                2, 127, 2, 126, 0, 0x0e, 1, 0, 1, 0x0b, 0x1a, 0x41, 3, 0x0b, 0x0b,
            ],
            true,
        ),
        (
            &[
                2, 127, 2, 126, 0, 0x42, 17, 0x41, 0, 0x0e, 1, 0, 1, 0x0b, 0x1a, 0x41, 3, 0x0b,
                0x0b,
            ],
            false,
        ),
        (&[0, 0x0e, 1, 1, 0, 0x0b], false),
        (&[0x41, 1, 0x0f, 0x0b], true),
        (&[0, 0x0f, 0x42, 1, 0x0b], false),
        (&[0, 0xd0, 0x70, 0x41, 0, 0x1b, 0x1a, 0x41, 1, 0x0b], false),
        (
            &[0, 0xd0, 0x70, 0x41, 0, 0x1c, 1, 0x70, 0x1a, 0x41, 1, 0x0b],
            true,
        ),
        (&[0x41], false),
        (&[0, 0x0b, 0x01], false),
        (&[2, 64, 0, 0x0e, 1, 0, 1, 0x0b, 0x41, 1, 0x0b], false),
    ];
    let mut corpus = String::new();
    let tys = types();
    for (k, &(expr, expected)) in cases.iter().enumerate() {
        let bytes = module(expr);
        let wabt = run("wasm-validate", &["-"], &bytes);
        assert_eq!(
            wabt.status.success(),
            expected,
            "WABT fixture {k}: {}",
            String::from_utf8_lossy(&wabt.stderr)
        );
        let typed = analyze_expression(expr, &tys, &[I32], no_effect, |_, _, _| {});
        assert_eq!(typed.is_ok(), expected, "typed fixture {k}: {typed:?}");
        let m = parse_module(&bytes);
        assert_eq!(m.is_ok(), expected, "module fixture {k}");
        if let Ok(m) = m {
            assert_eq!(
                analyze_defined(&m, 0, no_effect, |_, _, _| {}).unwrap(),
                typed.unwrap()
            );
        }
        corpus.push_str(&hex(&bytes));
        corpus.push('\n');
    }
    let js="for(const x of require('fs').readFileSync(0,'utf8').trim().split(/\\s+/)) console.log(+WebAssembly.validate(Buffer.from(x,'hex')))";
    let v8 = run("node", &["-e", js], corpus.as_bytes());
    assert!(v8.status.success());
    let observed: Vec<_> = String::from_utf8(v8.stdout)
        .unwrap()
        .lines()
        .map(|x| x == "1")
        .collect();
    assert_eq!(observed, cases.iter().map(|x| x.1).collect::<Vec<_>>());
}

// Core 2.0 requires a singleton result vector for typed select. WABT
// 1.0.x accepts this empty annotation in a dead frame; V8 checks it.
#[test]
fn empty_typed_select_annotation_is_rejected() {
    let expr = [0, 0x1c, 0, 0x0b];
    let bytes = module(&expr);
    assert!(analyze_expression(&expr, &[], &[I32], no_effect, |_, _, _| {}).is_err());
    assert!(parse_module(&bytes).is_err());
    let oracle = run(
        "node",
        &[
            "-e",
            "console.log(WebAssembly.validate(require('fs').readFileSync(0)))",
        ],
        &bytes,
    );
    assert!(oracle.status.success());
    assert_eq!(oracle.stdout, b"false\n");
}

#[test]
fn compiler_observes_frame_floor_unknowns_and_refinement() {
    let code = [2, 127, 0, 0x1b, 0x41, 1, 0x0d, 0, 0x0b, 0x0b];
    let mut trace = vec![];
    let stats = analyze_expression(&code, &[], &[I32], no_effect, |pc, _, v| {
        trace.push((
            pc,
            v.values.to_vec(),
            v.frame_height,
            v.control_depth,
            v.unreachable,
        ))
    })
    .unwrap();
    assert_eq!(stats.max_control_depth, 2);
    assert_eq!(stats.max_operands, 2);
    assert_eq!(trace[2], (3, vec![None], 0, 2, true));
    assert_eq!(trace[4], (6, vec![Some(I32)], 0, 2, true));
    assert_eq!(trace.last().unwrap(), &(9, vec![Some(I32)], 0, 0, false));
    let sig = FuncSig::new(vec![I32, I64], vec![I32]);
    let good = [0x41, 1, 0x42, 2, 3, 0, 0x41, 0, 0x0d, 0, 0x1a, 0x0b, 0x0b];
    assert!(analyze_expression(
        &good,
        std::slice::from_ref(&sig),
        &[I32],
        no_effect,
        |_, _, _| {}
    )
    .is_ok());
    let mut wrong = good.to_vec();
    wrong.splice(6..6, [0x1a]);
    assert!(analyze_expression(&wrong, &[sig], &[I32], no_effect, |_, _, _| {}).is_err());
}

#[test]
fn executed_join_matches_seeded_results_fuel_and_full_memory() {
    let wat = r#"(module (import "env" "tick" (func $tick)) (memory (export "m") 1)
        (func (export "f") (param i32 i32 i32) (result i32 i64)
          (local i32) call $tick local.get 0
          if (result i32) call $tick local.get 1 else call $tick local.get 2 end local.set 3
          call $tick i32.const 3 local.get 3 i32.store
          call $tick local.get 3 i64.const 7))"#;
    let w = run("wat2wasm", &["-", "--output=-"], wat.as_bytes());
    assert!(w.status.success(), "{}", String::from_utf8_lossy(&w.stderr));
    let m = parse_module(&w.stdout).unwrap();
    fn resolve(i: &Instruction) -> Result<Effect, CompileError> {
        match (i.opcode, &i.immediate) {
            (0x10, Immediate::Index(0)) => Ok((&[], &[])),
            (0x20, Immediate::Index(0..=3)) => Ok((&[], &[I32])),
            (0x21, Immediate::Index(3)) => Ok((&[I32], &[])),
            (0x36, Immediate::Mem(_)) => Ok((&[I32, I32], &[])),
            _ => no_effect(i),
        }
    }
    assert!(analyze_defined(&m, 0, resolve, |_, _, _| {}).is_err());
    let mut ends = vec![];
    let profile = analyze_defined(&m, 1, resolve, |_, i, v| {
        if i.opcode == 0x0b {
            ends.push(v.values.to_vec())
        }
    })
    .unwrap();
    assert_eq!(profile.max_operands, 2);
    assert_eq!(ends, vec![vec![Some(I32)], vec![Some(I32), Some(I64)]]);
    let js = r#"const fs=require('fs');const rows=fs.readFileSync(0,'utf8').trim().split('\n');const mod=new WebAssembly.Module(Buffer.from(rows.shift(),'hex'));
      for(const row of rows){let [c,a,b,fuel]=row.split(' ').map(Number);const inst=new WebAssembly.Instance(mod,{env:{tick(){if(fuel===0)throw Error('fuel');fuel--;}}});let tag,val=0,other=0;
      try {const out=inst.exports.f(c,a,b);tag='v';val=out[0]>>>0;other=Number(out[1]);}catch(e){if(e.message!=='fuel')throw e;tag='t';}
      let h=0xcbf29ce484222325n;for(const byte of new Uint8Array(inst.exports.m.buffer))h=BigInt.asUintN(64,(h^BigInt(byte))*0x100000001b3n);
      console.log([tag,val,other,fuel,h].join(' '));}"#;
    let mut rows = hex(&w.stdout);
    rows.push('\n');
    let mut rng = SplitMix64::new(0x9d7a);
    let mut expected = vec![];
    for k in 0..48 {
        let cond = k % 2;
        let a = rng.next_u64() as u32;
        let b = rng.next_u64() as u32;
        let fuel = (k % 7) as u64;
        rows.push_str(&format!("{cond} {a} {b} {fuel}\n"));
        let chosen = if cond == 1 { a } else { b };
        let mut memory = vec![0u8; 65536];
        if fuel >= 3 {
            memory[3..7].copy_from_slice(&chosen.to_le_bytes());
        }
        let outcome = if fuel < 4 {
            ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                remaining_fuel: 0,
            }
        } else {
            ExecutionOutcome::Values {
                results: vec![WasmVal::I32(chosen), WasmVal::I64(7)],
                remaining_fuel: fuel - 4,
            }
        };
        expected.push((outcome, fnv1a64(&memory)));
    }
    let r = run("node", &["-e", js], rows.as_bytes());
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    let output = String::from_utf8(r.stdout).unwrap();
    let mut observed = vec![];
    for row in output.lines() {
        let col: Vec<_> = row.split_whitespace().collect();
        let fuel = col[3].parse().unwrap();
        let out = if col[0] == "v" {
            ExecutionOutcome::Values {
                results: vec![
                    WasmVal::I32(col[1].parse().unwrap()),
                    WasmVal::I64(col[2].parse().unwrap()),
                ],
                remaining_fuel: fuel,
            }
        } else {
            assert_eq!(col[0], "t");
            ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                remaining_fuel: fuel,
            }
        };
        observed.push((out, col[4].parse().unwrap()));
    }
    assert_eq!(observed, expected);
}
