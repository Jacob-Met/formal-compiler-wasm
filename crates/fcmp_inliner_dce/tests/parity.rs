use fcmp_abi::{ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_inliner_dce::compile;
use fcmp_ir_interp::{Program, State};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn wat(text: &str) -> Vec<u8> {
    let mut child = Command::new("wat2wasm")
        .args(["-", "--output=-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}
fn digest(s: &State<'_>) -> Option<u64> {
    s.memory.as_ref().map(|m| m.fnv1a64())
}
fn run<'a>(
    base: &Program<'a>,
    opt: &Program<'a>,
    index: u32,
    args: &[WasmVal],
    fuel: u64,
) -> ExecutionOutcome {
    let (sa, a) = base.instantiate(100).unwrap();
    let (sb, b) = opt.instantiate(100).unwrap();
    assert_eq!(a, b);
    let (mut sa, mut sb) = (sa.unwrap(), sb.unwrap());
    let expected = base.invoke(&mut sa, index, args, fuel).unwrap();
    let got = opt.invoke(&mut sb, index, args, fuel).unwrap();
    assert_eq!(got, expected, "index {index} fuel {fuel}");
    assert_eq!(
        digest(&sa),
        digest(&sb),
        "memory at index {index} fuel {fuel}"
    );
    got
}
const MIX: &str = r#"(module
 (memory 1)
 (func $pair (param i32) (result i32 i32) (local i32)
   local.get 0 if (result i32 i32)
     local.get 0 i32.const 7 i32.mul local.get 1
   else i32.const 91 i32.const -1 end)
 (func $write (param i32 i32)
   i32.const 1 local.get 0 i32.store8
   local.get 0 local.get 1 i32.div_s drop
   local.get 1 i32.load drop
   local.get 0 i32.const 123 i32.xor drop)
 (func (param i32 i32) (result i32)
   local.get 0 call $pair drop
   local.get 0 local.get 1 call $write
   local.get 0 call $pair drop i32.add)
 (func (param i32) (result i32)
   local.get 0 if (result i32 i32) i32.const 9 i32.const 21 else i32.const 5 i32.const 33 end drop)
 (func (param i32) (result i32) (local i32)
   block $done loop $again local.get 0 i32.eqz br_if $done
    local.get 1 i32.const 3 i32.add local.set 1
    local.get 0 i32.const 1 i32.sub local.set 0 br $again end end i32.const 13)
 (func (param i32 i32 i32) local.get 0 local.get 1 local.get 2 memory.fill)
)"#;
#[test]
fn multireturn_dead_phis_traps_and_exact_memory_under_fuel() {
    let bytes = wat(MIX);
    let base = Program::compile(&bytes).unwrap();
    let (opt, s) = compile(&bytes).unwrap();
    assert_eq!(s.inlined_calls, 3);
    assert!(s.dead_operations >= 3 && s.removed_formals >= 2, "{s:?}");
    for b in &opt.functions[2].blocks {
        assert!(b.steps.iter().all(|s|!matches!(&s.op,Some(op) if matches!(&op.opcode,fcmp_cfg_lifter::Opcode::Scalar(i) if i.opcode==0x10))));
    }
    for (x, y) in [(7, 0), (0, 7), (19, 4), (1, 65535), (1 << 31, u32::MAX)] {
        for fuel in 0..49 {
            run(&base, &opt, 2, &[WasmVal::I32(x), WasmVal::I32(y)], fuel);
        }
    }
    for x in 0..5 {
        for fuel in [0, 1, 4, 11, 27, 100] {
            run(&base, &opt, 3, &[WasmVal::I32(x)], fuel);
            run(&base, &opt, 4, &[WasmVal::I32(x)], fuel);
        }
    }
    let mut rng = SplitMix64::new(8991);
    for _ in 0..60 {
        let len = (rng.next_u64() % 165) as u32;
        let address = if len % 3 == 0 { 65500 } else { 0 };
        run(
            &base,
            &opt,
            5,
            &[WasmVal::I32(address), WasmVal::I32(37), WasmVal::I32(len)],
            rng.next_u64() % 45,
        );
    }
}
#[test]
fn direct_mutual_indirect_recursion_and_entry_charge() {
    let bytes = wat(r#"(module
      (type $sig (func (param i32) (result i32)))
      (table 1 funcref) (elem (i32.const 0) func $recur)
      (func $leaf (result i32) i32.const 5)
      (func $recur (type $sig) local.get 0 i32.eqz if (result i32) call $leaf
        else local.get 0 i32.const 1 i32.sub i32.const 0 call_indirect (type $sig) end)
      (func $a (param i32) (result i32) local.get 0 call $b)
      (func $b (param i32) (result i32) local.get 0 if (result i32)
        local.get 0 i32.const 1 i32.sub call $a else call $leaf end))"#);
    let base = Program::compile(&bytes).unwrap();
    let (opt, s) = compile(&bytes).unwrap();
    assert!(s.recursive_functions >= 3 && s.retained_for_depth > 0);
    for (i, n) in [(1, 1022), (1, 1023), (1, 1024), (2, 3), (2, 512)] {
        let out = run(&base, &opt, i, &[WasmVal::I32(n)], 65536);
        if i == 1 && n >= 1023 {
            assert!(matches!(
                out,
                ExecutionOutcome::Trapped {
                    reason: TrapReason::CallStackExhausted,
                    ..
                }
            ));
        }
    }
    let leaf = wat("(module (func $f (result i32) i32.const 42) (func (result i32) call $f))");
    let base = Program::compile(&leaf).unwrap();
    let (opt, s) = compile(&leaf).unwrap();
    assert_eq!(s.inlined_calls, 1);
    for fuel in 0..9 {
        run(&base, &opt, 1, &[], fuel);
    }
}
#[test]
fn instruction_size_boundary_and_malformed_inputs() {
    for (n, expected) in [(31, 1), (32, 0)] {
        // The function end is also a metered source instruction.
        let bytes = wat(&format!(
            "(module (func $f {}) (func call $f))",
            "nop ".repeat(n)
        ));
        let (_, s) = compile(&bytes).unwrap();
        assert_eq!(s.inlined_calls, expected, "body with {n} nops");
    }
    let valid = wat("(module (func (result i32) i32.const 9))");
    let mut wrong = valid.clone();
    let n = wrong.len();
    wrong[n - 3] = 0x42;
    assert!(compile(&wrong).is_err());
    for n in 0..valid.len() {
        let s = &valid[..n];
        assert_eq!(compile(s).is_err(), Program::compile(s).is_err());
    }
    let mut bad = valid;
    bad.push(10);
    bad.push(128);
    assert!(compile(&bad).is_err());
}
