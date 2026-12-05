use fcmp_abi::{SplitMix64, WasmVal};
use fcmp_instcombine as pass;
use fcmp_ir_interp::Program;
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn assemble(wat: &str) -> Vec<u8> {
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
        .write_all(wat.as_bytes())
        .unwrap();
    let o = child.wait_with_output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    o.stdout
}
fn count(f: &fcmp_ir_interp::FuncIr) -> usize {
    f.blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter(|s| s.op.is_some())
        .count()
}
fn input_reads(f: &fcmp_ir_interp::FuncIr) -> usize {
    f.blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter_map(|s| s.op.as_ref())
        .map(|op| op.inputs.len())
        .sum()
}
fn reg(w: u32, n: u64) -> WasmVal {
    if w == 32 {
        WasmVal::I32(n as u32)
    } else {
        WasmVal::I64(n)
    }
}
fn check_layout(a: &Program, b: &Program) {
    for (x, y) in a.functions.iter().zip(&b.functions) {
        assert_eq!(x.blocks.len(), y.blocks.len());
        for (p, q) in x.blocks.iter().zip(&y.blocks) {
            assert_eq!(
                p.steps.iter().map(|s| s.offset).collect::<Vec<_>>(),
                q.steps.iter().map(|s| s.offset).collect::<Vec<_>>()
            );
        }
    }
}
#[test]
fn algebraic_rules_fire_individually_in_both_widths() {
    let mut wat = String::from("(module ");
    let mut names = vec![];
    for w in [32u32, 64] {
        let ty = format!("i{w}");
        let a = "local.get 0";
        let b = "local.get 1";
        let zero = format!("{ty}.const 0");
        let one = format!("{ty}.const 1");
        let max = format!("{ty}.const -1");
        let mask_shift = format!("{ty}.const {w}");
        let mut add = |label: &str, body: String, cmp: bool| {
            wat += &format!(
                "(func (param {ty} {ty}) (result {}) {body})\n",
                if cmp { "i32" } else { &ty }
            );
            names.push((w, label.to_string()));
        };
        for (op, c) in [
            ("add", &zero),
            ("sub", &zero),
            ("mul", &one),
            ("mul", &zero),
            ("and", &max),
            ("and", &zero),
            ("or", &zero),
            ("or", &max),
            ("xor", &zero),
        ] {
            add(op, format!("{a} {c} {ty}.{op}"), false);
        }
        for op in ["shl", "shr_s", "shr_u", "rotl", "rotr"] {
            add(op, format!("{a} {mask_shift} {ty}.{op}"), false);
            add(op, format!("{zero} {b} {ty}.{op}"), false);
        }
        for op in ["shr_s", "rotl", "rotr"] {
            add(op, format!("{max} {a} {ty}.{op}"), false);
        }
        for op in [
            "and", "or", "sub", "xor", "eq", "ne", "lt_s", "lt_u", "gt_s", "gt_u", "le_s", "le_u",
            "ge_s", "ge_u",
        ] {
            add(
                op,
                format!("{a} {a} {ty}.{op}"),
                !["and", "or", "sub", "xor"].contains(&op),
            );
        }
        for (op, x, y) in [
            ("lt_u", a, zero.as_str()),
            ("gt_u", a, &max),
            ("le_u", a, &max),
            ("ge_u", a, &zero),
            ("gt_u", &zero, a),
            ("lt_u", &max, a),
            ("ge_u", &max, a),
            ("le_u", &zero, a),
        ] {
            add(op, format!("{x} {y} {ty}.{op}"), true);
        }
        for op in ["and", "or"] {
            add(
                "De Morgan",
                format!("{a} {max} {ty}.xor {b} {max} {ty}.xor {ty}.{op}"),
                false,
            );
        }
        for op in ["add", "mul", "and", "or", "xor"] {
            add(
                "reassociate",
                format!("{a} {ty}.const 13 {ty}.{op} {ty}.const -7 {ty}.{op}"),
                false,
            );
        }
        for op in [
            "eq", "ne", "lt_s", "lt_u", "gt_s", "gt_u", "le_s", "le_u", "ge_s", "ge_u",
        ] {
            add(
                "negate comparison",
                format!("{a} {b} {ty}.{op} i32.eqz"),
                true,
            );
        }
        for (op, inner) in [("and", "or"), ("or", "and"), ("xor", "xor")] {
            add(
                "nested",
                format!("{a} {b} {a} {ty}.{inner} {ty}.{op}"),
                false,
            );
        }
        add(
            "rotate",
            format!("{a} {b} {ty}.shl {a} {mask_shift} {b} {ty}.sub {ty}.shr_u {ty}.or"),
            false,
        );
        add(
            "rotate constant",
            format!(
                "{a} {ty}.const 7 {ty}.shl {a} {ty}.const {} {ty}.shr_u {ty}.or",
                w - 7
            ),
            false,
        );
        for op in ["clz", "ctz", "popcnt", "eqz"] {
            add(op, format!("{zero} {ty}.{op}"), op == "eqz");
        }
    }
    wat.push(')');
    let bytes = assemble(&wat);
    let base = Program::compile(&bytes).unwrap();
    let (opt, stats) = pass::compile(&bytes).unwrap();
    check_layout(&base, &opt);
    let mut left = base.instantiate(100).unwrap().0.unwrap();
    let mut right = opt.instantiate(100).unwrap().0.unwrap();
    let mut rng = SplitMix64::new(0x86b17499);
    let mut trajectories = 0;
    for (i, (w, name)) in names.iter().enumerate() {
        assert!(
            count(&opt.functions[i]) < count(&base.functions[i])
                || input_reads(&opt.functions[i]) < input_reads(&base.functions[i]),
            "unreduced {w} {name} function {i}"
        );
        let shift_values = [
            0,
            1,
            31,
            32,
            33,
            63,
            64,
            65,
            127,
            u64::MAX,
            1u64 << 63,
            0x80000000,
        ];
        for (j, &k) in shift_values.iter().enumerate() {
            let x = if j % 3 == 0 { !k } else { rng.next_u64() };
            for fuel in [0, 3, 100] {
                let args = [reg(*w, x), reg(*w, k)];
                let a = base.invoke(&mut left, i as u32, &args, fuel).unwrap();
                let b = opt.invoke(&mut right, i as u32, &args, fuel).unwrap();
                assert_eq!(a, b, "{w} {name} x={x:x} k={k} fuel={fuel}");
                trajectories += 1;
            }
        }
    }
    eprintln!("{} independently reduced functions, {trajectories} interpreter comparisons; rules {:?}, dead {}",names.len(),stats.rewrites,stats.dead_operations);
    assert!(
        stats.rewrites.contains_key("De Morgan")
            && stats
                .rewrites
                .contains_key("rotate from complementary shifts")
    );
}

const STATEFUL: &str = r#"(module
 (memory 1)
 (func (param i32 i32) (result i32)
   i32.const 0 local.get 0 i32.const 0 i32.add i32.store
   local.get 0 local.get 1 i32.div_s
   i32.const 16 local.get 1 i32.store)
 (func (param i32 i32 i32) (result i32 i32) (local $a i32) (local $b i32) (local $n i32)
   local.get 0 local.get 1 local.get 2
   loop $again (param i32 i32 i32) (result i32 i32)
     local.set $n local.set $b local.set $a
     local.get $n i32.eqz
     if (result i32 i32)
       local.get $a local.get $b
     else
       local.get $b i32.const 0 i32.xor local.get $a i32.const 0 i32.add
       local.get $n i32.const 1 i32.sub br $again
     end
   end)
 (func (param i32 i32) (result i32)
    local.get 0 local.get 1 call 0 i32.const 0 i32.add)
 (func (param i32 i32) (result i32) (local $q i32) (local $p i32)
    local.get 0 i32.const -1 i32.xor local.set $p
    local.get 1 i32.const -1 i32.xor local.tee $q local.get $p i32.and local.get $q i32.xor)
 (func (param i32 i32) (result i32)
    local.get 0 local.get 1 i32.shl local.get 0 i32.const 32 local.get 1 i32.sub i32.shr_s i32.or)
 (func (param i32 i32) (result i32)
    local.get 0 local.get 1 i32.shl local.get 0 local.get 1 i32.shr_u i32.or)
 (func (param f32) (result f32) local.get 0 local.get 0 f32.sub)
 (func (param i32) (result i32) i32.const 0 local.get 0 i32.const 0 i32.add i32.store i32.const 0 i32.load)
 (func (param i32 i32) (result i32) local.get 0 local.get 1 i32.div_s drop i32.const 0)
 (func (param i32 i32) (result i32) local.get 0 local.get 1 i32.rem_u drop i32.const 1)
)"#;
#[test]
fn effects_traps_memory_and_parallel_backedges() {
    let bytes = assemble(STATEFUL);
    let a = Program::compile(&bytes).unwrap();
    let (b, _) = pass::compile(&bytes).unwrap();
    check_layout(&a, &b);
    for i in [4, 5, 6, 8, 9] {
        assert_eq!(
            count(&a.functions[i]),
            count(&b.functions[i]),
            "invalid reduction in {i}"
        );
    }
    let mut l = a.instantiate(100).unwrap().0.unwrap();
    let mut r = b.instantiate(100).unwrap().0.unwrap();
    let mut calls = 0;
    let mut stored = 0;
    let mut trapped = 0;
    for k in 0..43u32 {
        for (f, values) in [
            (0, vec![0x80000000, 0]),
            (0, vec![0x80000000, u32::MAX]),
            (2, vec![217, 3]),
            (1, vec![313, 819, k % 7]),
            (3, vec![0x12345678, 0x0000ffff]),
            (4, vec![0xf00000a2, k]),
            (5, vec![0x80000003, k]),
            (7, vec![k]),
            (8, vec![k, 0]),
            (9, vec![k, 0]),
        ] {
            let args: Vec<_> = values.into_iter().map(WasmVal::I32).collect();
            let fuel = if k % 5 == 0 { 150 } else { u64::from(k % 25) };
            let left = a.invoke(&mut l, f, &args, fuel).unwrap();
            let right = b.invoke(&mut r, f, &args, fuel).unwrap();
            assert_eq!(left, right, "f{f} fuel={fuel}");
            assert_eq!(
                l.memory.as_ref().unwrap().fnv1a64(),
                r.memory.as_ref().unwrap().fnv1a64()
            );
            if let fcmp_abi::ExecutionOutcome::Trapped { .. } = left {
                trapped += 1;
            }
            if f == 7 && fuel >= 8 {
                stored += 1;
            }
            calls += 1;
        }
    }
    for x in [0, 0x80000000, 0x7fc12345, 0x7f800000] {
        let arg = [WasmVal::F32Bits(x)];
        assert_eq!(
            a.invoke(&mut l, 6, &arg, 10).unwrap(),
            b.invoke(&mut r, 6, &arg, 10).unwrap()
        );
    }
    assert!(stored > 0 && trapped > 0);
    eprintln!("stateful trajectories {calls}, traps {trapped}, full linear-memory FNV per call");
}
#[test]
fn source_metered_executable_runs_combined_graphs() {
    use fcmp_abi::{FuncSig, ValType::I32};
    use fcmp_fuel_insert::{CompilerModule, Context};
    let bytes=assemble("(module (func (param i32 i32) (result i32) local.get 0 i32.const 0 i32.add local.get 1 i32.xor))");
    let ctx = Context {
        types: vec![FuncSig::new(vec![I32, I32], vec![I32])],
        functions: vec![0],
        ..Default::default()
    };
    let m = CompilerModule::compile(&bytes, &[ctx]).unwrap();
    let a = m.executable().unwrap();
    let mut b = m.executable().unwrap();
    let before = count(&b.functions_mut()[0]);
    let stats = pass::combine_executable(&mut b).unwrap();
    assert!(count(&b.functions_mut()[0]) < before && !stats.rewrites.is_empty());
    let mut l = a.instantiate(Default::default(), 200).unwrap().0.unwrap();
    let mut r = b.instantiate(Default::default(), 200).unwrap().0.unwrap();
    for f in 0..16 {
        let args = [WasmVal::I32(0x7fffffff), WasmVal::I32(0x80000001)];
        assert_eq!(
            a.invoke(&mut l, 0, &args, f).unwrap(),
            b.invoke(&mut r, 0, &args, f).unwrap()
        );
    }
}
#[test]
fn compiler_delegates_invalid_input_to_workspace_validation() {
    // Ordinary incomplete editor input should return the same error family.
    assert!(pass::compile(&[]).is_err());
}

#[test]
fn constant_arithmetic_matches_interpreter_at_width_boundaries() {
    let mut wat = String::from("(module ");
    let mut rng = SplitMix64::new(230912);
    let mut cases = Vec::new();
    for w in [32, 64] {
        let ty = format!("i{w}");
        for op in [
            "add", "sub", "mul", "and", "or", "xor", "shl", "shr_s", "shr_u", "rotl", "rotr", "eq",
            "ne", "lt_s", "lt_u", "gt_s", "gt_u", "le_s", "le_u", "ge_s", "ge_u",
        ] {
            let cmp = [
                "eq", "ne", "lt_s", "lt_u", "gt_s", "gt_u", "le_s", "le_u", "ge_s", "ge_u",
            ]
            .contains(&op);
            for (a, b) in [
                (u64::MAX, 1),
                (1u64 << (w - 1), w as u64),
                (rng.next_u64(), rng.next_u64()),
            ] {
                let (x, y) = if w == 32 {
                    (a as i32 as i64, b as i32 as i64)
                } else {
                    (a as i64, b as i64)
                };
                wat += &format!(
                    "(func (result {}) {ty}.const {x} {ty}.const {y} {ty}.{op})\n",
                    if cmp { "i32" } else { &ty }
                );
                cases.push((w, op, x, y));
            }
        }
    }
    wat.push(')');
    let bytes = assemble(&wat);
    let base = Program::compile(&bytes).unwrap();
    let (after, _) = pass::compile(&bytes).unwrap();
    let mut l = base.instantiate(50).unwrap().0.unwrap();
    let mut r = after.instantiate(50).unwrap().0.unwrap();
    for (i, case) in cases.iter().enumerate() {
        assert_eq!(count(&after.functions[i]), 1, "{case:?}");
        assert_eq!(
            base.invoke(&mut l, i as u32, &[], 20).unwrap(),
            after.invoke(&mut r, i as u32, &[], 20).unwrap(),
            "{case:?}"
        );
    }
    eprintln!("{} binary constant-fold vectors", cases.len());
}
