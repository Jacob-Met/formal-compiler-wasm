use fcmp_abi::{ExecutionOutcome, SplitMix64, WasmVal};
use fcmp_alias_analysis::{analyze, classify, Access, Alias, MemoryEffect};
use fcmp_ir_interp::Program;
use fcmp_ssa_ir::{verify, ValueId};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn wasm(wat: &str) -> Vec<u8> {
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
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}
fn run(p: &Program<'_>, args: &[WasmVal], fuel: u64) -> (ExecutionOutcome, u64) {
    let (mut s, _) = p.instantiate(10000).unwrap();
    let s = s.as_mut().unwrap();
    let out = p.invoke(s, 0, args, fuel).unwrap();
    (out, s.memory.as_ref().unwrap().fnv1a64())
}
fn optimized<'a>(bytes: &'a [u8]) -> (Program<'a>, usize) {
    let mut p = Program::compile(bytes).unwrap();
    let mut n = 0;
    let funcs = analyze(bytes).unwrap();
    for (ir, a) in p.functions.iter_mut().zip(&funcs) {
        let (f, k) = a.forward_redundant_loads().unwrap();
        *ir = verify(&f).unwrap().lower();
        n += k;
    }
    (p, n)
}
#[test]
fn endpoint_oracle_and_unknowns() {
    let base = ValueId(9);
    let at = |p, w| Access::known(base, p, w);
    assert_eq!(classify(at(0, 4), at(4, 16)), Alias::NoAlias);
    assert_eq!(classify(at(0, 4), at(3, 16)), Alias::MayAlias);
    assert_eq!(classify(at(5, 0), at(0, 16)), Alias::NoAlias);
    assert_eq!(classify(at(5, 0), at(5, 0)), Alias::MustAlias);
    assert_eq!(classify(at(0, u64::MAX), at(u64::MAX, 1)), Alias::MayAlias);
    assert_eq!(classify(at(u64::MAX, 1), at(3, 8)), Alias::MayAlias);
    let unknown = Access {
        offset: None,
        ..at(0, 4)
    };
    assert_eq!(classify(unknown, unknown), Alias::MayAlias);
    assert_eq!(
        classify(
            Access {
                base: None,
                ..at(0, 4)
            },
            at(12, 4)
        ),
        Alias::MayAlias
    );
    assert_eq!(
        classify(
            Access {
                width: None,
                ..at(0, 4)
            },
            at(12, 4)
        ),
        Alias::MayAlias
    );
    let mut gen = SplitMix64::new(0xff309e48c);
    let mut counts = [0; 3];
    for k in 0..24000 {
        let x = gen.next_u64();
        let p = match k % 3 {
            0 => x,
            1 => u64::MAX - (x % 32),
            _ => x % 64,
        };
        let q = match k % 5 {
            0 => p,
            1 => gen.next_u64(),
            _ => p.wrapping_add(gen.next_u64() % 17).wrapping_sub(8),
        };
        let m = gen.next_u64() % 33;
        let n = if k % 4 == 0 { m } else { gen.next_u64() % 33 };
        let first = at(p, m);
        let mut second = at(q, n);
        if k % 7 == 0 {
            second.base = Some(ValueId(10));
        }
        let a = (u128::from(p), u128::from(p) + u128::from(m));
        let b = (u128::from(q), u128::from(q) + u128::from(n));
        let want = if first.base != second.base {
            Alias::MayAlias
        } else if a == b {
            Alias::MustAlias
        } else if a.1 > u128::from(u64::MAX) || b.1 > u128::from(u64::MAX) {
            Alias::MayAlias
        } else if m == 0 || n == 0 || a.0.max(b.0) >= a.1.min(b.1) {
            Alias::NoAlias
        } else {
            Alias::MayAlias
        };
        counts[match want {
            Alias::NoAlias => 0,
            Alias::MustAlias => 1,
            Alias::MayAlias => 2,
        }] += 1;
        assert_eq!(classify(first, second), want);
        assert_eq!(classify(second, first), want);
    }
    assert!(counts.iter().all(|x| *x > 0));
    eprintln!("24,000 widened oracle pairs {counts:?}");
}
#[test]
fn all_fixed_access_widths_come_from_validated_code() {
    let scalar = [
        ("i32.load", 4),
        ("i64.load", 8),
        ("f32.load", 4),
        ("f64.load", 8),
        ("i32.load8_s", 1),
        ("i32.load8_u", 1),
        ("i32.load16_s", 2),
        ("i32.load16_u", 2),
        ("i64.load8_s", 1),
        ("i64.load8_u", 1),
        ("i64.load16_s", 2),
        ("i64.load16_u", 2),
        ("i64.load32_s", 4),
        ("i64.load32_u", 4),
    ];
    let stores = [
        ("i32.store", 4),
        ("i64.store", 8),
        ("f32.store", 4),
        ("f64.store", 8),
        ("i32.store8", 1),
        ("i32.store16", 2),
        ("i64.store8", 1),
        ("i64.store16", 2),
        ("i64.store32", 4),
    ];
    let vector = [
        ("v128.load", 16),
        ("v128.load8x8_s", 8),
        ("v128.load8x8_u", 8),
        ("v128.load16x4_s", 8),
        ("v128.load16x4_u", 8),
        ("v128.load32x2_s", 8),
        ("v128.load32x2_u", 8),
        ("v128.load8_splat", 1),
        ("v128.load16_splat", 2),
        ("v128.load32_splat", 4),
        ("v128.load64_splat", 8),
        ("v128.load32_zero", 4),
        ("v128.load64_zero", 8),
    ];
    let mut text = "(module (memory 1) (func (param i32)".to_owned();
    let mut expected = vec![];
    for (op, w) in scalar.into_iter().chain(vector) {
        text += &format!(" local.get 0 {op} offset=513 drop");
        expected.push((w, false));
    }
    for (op, w) in stores {
        text += &format!(" local.get 0 {}.const 0 {op} offset=513", &op[..3]);
        expected.push((w, true));
    }
    text += " local.get 0 v128.const i32x4 0 0 0 0 v128.store offset=513";
    expected.push((16, true));
    for w in [1, 2, 4, 8] {
        for store in [false, true] {
            let op = if store { "store" } else { "load" };
            text += &format!(
                " local.get 0 v128.const i32x4 0 0 0 0 v128.{op}{}_lane offset=513 0",
                w * 8
            );
            if !store {
                text += " drop";
            }
            expected.push((w, store));
        }
    }
    text += "))";
    let bytes = wasm(&text);
    let a = analyze(&bytes).unwrap().remove(0);
    let mut observed = vec![];
    for i in a.function().blocks.iter().flat_map(|b| &b.instructions) {
        let (m, store) = match a.effect(i.id).unwrap() {
            MemoryEffect::Load(m) => (m, false),
            MemoryEffect::Store(m) => (m, true),
            _ => continue,
        };
        assert_eq!(m.offset, Some(513));
        assert_eq!(m.base, Some(a.function().arguments[0].0));
        observed.push((m.width.unwrap(), store));
    }
    assert_eq!(observed, expected);
}
const LOOP: &str = r#"(module (memory 1) (func (param $p i32) (param $n i32) (param $x i32) (result i32)
 (local $base i32) (local $sum i32)
 local.get $p local.set $base
 block $done loop $loop
   local.get $n i32.eqz br_if $done
   local.get $base i32.load8_u local.set $sum
   local.get $base local.get $x i32.store8 offset=1
   local.get $base i32.load8_u local.get $sum i32.add local.set $sum
   local.get $n i32.const 1 i32.and
   if (result i32) local.get $base i32.const -1 i32.add
   else local.get $p end local.set $base
   local.get $n i32.const 1 i32.sub local.set $n br $loop
 end end local.get $sum))"#;
#[test]
fn loops_joins_traps_and_first_fuel_failure_match() {
    let bytes = wasm(LOOP);
    let before = Program::compile(&bytes).unwrap();
    let (after, n) = optimized(&bytes);
    assert_eq!(n, 1);
    let mut draws = 0;
    for fuel in 0..85 {
        for (base, count) in [(1, 3), (0, 3), (u32::MAX, 2), (65535, 1), (8, 0)] {
            let args = [WasmVal::I32(base), WasmVal::I32(count), WasmVal::I32(223)];
            assert_eq!(run(&before, &args, fuel), run(&after, &args, fuel));
            draws += 1;
        }
    }
    let mut rng = SplitMix64::new(997011);
    for i in 0..250 {
        let v = rng.next_u64() as u32;
        let args = [
            WasmVal::I32(if i % 5 == 0 { v } else { v % 64 }),
            WasmVal::I32((rng.next_u64() % 7) as u32),
            WasmVal::I32(rng.next_u64() as u32),
        ];
        let fuel = if i % 2 == 0 {
            400
        } else {
            rng.next_u64() % 100
        };
        assert_eq!(run(&before, &args, fuel), run(&after, &args, fuel));
        draws += 1;
    }
    eprintln!("{draws} exact execution outcomes, remaining fuel and FNV-1a memories");
}
#[test]
fn dynamic_addresses_overlapping_writes_and_different_load_types() {
    for (write, expected) in [
        ("local.get 0 local.get 1 i32.store8 offset=3", 0),
        ("local.get 0 local.get 1 i32.store8 offset=4", 1),
        (
            "local.get 0 i32.const -1 i32.add local.get 1 i32.store8 offset=1",
            0,
        ),
        ("local.get 1 local.get 2 i32.store8", 0),
        ("local.get 0 local.get 1 i32.const 2 memory.fill", 0),
        ("i32.const 0 memory.grow drop", 0),
        ("local.get 0 i32.load8_s drop", 1),
        ("call 1", 0),
    ] {
        let text=format!("(module (memory 1) (func (param i32 i32 i32) (result i32) local.get 0 i32.load drop {write} local.get 0 i32.load) (func))");
        let bytes = wasm(&text);
        let a = Program::compile(&bytes).unwrap();
        let (b, count) = optimized(&bytes);
        assert_eq!(count, expected, "{write}");
        for p in [0, 2, 65532, u32::MAX] {
            let args = [WasmVal::I32(p), WasmVal::I32(239), WasmVal::I32(17)];
            for fuel in [3, 7, 50] {
                assert_eq!(run(&a, &args, fuel), run(&b, &args, fuel), "{write}");
            }
        }
    }
    let bytes=wasm("(module (memory 1) (func (param i32) (result i32) local.get 0 i32.load8_s drop local.get 0 i32.load8_u))");
    assert_eq!(optimized(&bytes).1, 0);
}
#[test]
fn malformed_modules_and_invalid_types_are_results() {
    let full=wasm("(module (memory 1) (func (param i32) (result i32) local.get 0 i32.load offset=4294967295))");
    let funcs = analyze(&full).unwrap();
    assert_eq!(funcs.len(), 1);
    for end in 0..full.len() {
        // Some section-boundary prefixes are complete modules.
        assert_eq!(
            analyze(&full[..end]).is_ok(),
            fcmp_ssa_ir::from_wasm(&full[..end]).is_ok()
        );
    }
    let mut invalid = full.clone();
    let pos = invalid.windows(2).position(|s| s == [0x20, 0]).unwrap();
    invalid[pos] = 0x42;
    assert!(analyze(&invalid).is_err());
    assert!(analyze(&full[..full.len() - 1]).is_err());
    let mut corrupt = full.clone();
    let mem = corrupt.iter().rposition(|&b| b == 0x28).unwrap();
    corrupt[mem + 1] = 0x7f;
    assert!(analyze(&corrupt).is_err());
    let empty = wasm("(module)");
    assert!(analyze(&empty).unwrap().is_empty());
}

#[test]
fn lane_store_and_wide_memarg_preserve_real_bounds_traps() {
    for (offset, expected) in [(3, 0), (4, 1)] {
        let b = wasm(&format!(
            "(module (memory 1) (func (param i32) (result i32)
            local.get 0 i32.load drop
            local.get 0 v128.const i32x4 -1 0 0 0 v128.store8_lane offset={offset} 0
            local.get 0 i32.load))"
        ));
        let original = Program::compile(&b).unwrap();
        let (opt, n) = optimized(&b);
        assert_eq!(n, expected);
        for x in [0, 65532, u32::MAX] {
            let args = [WasmVal::I32(x)];
            for fuel in 0..12 {
                assert_eq!(run(&original, &args, fuel), run(&opt, &args, fuel));
            }
        }
    }
    let b = wasm(
        "(module (memory 1) (func (param i32) (result i32)
        local.get 0 i32.load8_u offset=4294967295 drop
        local.get 0 i32.load8_u offset=4294967295))",
    );
    let p = Program::compile(&b).unwrap();
    let (opt, n) = optimized(&b);
    assert_eq!(n, 1);
    let args = [WasmVal::I32(1)];
    let expected = run(&p, &args, 100);
    assert!(matches!(expected.0, ExecutionOutcome::Trapped { .. }));
    assert_eq!(expected, run(&opt, &args, 100));
}
