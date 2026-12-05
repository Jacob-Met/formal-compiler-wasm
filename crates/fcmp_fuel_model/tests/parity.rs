use fcmp_abi::{fnv1a64, ExecutionOutcome, SplitMix64, WasmVal};
use fcmp_fuel_model::{Charge, Context, FuelPlan, FuncSig, NativeBody, TrapReason, ValType};
use fcmp_instr_scalar::{decode_one, Immediate};
use std::io::Write;
use std::process::{Command, Stdio};
use ValType::I32;
fn leb(mut n: u32) -> Vec<u8> {
    let mut b = Vec::new();
    loop {
        let x = (n & 127) as u8;
        n >>= 7;
        b.push(if n == 0 { x } else { x | 128 });
        if n == 0 {
            return b;
        }
    }
}
fn section(id: u8, bytes: Vec<u8>, out: &mut Vec<u8>) {
    out.push(id);
    out.extend(leb(bytes.len() as u32));
    out.extend(bytes);
}
fn module(functions: &[NativeBody], types: &[Vec<u8>], passive: &[u8]) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    let mut t = leb(types.len() as u32);
    for p in types {
        t.push(0x60);
        t.extend(leb(p.len() as u32));
        t.extend(p);
        t.extend([1, 0x7f]);
    }
    section(1, t, &mut m);
    let mut f = leb(functions.len() as u32);
    for i in 0..functions.len() {
        f.extend(leb(i as u32));
    }
    section(3, f, &mut m);
    if functions.len() > 1 {
        section(4, vec![1, 0x70, 0, 2], &mut m);
    }
    section(5, vec![1, 0, 1], &mut m);
    section(
        6,
        vec![2, 0x7e, 1, 0x42, 0, 0x0b, 0x7f, 1, 0x41, 0, 0x0b],
        &mut m,
    );
    let mut e = vec![4];
    for (name, kind, idx) in [("run", 0, 0), ("mem", 2, 0), ("fuel", 3, 0), ("flag", 3, 1)] {
        e.push(name.len() as u8);
        e.extend(name.as_bytes());
        e.extend([kind, idx]);
    }
    section(7, e, &mut m);
    if functions.len() > 1 {
        section(9, vec![1, 0, 0x41, 0, 0x0b, 1, 1], &mut m);
    }
    if !passive.is_empty() {
        section(12, vec![1], &mut m);
    }
    let mut code = leb(functions.len() as u32);
    for f in functions {
        let mut b = leb(f.extra_locals.len() as u32);
        for l in &f.extra_locals {
            b.extend([
                1,
                match l {
                    I32 => 0x7f,
                    ValType::I64 => 0x7e,
                    _ => panic!(),
                },
            ]);
        }
        b.extend(&f.expression);
        code.extend(leb(b.len() as u32));
        code.extend(b);
    }
    section(10, code, &mut m);
    if !passive.is_empty() {
        let mut d = vec![1, 1];
        d.extend(leb(passive.len() as u32));
        d.extend(passive);
        section(11, d, &mut m);
    }
    m
}
fn run_native(wasm: &[u8], cases: &[(u64, Vec<u32>)]) -> Vec<String> {
    let mut input = wasm.iter().map(|x| format!("{x:02x}")).collect::<String>();
    for (b, args) in cases {
        input.push_str(&format!("\n{b}"));
        for x in args {
            input.push_str(&format!(" {x}"));
        }
    }
    input.push('\n');
    let mut c = Command::new("node")
        .arg(format!("{}/tests/native.mjs", env!("CARGO_MANIFEST_DIR")))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut pipe = c.stdin.take().unwrap();
    let writer = std::thread::spawn(move || pipe.write_all(input.as_bytes()));
    let out = c.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    writer.join().unwrap().unwrap();
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect()
}
fn fixture(op: u8) -> (Vec<Vec<u8>>, Vec<FuelPlan>, Vec<u8>) {
    let sigs = vec![
        FuncSig::new(vec![I32; 3], vec![I32]),
        FuncSig::new(vec![I32], vec![I32]),
    ];
    let ctx = Context {
        types: sigs.clone(),
        functions: vec![0, 1],
        memory_count: 1,
        data_count: Some(1),
        ..Default::default()
    };
    let mut a = vec![
        0x20, 0, 0x41, 17, 0x3a, 0, 0, 0x20, 0, 0x20, 1, 0x20, 2, 0xfc, op, 0,
    ];
    if op != 11 {
        a.push(0);
    }
    a.extend([0x20, 1, 0x10, 1, 0x0b]);
    let b = vec![
        0x41, 8, 0x41, 23, 0x3a, 0, 0, 0x41, 0xb0, 0, 0x20, 0, 0x6e, 0x0b,
    ];
    let bodies = vec![a, b];
    let plans = bodies
        .iter()
        .zip(&sigs)
        .map(|(b, sig)| FuelPlan::compile(b, &ctx, sig, &[]).unwrap())
        .collect();
    (
        bodies,
        plans,
        (0..192).map(|x| (x * 17 + 2) as u8).collect(),
    )
}
struct Shadow<'a> {
    bodies: &'a [Vec<u8>],
    plans: &'a [FuelPlan],
    data: &'a [u8],
    mem: Vec<u8>,
    fuel: u64,
}
fn range(start: u32, n: u32, len: usize) -> Result<std::ops::Range<usize>, TrapReason> {
    let end = u64::from(start) + u64::from(n);
    if end > len as u64 {
        Err(TrapReason::OutOfBoundsMemoryAccess)
    } else {
        Ok(start as usize..end as usize)
    }
}
impl Shadow<'_> {
    fn execute(&mut self, f: usize, args: &[u32]) -> Result<u32, TrapReason> {
        let b = &self.bodies[f];
        let mut pc = 0;
        let mut stack: Vec<u32> = Vec::new();
        while pc < b.len() {
            if let Some(h) = self.plans[f].header(pc) {
                h.enter(&mut self.fuel, || *stack.last().unwrap())?;
            }
            let (i, n) = decode_one(&b[pc..]).unwrap();
            pc += n;
            match (i.opcode, i.immediate) {
                (0x20, Immediate::Index(k)) => stack.push(args[k as usize]),
                (0x41, Immediate::Bits32(x)) => stack.push(x),
                (0x3a, _) => {
                    let x = stack.pop().unwrap();
                    let dst = stack.pop().unwrap();
                    let r = range(dst, 1, self.mem.len())?;
                    self.mem[r.start] = x as u8;
                }
                (0xfc, _) => {
                    let n = stack.pop().unwrap();
                    let src = stack.pop().unwrap();
                    let dst = stack.pop().unwrap();
                    let wr = range(dst, n, self.mem.len())?;
                    match i.subopcode {
                        Some(8) => {
                            let rd = range(src, n, self.data.len())?;
                            self.mem[wr].copy_from_slice(&self.data[rd]);
                        }
                        Some(10) => {
                            let rd = range(src, n, self.mem.len())?;
                            self.mem.copy_within(rd, wr.start);
                        }
                        Some(11) => self.mem[wr].fill(src as u8),
                        _ => panic!(),
                    }
                }
                (0x10, Immediate::Index(k)) => {
                    let a = stack.pop().unwrap();
                    let v = self.execute(k as usize, &[a])?;
                    stack.push(v);
                }
                (0x6e, _) => {
                    let r = stack.pop().unwrap();
                    let l = stack.pop().unwrap();
                    stack.push(l.checked_div(r).ok_or(TrapReason::IntegerDivideByZero)?);
                }
                (0x0b, _) => return Ok(stack.pop().unwrap()),
                _ => panic!(),
            }
        }
        panic!()
    }
}
fn record(out: ExecutionOutcome, mem: &[u8]) -> String {
    let (v, f) = match out {
        ExecutionOutcome::Trapped {
            reason,
            remaining_fuel,
        } => (
            (match reason {
                TrapReason::FuelExhausted => "fuel",
                TrapReason::OutOfBoundsMemoryAccess => "oob",
                TrapReason::IntegerDivideByZero => "div",
                _ => "unreachable",
            })
            .to_owned(),
            remaining_fuel,
        ),
        ExecutionOutcome::Values {
            results,
            remaining_fuel,
        } => {
            let WasmVal::I32(v) = results[0] else {
                panic!()
            };
            (format!("v{v}"), remaining_fuel)
        }
    };
    format!("{v} {f} {:016x}", fnv1a64(mem))
}
#[test]
fn compiled_wasm_and_shadow_agree_at_every_observable_boundary() {
    let mut different = Vec::new();
    for op in [8, 10, 11] {
        let (bodies, plans, data) = fixture(op);
        assert_eq!(
            plans[0]
                .blocks()
                .iter()
                .map(|b| b.charge)
                .collect::<Vec<_>>(),
            vec![
                Charge::Fixed(2),
                Charge::Fixed(1),
                Charge::Fixed(3),
                Charge::BulkBytes,
                Charge::Fixed(1),
                Charge::Fixed(2),
                Charge::Fixed(1)
            ]
        );
        let native = plans
            .iter()
            .map(|p| p.instrument_native().unwrap())
            .collect::<Vec<_>>();
        let wasm = module(&native, &[vec![0x7f; 3], vec![0x7f]], &data);
        let mut cases = Vec::new();
        for args in [
            vec![9, 1, 0],
            vec![9, 1, 63],
            vec![9, 1, 64],
            vec![9, 1, 65],
            vec![1, 9, 127],
            vec![9, 1, 128],
            vec![7, 0, 64],
            vec![65535, 1, 129],
            vec![65536, 1, 0],
            vec![1, 1, u32::MAX],
        ] {
            for budget in (0..=24).chain([u64::MAX]) {
                cases.push((budget, args.clone()));
            }
        }
        let mut rng = SplitMix64::new(0x175ab23);
        for _ in 0..32 {
            cases.push((
                rng.next_u64() % 33,
                vec![
                    (rng.next_u64() % 64) as u32,
                    (rng.next_u64() % 32) as u32,
                    (rng.next_u64() % 200) as u32,
                ],
            ));
        }
        let actual = run_native(&wasm, &cases);
        assert_eq!(actual.len(), cases.len());
        for ((fuel, args), result) in cases.iter().zip(&actual) {
            let mut sh = Shadow {
                bodies: &bodies,
                plans: &plans,
                data: &data,
                mem: (0..65536).map(|i| (i * 13 + 7) as u8).collect(),
                fuel: *fuel,
            };
            let out = match sh.execute(0, args) {
                Ok(v) => ExecutionOutcome::Values {
                    results: vec![WasmVal::I32(v)],
                    remaining_fuel: sh.fuel,
                },
                Err(reason) => ExecutionOutcome::Trapped {
                    reason,
                    remaining_fuel: sh.fuel,
                },
            };
            assert_eq!(
                result,
                &record(out, &sh.mem),
                "op {op}, fuel {fuel}, args {args:?}"
            );
            if args == &[9, 1, 64] && *fuel == u64::MAX {
                assert_eq!(sh.fuel, u64::MAX - 19);
                different.push(fnv1a64(&sh.mem));
            }
        }
    }
    different.sort_unstable();
    different.dedup();
    assert_eq!(different.len(), 3);
}

#[test]
fn loop_backedges_skipped_arms_and_explicit_traps() {
    // (n) -> i32: count down in a loop. Each arm has a distinct result.
    let raw = [
        0x02, 0x40, 0x03, 0x40, 0x20, 0, 0x45, 0x0d, 1, 0x20, 0, 0x41, 1, 0x6b, 0x21, 0, 0x0c, 0,
        0x0b, 0x0b, 0x41, 42, 0x0b,
    ];
    let sig = FuncSig::new(vec![I32], vec![I32]);
    let p = FuelPlan::compile(&raw, &Context::default(), &sig, &[]).unwrap();
    let wasm = module(&[p.instrument_native().unwrap()], &[vec![0x7f]], &[]);
    let mut cases = Vec::new();
    for n in [0, 1, 2, 5] {
        for b in 0..=53 {
            cases.push((b, vec![n]));
        }
    }
    let r = run_native(&wasm, &cases);
    assert_eq!(r.len(), cases.len());
    for ((budget, args), line) in cases.iter().zip(r) {
        let wanted = 7 + 8 * u64::from(args[0]);
        let expected = if *budget < wanted {
            "fuel 0 ".to_string()
        } else {
            format!("v42 {} ", budget - wanted)
        };
        assert!(
            line.starts_with(&expected),
            "budget {budget} args {args:?}, {line}, expected {expected}"
        );
    }
    let conditional = [0x20, 0, 0x04, 0x7f, 0x41, 17, 0x05, 0x00, 0x0b, 0x0b];
    let p = FuelPlan::compile(&conditional, &Context::default(), &sig, &[]).unwrap();
    let wasm = module(&[p.instrument_native().unwrap()], &[vec![0x7f]], &[]);
    let actual = run_native(
        &wasm,
        &[
            (5, vec![1]),
            (4, vec![1]),
            (2, vec![0]),
            (3, vec![0]),
            (5, vec![0]),
        ],
    );
    for (a, prefix) in actual.iter().zip([
        "v17 0 ",
        "fuel 0 ",
        "fuel 0 ",
        "unreachable 0 ",
        "unreachable 2 ",
    ]) {
        assert!(a.starts_with(prefix), "{a} {prefix}");
    }
}

#[test]
fn mixed_simd_validation_and_native_execution() {
    let sig = FuncSig::new(vec![I32], vec![I32]);
    let ctx = Context::default();
    let vector = [0x20, 0, 0xfd, 0x11, 0xfd, 0x1b, 2, 0x0b]; // i32x4.splat; extract_lane
    let plan = FuelPlan::compile(&vector, &ctx, &sig, &[]).unwrap();
    assert_eq!(plan.blocks()[0].charge, Charge::Fixed(3));
    let module = module(&[plan.instrument_native().unwrap()], &[vec![0x7f]], &[]);
    let samples = run_native(
        &module,
        &[(3, vec![7]), (4, vec![7]), (u64::MAX, vec![0x80000000])],
    );
    assert!(samples[0].starts_with("fuel 0 "));
    assert!(samples[1].starts_with("v7 0 "));
    assert!(samples[2].starts_with("v2147483648 18446744073709551611 "));
    for bad in [
        &[0xfd, 0x1b, 4, 0x0b][..],
        &[0x20, 1, 0xfd, 0x11, 0xfd, 0x1b, 0, 0x0b],
        &[0x20, 0, 0xfd, 0, 0, 0, 0, 0x0b],
        &[0x20, 0, 0xfd, 0x1b, 0, 0x0b],
        &[0x41, 0x80],
        &[0xfc, 12, 0, 0, 0x0b],
    ] {
        assert!(FuelPlan::compile(bad, &ctx, &sig, &[]).is_err(), "{bad:?}");
    }
    let mut rng = SplitMix64::new(781);
    for _ in 0..2048 {
        let b = (0..rng.next_u64() % 28)
            .map(|_| rng.next_u64() as u8)
            .collect::<Vec<_>>();
        let _ = FuelPlan::compile(&b, &ctx, &sig, &[]);
    }
}

#[test]
fn indirect_call_price_and_unsigned_bulk_thresholds() {
    let sig = FuncSig::new(vec![I32], vec![I32]);
    let ctx = Context {
        types: vec![sig.clone(), sig.clone()],
        functions: vec![0, 1],
        tables: vec![ValType::FuncRef],
        ..Default::default()
    };
    let raw = [0x41, 0x2a, 0x20, 0, 0x11, 1, 0, 0x0b];
    let p = FuelPlan::compile(&raw, &ctx, &sig, &[]).unwrap();
    assert_eq!(p.blocks()[1].charge, Charge::Fixed(2));
    let f = FuelPlan::compile(&[0x20, 0, 0x0b], &ctx, &sig, &[]).unwrap();
    let w = module(
        &[
            p.instrument_native().unwrap(),
            f.instrument_native().unwrap(),
        ],
        &[vec![0x7f], vec![0x7f]],
        &[],
    );
    let results = run_native(
        &w,
        &[
            (0, vec![0]),
            (2, vec![0]),
            (3, vec![1]),
            (4, vec![1]),
            (6, vec![0]),
            (7, vec![0]),
            (8, vec![0]),
        ],
    );
    for (a, b) in results.iter().zip([
        "fuel 0 ",
        "fuel 0 ",
        "fuel 0 ",
        "indirect 0 ",
        "fuel 0 ",
        "v42 0 ",
        "v42 1 ",
    ]) {
        assert!(a.starts_with(b), "{a}, wanted {b}");
    }
    let (_, plans, _) = fixture(10);
    let bulk = plans[0]
        .blocks()
        .iter()
        .find(|b| b.charge == Charge::BulkBytes)
        .unwrap();
    for n in [
        0u32,
        1,
        63,
        64,
        65,
        127,
        128,
        129,
        0x7fffffff,
        0x80000000,
        u32::MAX,
    ] {
        let cost = 1 + u64::from(n) / 64;
        assert_eq!(Charge::BulkBytes.cost(|| n), cost);
        for start in [0, cost - 1, cost, cost + 1, u64::MAX] {
            let mut fuel = start;
            assert_eq!(bulk.enter(&mut fuel, || n).is_ok(), start >= cost);
            assert_eq!(fuel, start.saturating_sub(cost));
        }
    }
}
