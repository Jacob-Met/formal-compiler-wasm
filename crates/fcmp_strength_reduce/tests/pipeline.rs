use fcmp_cfg_lifter::Opcode;
use fcmp_ir_interp::Program;
use fcmp_strength_reduce::*;
use std::process::Command;
fn leb(mut n: usize) -> Vec<u8> {
    let mut v = vec![];
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        v.push(if n == 0 { b } else { b | 128 });
        if n == 0 {
            return v;
        }
    }
}
fn signed_leb(mut n: i64) -> Vec<u8> {
    let mut v = vec![];
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        let done = (n == 0 && b & 64 == 0) || (n == -1 && b & 64 != 0);
        v.push(if done { b } else { b | 128 });
        if done {
            return v;
        }
    }
}
fn constant(width: Width, bits: u64) -> Vec<u8> {
    let mut b = vec![if width == Width::I32 { 0x41 } else { 0x42 }];
    b.extend(signed_leb(if width == Width::I32 {
        (bits as u32 as i32) as i64
    } else {
        bits as i64
    }));
    b
}
fn section(module: &mut Vec<u8>, id: u8, contents: Vec<u8>) {
    module.push(id);
    module.extend(leb(contents.len()));
    module.extend(contents);
}
fn module(width: Width, expression: &[u8], locals: usize) -> Vec<u8> {
    let t = if width == Width::I32 { 0x7f } else { 0x7e };
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    section(&mut m, 1, vec![1, 0x60, 1, t, 1, t]);
    section(&mut m, 3, vec![1, 0]);
    section(&mut m, 5, vec![1, 0, 1]);
    section(
        &mut m,
        7,
        vec![2, 3, b'r', b'u', b'n', 0, 0, 3, b'm', b'e', b'm', 2, 0],
    );
    let mut body = if locals == 0 {
        vec![0]
    } else {
        vec![1, locals as u8, t]
    };
    body.extend(expression);
    let mut code = vec![1];
    code.extend(leb(body.len()));
    code.extend(body);
    section(&mut m, 10, code);
    m
}
fn context(width: Width) -> Context {
    let t = if width == Width::I32 {
        ValType::I32
    } else {
        ValType::I64
    };
    Context {
        types: vec![FuncSig::new(vec![t], vec![t])],
        functions: vec![0],
        memory_count: 1,
        ..Context::default()
    }
}
fn opcode(width: Width, kind: Kind) -> u8 {
    let base = match kind {
        Kind::SignedDiv => 0x6d,
        Kind::UnsignedDiv => 0x6e,
        Kind::SignedRem => 0x6f,
        Kind::UnsignedRem => 0x70,
    };
    base + if width == Width::I32 { 0 } else { 0x12 }
}
fn expression(width: Width, kind: Kind, d: u64) -> Vec<u8> {
    // Persistent counter before the possibly trapping divide. Its update and the
    // later quotient store must each occur at exactly the original fuel boundary.
    let mut e = vec![
        0x41, 8, 0x41, 8, 0x28, 2, 0, 0x41, 1, 0x6a, 0x36, 2, 0, 0x41, 0, 0x20, 0,
    ];
    e.extend(constant(width, d));
    e.push(opcode(width, kind));
    e.extend([0x22, 1]);
    e.extend(if width == Width::I32 {
        [0x36, 2, 0]
    } else {
        [0x37, 3, 0]
    });
    e.extend([0x20, 1, 0x0b]);
    e
}
fn value(w: Width, x: u64) -> WasmVal {
    if w == Width::I32 {
        WasmVal::I32(x as u32)
    } else {
        WasmVal::I64(x)
    }
}
fn run_cases(bytes: &[u8], w: Width, inputs: &[u64], fuels: &[u64]) -> (Stats, usize) {
    let compiler = Compiler::compile(bytes, &[context(w)]).unwrap();
    let (mut optimized, stats) = compiler.executable().unwrap();
    let repeated = reduce_executable(&mut optimized).unwrap();
    assert_eq!(
        repeated.divisions
            + repeated.remainders
            + repeated.overflow_guards
            + repeated.shifts_reduced
            + repeated.added_steps,
        0,
        "repeated pass must not expand its exception guard"
    );
    let original = Program::compile(bytes).unwrap();
    let (a, ai) = optimized.instantiate(Linker::default(), 1000).unwrap();
    let (b, bi) = original.instantiate(1000).unwrap();
    assert_eq!(ai, bi);
    let mut a = a.unwrap();
    let mut b = b.unwrap();
    let mut comparisons = 0;
    for &fuel in fuels {
        for &n in inputs {
            let args = [value(w, n)];
            let actual = optimized.invoke(&mut a, 0, &args, fuel).unwrap();
            let expected = original.invoke(&mut b, 0, &args, fuel).unwrap();
            assert_eq!(
                actual, expected,
                "width={w:?} input={n:x} fuel={fuel} stats={stats:?}"
            );
            assert_eq!(
                a.memory.as_ref().unwrap().fnv1a64(),
                b.memory.as_ref().unwrap().fnv1a64(),
                "memory differs at fuel={fuel}"
            );
            comparisons += 1;
        }
    }
    let count = |functions: &[fcmp_cfg_lifter::FuncIr]| {
        functions.iter().flat_map(|f|&f.blocks).flat_map(|b|&b.steps).filter(|s|matches!(s.op.as_ref().map(|o|&o.opcode),Some(Opcode::Scalar(i)) if matches!(i.opcode,0x6d..=0x70|0x7f..=0x82))).count()
    };
    let before = count(&original.functions);
    let after = count(optimized.functions_mut());
    assert_eq!(
        after,
        before - stats.divisions - stats.remainders + stats.overflow_guards,
        "replacement must reach the executed graph"
    );
    (stats, comparisons)
}

#[test]
fn actual_compiler_ssa_preserves_values_fuel_traps_and_stateful_memory() {
    let mut comparisons = 0;
    let mut compiled = 0;
    for w in [Width::I32, Width::I64] {
        let sign = 1u64 << (w.bits() - 1);
        let mask = w.mask();
        let divisors = [
            0,
            1,
            2,
            3,
            5,
            7,
            8,
            9,
            31,
            32,
            37,
            sign - 1,
            sign,
            sign + 1,
            mask - 10,
            mask - 6,
            mask - 2,
            mask - 1,
            mask,
        ];
        let mut inputs = vec![0, 1, 7, mask, mask - 1, sign - 1, sign, sign + 1];
        let mut rng = fcmp_abi::SplitMix64::new(0xdead_beef_5178_901d);
        inputs.extend((0..4).map(|_| rng.next_u64() & mask));
        for d in divisors {
            for k in [
                Kind::UnsignedDiv,
                Kind::UnsignedRem,
                Kind::SignedDiv,
                Kind::SignedRem,
            ] {
                let bytes = module(w, &expression(w, k, d), 1);
                let (stats, n) = run_cases(&bytes, w, &inputs, &(0..=18).collect::<Vec<_>>());
                if d == 0 {
                    assert_eq!(stats.zero_divisors_retained, 1);
                } else {
                    assert_eq!(stats.divisions + stats.remainders, 1);
                }
                assert_eq!(
                    stats.overflow_guards,
                    usize::from(k == Kind::SignedDiv && d == mask)
                );
                comparisons += n;
                compiled += 1;
            }
        }
    }
    println!("executed lowered modules={compiled}; exact outcome/fuel/full-memory comparisons={comparisons}");
}
#[test]
fn masked_shift_counts_are_reduced_without_changing_source_charges() {
    for w in [Width::I32, Width::I64] {
        for op32 in [0x74, 0x75, 0x76] {
            for count in [0, u64::from(w.bits()), u64::from(w.bits()) + 1, w.mask()] {
                let mut e = vec![0x20, 0];
                e.extend(constant(w, count));
                e.extend([op32 + if w == Width::I32 { 0 } else { 0x12 }, 0x0b]);
                let (stats, _) = run_cases(
                    &module(w, &e, 0),
                    w,
                    &[0, 1, w.mask(), 1u64 << (w.bits() - 1)],
                    &[0, 1, 2, 3, 4, 5, 10],
                );
                assert_eq!(
                    stats.shifts_reduced,
                    usize::from(count == 0 || count >= u64::from(w.bits()))
                );
            }
        }
    }
}
#[test]
fn ordinary_validation_errors_return_errors_without_panicking() {
    let good = module(Width::I32, &expression(Width::I32, Kind::UnsignedDiv, 7), 1);
    for cut in [0, 1, 4, 7, good.len() - 1] {
        assert!(Compiler::compile(&good[..cut], &[context(Width::I32)]).is_err());
    }
    let mut wrong = vec![0x20, 0];
    wrong.extend(constant(Width::I64, 7));
    wrong.extend([0x6e, 0x0b]);
    assert!(Compiler::compile(&module(Width::I32, &wrong, 0), &[context(Width::I32)]).is_err());
    assert!(Compiler::compile(&good, &[]).is_err());
}

#[test]
fn loop_phis_and_branch_constants_preserve_partial_effects() {
    let mut loop_body = vec![
        0x41, 0, 0x21, 1, 0x41, 0, 0x21, 2, 0x02, 0x40, 0x03, 0x40, 0x20, 2, 0x20, 0, 0x4f, 0x0d,
        1, 0x20, 1, 0x20, 2, 0x41, 10, 0x6b,
    ];
    loop_body.extend(constant(Width::I32, (-7i32) as u32 as u64));
    loop_body.extend([
        0x6d, 0x6a, 0x21, 1, 0x41, 0, 0x20, 1, 0x36, 2, 0, 0x20, 2, 0x41, 1, 0x6a, 0x21, 2, 0x0c,
        0, 0x0b, 0x0b, 0x20, 1, 0x0b,
    ]);
    let mut fuels: Vec<_> = (0..=160).collect();
    fuels.push(1000);
    let (stats, n) = run_cases(
        &module(Width::I32, &loop_body, 2),
        Width::I32,
        &[0, 1, 2, 7, 19],
        &fuels,
    );
    assert_eq!(stats.divisions, 1);
    assert_eq!(n, 810);
    for equal in [true, false] {
        let expr = [
            0x20,
            0,
            0x20,
            0,
            0x45,
            0x04,
            0x7f,
            0x41,
            7,
            0x05,
            0x41,
            if equal { 7 } else { 9 },
            0x0b,
            0x6e,
            0x0b,
        ];
        let (stats, _) = run_cases(
            &module(Width::I32, &expr, 0),
            Width::I32,
            &[0, 1, 10, 19, 45, u32::MAX as u64],
            &(0..=20).collect::<Vec<_>>(),
        );
        assert_eq!(
            stats.divisions,
            usize::from(equal),
            "phi requires agreement from every predecessor"
        );
    }
}
#[test]
fn a_failed_pass_does_not_publish_partial_rewrites() {
    let e = [0x20, 0, 0x41, 7, 0x6e, 0x41, 3, 0x6e, 0x0b];
    let bytes = module(Width::I32, &e, 0);
    let owner = fcmp_fuel_insert::CompilerModule::compile(&bytes, &[context(Width::I32)]).unwrap();
    let mut exe = owner.executable().unwrap();
    let mut seen = 0;
    for f in exe.functions_mut() {
        for b in &mut f.blocks {
            for step in &mut b.steps {
                if let Some(op) = &mut step.op {
                    if matches!(&op.opcode,Opcode::Scalar(i) if i.opcode==0x6e) {
                        seen += 1;
                        if seen == 2 {
                            op.inputs.pop();
                        }
                    }
                }
            }
        }
    }
    assert_eq!(seen, 2);
    let before = format!("{:?}", exe.functions_mut());
    assert!(reduce_executable(&mut exe).is_err());
    assert_eq!(before, format!("{:?}", exe.functions_mut()));
}

#[test]
fn native_v8_is_an_independent_arithmetic_and_memory_oracle() {
    use std::io::Write;
    use std::process::Stdio;
    let mut payload = String::new();
    let mut expected = vec![];
    for w in [Width::I32, Width::I64] {
        let sign = 1u64 << (w.bits() - 1);
        let mask = w.mask();
        for d in [0, 1, 3, 7, sign, mask - 2, mask] {
            for kind in [
                Kind::UnsignedDiv,
                Kind::UnsignedRem,
                Kind::SignedDiv,
                Kind::SignedRem,
            ] {
                let bytes = module(w, &expression(w, kind, d), 1);
                let inputs = [0, 1, 7, mask, mask - 1, sign - 1, sign, sign + 1];
                payload.push_str(&format!(
                    "{}\t{}\t{}\n",
                    w.bits(),
                    bytes.iter().map(|x| format!("{x:02x}")).collect::<String>(),
                    inputs
                        .iter()
                        .map(|n| format!("{n:x}"))
                        .collect::<Vec<_>>()
                        .join(",")
                ));
                let owner = Compiler::compile(&bytes, &[context(w)]).unwrap();
                let (exe, _) = owner.executable().unwrap();
                let (state, _) = exe.instantiate(Linker::default(), 1000).unwrap();
                let mut state = state.unwrap();
                for input in inputs {
                    let out = exe.invoke(&mut state, 0, &[value(w, input)], 1000).unwrap();
                    let hash = state.memory.as_ref().unwrap().fnv1a64();
                    expected.push(match out {
                        ExecutionOutcome::Values { results, .. } => {
                            let bits = match results.as_slice() {
                                [WasmVal::I32(n)] => u64::from(*n),
                                [WasmVal::I64(n)] => *n,
                                _ => panic!("numeric oracle return"),
                            };
                            format!("V:{bits:x}:{hash:016x}")
                        }
                        ExecutionOutcome::Trapped { .. } => format!("T:{hash:016x}"),
                    });
                }
            }
        }
    }
    let script = r###"
const fs=require('fs');
function digest(bytes){
 let hi=0xcbf29ce4,lo=0x84222325;
 for(const b of bytes){lo=(lo^b)>>>0;const p=lo*435;hi=(hi*435+Math.floor(p/4294967296)+lo*256)>>>0;lo=p>>>0;}
 return hi.toString(16).padStart(8,'0')+lo.toString(16).padStart(8,'0');
}
for(const line of fs.readFileSync(0,'utf8').trim().split('\n')){
 const [bits,hex,nums]=line.split('\t'),width=Number(bits);
 const e=new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(hex,'hex'))).exports;
 for(const text of nums.split(',')){
  let result;try{
   const n=BigInt('0x'+text),x=width===32?Number(BigInt.asIntN(32,n)):BigInt.asIntN(64,n);
   const answer=e.run(x);const v=width===32?BigInt(answer>>>0):BigInt.asUintN(64,answer);
   result='V:'+v.toString(16);
  }catch(error){if(!(error instanceof WebAssembly.RuntimeError))throw error;result='T';}
  console.log(result+':'+digest(new Uint8Array(e.mem.buffer)));
 }
}
"###;
    let mut child = Command::new("node")
        .args(["-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("normal compiler gate requires Node/V8");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(payload.as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let actual = String::from_utf8(result.stdout).unwrap();
    assert_eq!(
        actual.lines().collect::<Vec<_>>(),
        expected.iter().map(String::as_str).collect::<Vec<_>>()
    );
    println!(
        "independent V8 value/trap and full-memory comparisons={}",
        expected.len()
    );
}

#[test]
fn fused_scalar_division_and_current_ssa_passes_agree_after_wrapping_add() {
    let mut checks = 0;
    for width in [Width::I32, Width::I64] {
        let bit = 1_u64 << (width.bits() - 1);
        let mask = width.mask();
        let ty = if width == Width::I32 {
            ValType::I32
        } else {
            ValType::I64
        };
        // Local + 1 wraps MAX to MIN. Signed division by -1 must still trap
        // after consuming the division charge. Later multiply and add wrap too.
        for divisor in [0, 1, 2, 8, bit, mask - 7, mask - 2, mask, 7] {
            let mut body = vec![0x20, 0];
            body.extend(constant(width, 1));
            let (add, mul) = if width == Width::I32 {
                (0x6a, 0x6c)
            } else {
                (0x7c, 0x7e)
            };
            body.push(add);
            body.extend(constant(width, divisor));
            body.push(opcode(width, Kind::SignedDiv));
            body.extend(constant(width, bit + 1));
            body.push(mul);
            body.extend(constant(width, 3));
            body.extend([add, 0x0b]);
            let bytes = module(width, &body, 0);
            let scalar =
                fcmp_interp_alu::ScalarFunction::compile(&body, FuncSig::new(vec![ty], vec![ty]))
                    .unwrap();
            let (combined, _) = fcmp_instcombine::compile(&bytes).unwrap();
            let compiler = Compiler::compile(&bytes, &[context(width)]).unwrap();
            let (lowered, stats) = compiler.executable().unwrap();
            assert_eq!(stats.divisions, usize::from(divisor != 0));
            let mut a = combined.instantiate(100).unwrap().0.unwrap();
            let mut b = lowered
                .instantiate(Linker::default(), 100)
                .unwrap()
                .0
                .unwrap();
            for x in [0, 1, bit - 2, bit - 1, bit, bit + 1, mask - 1, mask] {
                let args = [value(width, x)];
                for fuel in 0..=12 {
                    let expected = scalar.execute(&args, fuel).unwrap();
                    let ssa = lowered.invoke(&mut b, 0, &args, fuel).unwrap();
                    assert_eq!(
                        ssa, expected,
                        "lowered {width:?} divisor={divisor:x} x={x:x} fuel={fuel}"
                    );
                    assert_eq!(
                        combined.invoke(&mut a, 0, &args, fuel).unwrap(),
                        expected,
                        "instcombine {width:?} divisor={divisor:x} x={x:x} fuel={fuel}"
                    );
                    checks += 1;
                }
            }
        }
    }
    println!("current fused scalar/instcombine/lowered wrapping and fuel checks={checks}");
}
