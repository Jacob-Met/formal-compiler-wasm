use fcmp_abi::{ExecutionOutcome as Out, SplitMix64, TrapReason, WasmVal as V};
use fcmp_if_conversion::{compile, compile_with_limits};
use fcmp_ir_interp::{Opcode, Program, Terminator};
use fcmp_tv_smt_checker::Limits;

fn wrapped(ty: u8, code: &[u8]) -> Vec<u8> {
    with_locals(ty, code, 0)
}
fn with_locals(ty: u8, code: &[u8], locals: u8) -> Vec<u8> {
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    bytes.extend([
        1, 8, 1, 0x60, 3, 0x7f, ty, ty, 1, ty, 3, 2, 1, 0, 5, 3, 1, 0, 1,
    ]);
    // Export function and memory to the independent Wasm engine.
    bytes.extend([7, 9, 2, 1, b'f', 0, 0, 1, b'm', 2, 0]);
    let mut body = if locals == 0 {
        vec![0]
    } else {
        vec![1, locals, ty]
    };
    body.extend(code);
    body.push(0x0b);
    assert!(body.len() < 125);
    bytes.extend([10, (body.len() + 2) as u8, 1, body.len() as u8]);
    bytes.extend(body);
    bytes
}
fn diamond(ty: u8, yes: &[u8], no: &[u8]) -> Vec<u8> {
    let mut code = vec![0x20, 0, 0x04, ty];
    code.extend(yes);
    code.push(5);
    code.extend(no);
    code.push(0x0b);
    wrapped(ty, &code)
}
fn binary(op: u8) -> Vec<u8> {
    vec![0x20, 1, 0x20, 2, op]
}
fn counts(p: &Program<'_>) -> (usize, usize) {
    let blocks = &p.functions[0].blocks;
    let branches = blocks
        .iter()
        .filter(|b| matches!(b.terminator, Terminator::If { .. }))
        .count();
    let selects = blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter_map(|s| s.op.as_ref())
        .filter(|op| matches!(&op.opcode,Opcode::Scalar(s) if s.opcode==0x1b))
        .count();
    (branches, selects)
}
fn sample(p: &Program<'_>, args: &[V], fuel: u64) -> (Out, u64) {
    let mut state = p.instantiate(1000).unwrap().0.unwrap();
    let memory = state.memory.as_mut().unwrap();
    memory.write(8, 0, &[11, 22, 33, 44]).unwrap();
    let outcome = p.invoke(&mut state, 0, args, fuel).unwrap();
    (outcome, state.memory.as_ref().unwrap().fnv1a64())
}
fn full_fuel(p: &Program<'_>, args: &[V]) -> (Out, u64) {
    sample(p, args, 1000)
}
fn i32args(c: u32, a: u32, b: u32) -> [V; 3] {
    [V::I32(c), V::I32(a), V::I32(b)]
}
fn check_fuel(bytes: &[u8], inputs: &[[V; 3]], converted: usize) {
    let source = Program::compile(bytes).unwrap();
    let (opt, stats) = compile(bytes).unwrap();
    assert_eq!(stats.converted, converted);
    for args in inputs {
        for fuel in 0..18 {
            assert_eq!(
                sample(&opt, args, fuel),
                sample(&source, args, fuel),
                "args={args:?} fuel={fuel}"
            );
        }
    }
}

#[test]
fn real_branchless_arithmetic_with_wrapping_and_masked_shift() {
    for &(yes, no) in &[(0x6a, 0x6b), (0x74, 0x77), (0x6c, 0x73)] {
        let bytes = diamond(0x7f, &binary(yes), &binary(no));
        let raw = Program::compile(&bytes).unwrap();
        let (opt, stats) = compile(&bytes).unwrap();
        assert_eq!(
            (stats.converted, counts(&raw), counts(&opt)),
            (1, (1, 0), (0, 1))
        );
        assert_eq!(
            raw.functions[0].blocks.len() - opt.functions[0].blocks.len(),
            2
        );
        let mut r = SplitMix64::new(0x51cf0202);
        for i in 0..64 {
            let (a, b) = (r.next_u64() as u32, r.next_u64() as u32);
            let c = if i % 2 == 0 {
                0
            } else {
                r.next_u64() as u32 | 1
            };
            let expected = match if c != 0 { yes } else { no } {
                0x6a => a.wrapping_add(b),
                0x6b => a.wrapping_sub(b),
                0x74 => a.wrapping_shl(b),
                0x77 => a.rotate_left(b),
                0x6c => a.wrapping_mul(b),
                _ => a ^ b,
            };
            let args = i32args(c, a, b);
            let orig = full_fuel(&raw, &args);
            assert_eq!(full_fuel(&opt, &args), orig);
            assert!(matches!(orig.0,Out::Values{results,..} if results==[V::I32(expected)]));
        }
        check_fuel(
            &bytes,
            &[
                i32args(0, 0x8000_0000, 0xffff_ffff),
                i32args(0x8000_0000, 0xffff_ffff, 32),
            ],
            1,
        );
    }
}

#[test]
fn copy_select_preserves_float_bits_and_integer_widths() {
    for (ty, a, b) in [
        (0x7e, V::I64(u64::MAX), V::I64(1 << 63)),
        (0x7d, V::F32Bits(0x7fc54321), V::F32Bits(0x80000000)),
        (
            0x7c,
            V::F64Bits(0x7ff8123456789abc),
            V::F64Bits(0x8000000000000000),
        ),
    ] {
        let bytes = diamond(ty, &[0x20, 1], &[0x20, 2]);
        check_fuel(&bytes, &[[V::I32(2), a, b], [V::I32(0), a, b]], 1);
        let (opt, _) = compile(&bytes).unwrap();
        for (cond, expected) in [(2, a), (0, b)] {
            assert!(
                matches!(full_fuel(&opt,&[V::I32(cond),a,b]).0,Out::Values{results,..} if results==[expected])
            );
        }
    }
}

#[test]
fn refuse_traps_reads_and_writes_even_when_untaken() {
    let div = diamond(0x7f, &binary(0x6d), &binary(0x6a));
    let (opt, stats) = compile(&div).unwrap();
    assert_eq!(stats.converted, 0);
    let cases = [
        i32args(0, 18, 0),
        i32args(1, 18, 0),
        i32args(1, 1 << 31, u32::MAX),
    ];
    assert!(
        matches!(full_fuel(&opt,&cases[0]).0, Out::Values{results,..} if results==[V::I32(18)])
    );
    assert!(matches!(
        full_fuel(&opt, &cases[1]).0,
        Out::Trapped {
            reason: TrapReason::IntegerDivideByZero,
            ..
        }
    ));
    assert!(matches!(
        full_fuel(&opt, &cases[2]).0,
        Out::Trapped {
            reason: TrapReason::IntegerConversionOverflow,
            ..
        }
    ));
    check_fuel(&div, &cases, 0);
    let load = diamond(0x7f, &[0x20, 1, 0x28, 2, 0], &[0x20, 2, 1]);
    check_fuel(
        &load,
        &[i32args(0, 65535, 7), i32args(1, 65535, 7), i32args(1, 8, 0)],
        0,
    );
    let store = diamond(
        0x7f,
        &[0x20, 1, 0x20, 2, 0x36, 2, 0, 0x20, 2],
        &[1, 1, 1, 0x20, 2],
    );
    let (opt, stats) = compile(&store).unwrap();
    assert_eq!(stats.converted, 0);
    assert_ne!(
        full_fuel(&opt, &i32args(0, 8, 7)).1,
        full_fuel(&opt, &i32args(1, 8, 7)).1
    );
    check_fuel(
        &store,
        &[i32args(0, 8, 7), i32args(1, 8, 7), i32args(1, 65534, 7)],
        0,
    );
    // A NaN passed to i32.trunc_f32_s must only trap on the taken branch.
    let poison = diamond(0x7f, &[0x43, 1, 0, 0xc0, 0x7f, 0xa8], &[1, 0x20, 2]);
    check_fuel(&poison, &[i32args(0, 1, 7), i32args(1, 1, 7)], 0);
}

#[test]
fn source_fuel_cost_budget_and_solver_unknown() {
    let a = binary(0x6a);
    let mut b = binary(0x6b);
    b.insert(0, 1);
    let uneven = diamond(0x7f, &a, &b);
    let (p, s) = compile(&uneven).unwrap();
    assert_eq!(s.converted, 0);
    let x = full_fuel(&p, &i32args(0, 9, 4)).0;
    let y = full_fuel(&p, &i32args(1, 9, 4)).0;
    assert!(
        matches!((x,y),(Out::Values{remaining_fuel:a,..},Out::Values{remaining_fuel:b,..}) if b==a+1)
    );
    check_fuel(&uneven, &[i32args(0, 9, 4), i32args(1, 9, 4)], 0);
    let mut four = binary(0x6a);
    four.extend([0x20, 1, 0x73]);
    let mut five = four.clone();
    five.extend([0x20, 2, 0x6a]);
    let mut padded = four.clone();
    padded.extend([1, 1]);
    check_fuel(
        &diamond(0x7f, &four, &four),
        &[i32args(0, 2, 3), i32args(1, 4, 5)],
        1,
    );
    check_fuel(
        &diamond(0x7f, &five, &padded),
        &[i32args(0, 2, 3), i32args(1, 4, 5)],
        0,
    );
    // Two constants plus a select reuse the common control step for the extra slot.
    let tight = diamond(0x7f, &[0x41, 1], &[0x41, 2]);
    check_fuel(&tight, &[i32args(1, 0, 0), i32args(0, 0, 0)], 1);
    let bytes = diamond(0x7f, &a, &binary(0x6b));
    let (unchanged, stats) = compile_with_limits(
        &bytes,
        Limits {
            nodes: 1,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        (stats.converted, stats.unproved, counts(&unchanged)),
        (0, 1, (1, 0))
    );
}

#[test]
fn branch_instruction_graph() {
    let bytes = wrapped(
        0x7f,
        &[
            0x02, 0x7f, 0x02, 0x40, 0x20, 0, 0x0d, 0, 0x20, 1, 0x20, 2, 0x6b, 0x0c, 1, 0x0b, 0x20,
            1, 0x20, 2, 0x6a, 0x0b,
        ],
    );
    let raw = Program::compile(&bytes).unwrap();
    let (p, s) = compile(&bytes).unwrap();
    assert_eq!((s.converted, counts(&raw), counts(&p)), (1, (1, 0), (0, 1)));
    check_fuel(&bytes, &[i32args(0, 11, 7), i32args(1, 11, 7)], 1);
}
// Test adapter for the native engine: serialize the actual optimized,
// single-path i32 CFG, including SSA edge copies, to an executable Wasm body.
fn native_graph(ir: &fcmp_ir_interp::FuncIr) -> Vec<u8> {
    assert!(ir.value_types.iter().all(|&t| t == fcmp_abi::ValType::I32));
    assert_eq!(ir.arguments, [0, 1, 2]);
    let mut seen = std::collections::BTreeSet::new();
    let mut code = vec![];
    let mut b = ir.entry;
    loop {
        assert!(seen.insert(b));
        let block = &ir.blocks[b];
        for op in block.steps.iter().filter_map(|s| s.op.as_ref()) {
            for &v in &op.inputs {
                code.extend([0x20, v.try_into().unwrap()]);
            }
            let Opcode::Scalar(s) = &op.opcode else {
                panic!("integer fixture")
            };
            assert!(matches!(s.immediate, fcmp_instr_scalar::Immediate::None));
            code.push(s.opcode);
            for &v in op.outputs.iter().rev() {
                code.extend([0x21, v.try_into().unwrap()]);
            }
        }
        match &block.terminator {
            Terminator::Jump(e) => {
                for &v in &e.arguments {
                    code.extend([0x20, v.try_into().unwrap()]);
                }
                for &v in ir.blocks[e.target].parameters.iter().rev() {
                    code.extend([0x21, v.try_into().unwrap()]);
                }
                b = e.target;
            }
            Terminator::Return(vs) => {
                for &v in vs {
                    code.extend([0x20, v.try_into().unwrap()]);
                }
                break;
            }
            _ => panic!("optimized fixture contains a branch"),
        }
    }
    with_locals(
        0x7f,
        &code,
        (ir.value_types.len() - ir.arguments.len())
            .try_into()
            .unwrap(),
    )
}

#[test]
fn native_v8_calls_execute_the_emitted_select() {
    let src = diamond(0x7f, &binary(0x6c), &binary(0x74));
    let (opt, stats) = compile(&src).unwrap();
    assert_eq!(stats.selects, 1);
    let machine_input = native_graph(&opt.functions[0]);
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let script = r#"
const modules=process.argv.slice(1).map(x=>new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(x,"hex"))).exports);
let seed=11;
function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed|0;}
for(let i=0;i<512;i++){
  const a=rng(), b=rng(), c=(i&1)?rng()|1:0;
  const want=c?Math.imul(a,b):a<<b;
  for(const mod of modules) if(mod.f(c,a,b)!==want) throw Error("native result "+i);
}
if (!Buffer.from(modules[0].m.buffer).equals(Buffer.from(modules[1].m.buffer))) throw Error("memory differs");
"#;
    let output = std::process::Command::new("node")
        .args(["-e", script, &hex(&src), &hex(&machine_input)])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn malformed_binaries_rejected_without_panics() {
    let good = diamond(0x7f, &binary(0x6a), &binary(0x6b));
    for n in [0, 1, 7, 9, good.len() - 3, good.len() - 1] {
        assert!(compile(&good[..n]).is_err());
    }
    for bad in [
        diamond(0x7f, &[0x42, 1], &[0x20, 1]),
        diamond(0x7f, &[0x20, 111], &[0x20, 1]),
        diamond(0x7f, &[0xff], &[0x20, 1]),
    ] {
        assert!(compile(&bad).is_err());
    }
}

#[test]
fn consecutive_diamonds_preserve_the_prior_store_at_every_fuel_boundary() {
    let mut code = vec![0x41, 8, 0x20, 2, 0x36, 2, 0];
    for pass in 0..2 {
        code.extend([0x20, 0, 0x04, 0x7f]);
        code.extend(binary(if pass == 0 { 0x6a } else { 0x6c }));
        code.push(5);
        code.extend(binary(if pass == 0 { 0x6b } else { 0x73 }));
        code.push(0x0b);
        if pass == 0 {
            code.extend([0x21, 1]);
        }
    }
    let bytes = wrapped(0x7f, &code);
    let src = Program::compile(&bytes).unwrap();
    let (p, s) = compile(&bytes).unwrap();
    assert_eq!((s.converted, s.removed_blocks, counts(&p)), (2, 4, (0, 2)));
    for args in [i32args(0, 7, 18), i32args(3, 21, 19)] {
        for fuel in 0..32 {
            assert_eq!(sample(&p, &args, fuel), sample(&src, &args, fuel));
        }
        assert_ne!(sample(&p, &args, 2).1, sample(&p, &args, 3).1);
    }
}
#[test]
fn nontrapping_float_arithmetic_is_speculatable() {
    let bytes = diamond(0x7d, &binary(0x92), &binary(0x95));
    let cases = [
        [V::I32(0), V::F32Bits(1f32.to_bits()), V::F32Bits(0)],
        [
            V::I32(u32::MAX),
            V::F32Bits(0x7fc0_5678),
            V::F32Bits(0x8000_0000),
        ],
    ];
    check_fuel(&bytes, &cases, 1);
}
