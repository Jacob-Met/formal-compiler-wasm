use fcmp_abi::{ExecutionOutcome, SplitMix64, TrapReason, WasmVal};
use fcmp_ir_interp::Program;
use fcmp_isel_arm64_alu::{compile, select, Op, Width};
use std::{
    fmt::Write as _,
    io::Write,
    process::{Command, Stdio},
};

fn section(w: &mut Vec<u8>, id: u8, data: &[u8]) {
    assert!(data.len() < 128);
    w.extend([id, data.len() as u8]);
    w.extend(data);
}
fn module(params: &[u8], result: u8, body: &[u8]) -> Vec<u8> {
    let mut w = b"\0asm\x01\0\0\0".to_vec();
    let mut ty = vec![1, 0x60, params.len() as u8];
    ty.extend(params);
    ty.extend([1, result]);
    section(&mut w, 1, &ty);
    section(&mut w, 3, &[1, 0]);
    section(&mut w, 5, &[1, 0, 1]);
    let mut code = vec![1, (body.len() + 2) as u8, 0];
    code.extend(body);
    code.push(0x0b);
    section(&mut w, 10, &code);
    section(&mut w, 11, &[1, 0, 0x41, 0, 0x0b, 2, 0xa5, 0x5a]);
    w
}
fn mov(s: &mut String, r: u8, v: u64) {
    writeln!(s, "movz x{r}, #{}", v as u16).unwrap();
    for i in 1..4 {
        let n = (v >> (i * 16)) as u16;
        if n != 0 {
            writeln!(s, "movk x{r}, #{n}, lsl #{}", i * 16).unwrap();
        }
    }
}
fn raw(v: WasmVal) -> u64 {
    match v {
        WasmVal::I32(i) => i.into(),
        WasmVal::I64(i) => i,
        _ => panic!("unexpected result"),
    }
}

#[test]
fn exact_encodings_and_invalid_wasm() {
    assert_eq!(
        select(Op::Madd, Width::I64, 0, 1, 2, 3).unwrap(),
        [0x9b020c20]
    );
    assert_eq!(
        select(Op::Msub, Width::I32, 3, 3, 3, 3).unwrap(),
        [0x1b038c63]
    );
    assert_eq!(
        select(Op::ExtendAdd(2), Width::I64, 0, 1, 2, 0).unwrap(),
        [0x8b224820]
    );
    assert_eq!(
        select(Op::Ctz, Width::I32, 0, 0, 0, 0).unwrap(),
        [0x5ac00000, 0x5ac01000]
    );
    assert!(select(Op::ShiftAdd(32), Width::I32, 0, 0, 0, 0).is_err());
    assert!(select(Op::Mul, Width::I64, 14, 0, 1, 2).is_err());
    let valid = module(&[0x7e, 0x7e], 0x7e, &[0x20, 0, 0x20, 1, 0x7c]);
    for end in [0, 3, 7, 10, valid.len() - 1] {
        assert!(compile(&valid[..end]).is_err());
    }
    assert!(compile(&module(&[0x7e, 0x7f], 0x7e, &[0x20, 0, 0x20, 1, 0x7c])).is_err());
}

#[test]
fn emitted_machine_words_execute_against_wasm_ssa_on_qemu() {
    let mut modules = vec![];
    for (ty, delta) in [(0x7f, 0), (0x7e, 0x12)] {
        for op in 0x67..=0x76 {
            let unary = op < 0x6a;
            let mut body = vec![0x20, 0];
            if !unary {
                body.extend([0x20, 1]);
            }
            body.push(op + delta);
            modules.push((vec![ty; if unary { 1 } else { 2 }], ty, body, None));
        }
        for (op, mask) in [(0x6a, 0x1b000000), (0x6b, 0x1b008000)] {
            modules.push((
                vec![ty; 3],
                ty,
                vec![0x20, 0, 0x20, 1, 0x20, 2, 0x6c + delta, op + delta],
                Some((0x7fe08000, mask)),
            ));
        }
        modules.push((
            vec![ty; 2],
            ty,
            vec![
                0x20,
                0,
                0x20,
                1,
                if ty == 0x7f { 0x41 } else { 0x42 },
                3,
                0x74 + delta,
                0x6a + delta,
            ],
            Some((0x7fe0fc00, 0x0b000c00)),
        ));
    }
    modules.push((
        vec![0x7e, 0x7f],
        0x7e,
        vec![0x20, 0, 0x20, 1, 0xad, 0x42, 2, 0x86, 0x7c],
        Some((0xffe0fc00, 0x8b204800)),
    ));
    // Preserve a dropped trap and source fuel before performing an unrelated add.
    modules.push((
        vec![0x7f; 2],
        0x7f,
        vec![0x20, 0, 0x20, 1, 0x6d, 0x1a, 0x20, 0, 0x41, 7, 0x6a],
        None,
    ));
    let mut guest=String::from(".text\n.global _start\n_start:\nmrs x9,cpacr_el1\norr x9,x9,#0x300000\nmsr cpacr_el1,x9\nisb\nmov x20,sp\n");
    for r in 19..=29 {
        if r != 20 {
            mov(&mut guest, r, 0x7000 + r as u64);
        }
    }
    for r in 8..=15 {
        writeln!(guest, "fmov d{r}, x25").unwrap();
    }
    let mut functions = String::new();
    let mut rng = SplitMix64::new(1972);
    let mut ref_hash = None;
    let mut examples = 0;
    for (i, (types, ty, body, pattern)) in modules.into_iter().enumerate() {
        let wasm = module(&types, ty, &body);
        let mut cs = compile(&wasm).unwrap();
        assert_eq!(cs.len(), 1);
        let code = cs.remove(0);
        if let Some((mask, bits)) = pattern {
            assert!(
                code.words.iter().any(|w| w & mask == bits),
                "missing fused word {bits:x}"
            );
        }
        writeln!(functions, "fn{i}:").unwrap();
        for w in code.words {
            writeln!(functions, ".inst {w:#x}").unwrap();
        }
        let reference = Program::compile(&wasm).unwrap();
        let mut state = reference.instantiate(1000).unwrap().0.unwrap();
        for j in 0..18 {
            let min = if ty == 0x7f { 1 << 31 } else { 1 << 63 };
            let edge = [
                (min, u64::MAX),
                (min, 0),
                (0, 0),
                (u64::MAX, 1),
                (0, u64::MAX),
                (0x12345, 63),
            ];
            let (a, b) = if j < edge.len() {
                edge[j]
            } else {
                (rng.next_u64(), rng.next_u64())
            };
            let args: Vec<_> = types
                .iter()
                .zip([a, b, rng.next_u64()])
                .map(|(&t, v)| {
                    if t == 0x7f {
                        WasmVal::I32(v as u32)
                    } else {
                        WasmVal::I64(v)
                    }
                })
                .collect();
            let fuel = if j < 9 {
                100
            } else if j < 16 {
                (j - 9) as u64
            } else {
                u64::MAX
            };
            for (k, &v) in args.iter().enumerate() {
                let mut bits = raw(v);
                if matches!(v, WasmVal::I32(_)) {
                    bits |= 0xda7a_cafe_0000_0000;
                }
                mov(&mut guest, k as u8, bits);
            }
            let (status, value, left) = match reference.invoke(&mut state, 0, &args, fuel).unwrap()
            {
                ExecutionOutcome::Values {
                    results,
                    remaining_fuel,
                } => (0, Some(raw(results[0])), remaining_fuel),
                ExecutionOutcome::Trapped {
                    reason,
                    remaining_fuel,
                } => (
                    match reason {
                        TrapReason::IntegerDivideByZero => 1,
                        TrapReason::IntegerConversionOverflow => 2,
                        TrapReason::FuelExhausted => 3,
                        _ => panic!("{reason:?}"),
                    },
                    None,
                    remaining_fuel,
                ),
            };
            mov(&mut guest, 16, fuel);
            mov(&mut guest, 9, (j % 2) as u64);
            guest.push_str("cmp x9, #1\n");
            writeln!(guest, "bl fn{i}\ncmp w1,#{status}\nb.ne fail{examples}").unwrap();
            if let Some(v) = value {
                mov(&mut guest, 9, v);
                writeln!(guest, "cmp x0,x9\nb.ne fail{examples}").unwrap();
            }
            mov(&mut guest, 9, left);
            writeln!(guest, "cmp x16,x9\nb.ne fail{examples}").unwrap();
            writeln!(functions,"fail{examples}: adr x1,msg{examples}\nb report\nmsg{examples}: .asciz \"FCMP_A64_FAIL_{i}_{j}\\n\"\n.balign 4").unwrap();
            examples += 1;
        }
        ref_hash = Some(state.memory.as_ref().unwrap().fnv1a64());
    }
    // Force destination-divisor overlap in MSUB-based remainder and all-register
    // overlap in MADD. Flip just the A bit and require the guest to distinguish it.
    mov(&mut guest, 2, 29);
    mov(&mut guest, 3, 6);
    for w in select(Op::RemU, Width::I64, 3, 2, 3, 0).unwrap() {
        writeln!(guest, ".inst {w:#x}").unwrap();
    }
    guest.push_str("cmp x3,#5\nb.ne abi_fail\n");
    let word = select(Op::Madd, Width::I64, 3, 3, 3, 3).unwrap()[0];
    writeln!(guest, ".inst {word:#x}\ncmp x3,#30\nb.ne abi_fail").unwrap();
    mov(&mut guest, 3, 5);
    writeln!(
        guest,
        ".inst {:#x}\ncmp x3,#30\nb.eq abi_fail",
        word ^ (1 << 15)
    )
    .unwrap();
    guest.push_str("cmp sp,x20\nb.ne abi_fail\n");
    for r in 19..=29 {
        if r != 20 {
            mov(&mut guest, 9, 0x7000 + r as u64);
            writeln!(guest, "cmp x{r},x9\nb.ne abi_fail").unwrap();
        }
    }
    for r in 8..=15 {
        writeln!(guest, "fmov x9,d{r}\ncmp x9,x25\nb.ne abi_fail").unwrap();
    }
    mov(&mut guest, 10, 0xcbf29ce484222325);
    mov(&mut guest, 11, 0x100000001b3);
    guest.push_str("adrp x12,memory\nadd x12,x12,:lo12:memory\nmov x13,#65536\n1: ldrb w14,[x12],#1\neor x10,x10,x14\nmul x10,x10,x11\nsubs x13,x13,#1\nb.ne 1b\n");
    mov(&mut guest, 9, ref_hash.unwrap());
    guest.push_str("cmp x9,x10\nb.ne abi_fail\nadr x1,success\nb report\nabi_fail: adr x1,badabi\nreport: mov x0,#4\nhlt #0xf000\nb .\nsuccess:.asciz \"FCMP_A64_PASS\\n\"\nbadabi:.asciz \"FCMP_A64_FAIL_ABI_OR_MEMORY\\n\"\n.balign 4\n");
    guest.push_str(&functions);
    guest.push_str(".data\n.balign 16\nmemory: .byte 0xa5,0x5a\n.zero 65534\n");
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/run_guest.py");
    let mut runner = Command::new("python3")
        .arg(path)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    runner
        .stdin
        .take()
        .unwrap()
        .write_all(guest.as_bytes())
        .unwrap();
    assert!(runner.wait().unwrap().success());
    println!("{examples} native A64 outcomes matched Wasm SSA");
}
