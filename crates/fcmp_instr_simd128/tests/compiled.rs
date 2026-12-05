use fcmp_abi::SplitMix64;
use fcmp_instr_simd128::*;
use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

fn leb(mut n: u32) -> Vec<u8> {
    let mut v = Vec::new();
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        v.push(if n != 0 { b | 128 } else { b });
        if n == 0 {
            return v;
        }
    }
}
fn sleb(mut n: i64) -> Vec<u8> {
    let mut v = Vec::new();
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
fn section(w: &mut Vec<u8>, id: u8, p: &[u8]) {
    w.push(id);
    w.extend(leb(p.len() as u32));
    w.extend(p);
}
fn const_val(b: &mut Vec<u8>, v: WasmVal) {
    match v {
        WasmVal::I32(x) => {
            b.push(0x41);
            b.extend(sleb(i64::from(x as i32)));
        }
        WasmVal::I64(x) => {
            b.push(0x42);
            b.extend(sleb(x as i64));
        }
        WasmVal::F32Bits(x) => {
            b.push(0x43);
            b.extend(x.to_le_bytes());
        }
        WasmVal::F64Bits(x) => {
            b.push(0x44);
            b.extend(x.to_le_bytes());
        }
        WasmVal::V128(x) => {
            b.extend([0xfd, 0x0c]);
            b.extend(x);
        }
    }
}
fn module(inst: &[u8], args: &[WasmVal], returns: Option<ValType>) -> Vec<u8> {
    let mut w = b"\0asm\x01\0\0\0".to_vec();
    section(&mut w, 1, &[1, 0x60, 0, 0]);
    section(&mut w, 3, &[1, 0]);
    section(&mut w, 5, &[1, 0, 1]);
    section(
        &mut w,
        7,
        &[2, 3, b'r', b'u', b'n', 0, 0, 3, b'm', b'e', b'm', 2, 0],
    );
    let mut body = vec![0];
    if returns.is_some() {
        const_val(&mut body, WasmVal::I32(2048));
    }
    for &arg in args {
        const_val(&mut body, arg);
    }
    body.extend(inst);
    if let Some(r) = returns {
        body.extend(match r {
            ValType::I32 => vec![0x36, 2, 0],
            ValType::I64 => vec![0x37, 3, 0],
            ValType::F32 => vec![0x38, 2, 0],
            ValType::F64 => vec![0x39, 3, 0],
            ValType::V128 => vec![0xfd, 11, 4, 0],
            _ => unreachable!(),
        });
    }
    body.push(0x0b);
    let mut code = vec![1];
    code.extend(leb(body.len() as u32));
    code.extend(body);
    section(&mut w, 10, &code);
    w
}
fn hex(b: &[u8]) -> String {
    let mut out = String::with_capacity(b.len() * 2);
    for x in b {
        write!(out, "{x:02x}").unwrap();
    }
    out
}
fn result_bytes(v: WasmVal) -> Vec<u8> {
    match v {
        WasmVal::I32(n) | WasmVal::F32Bits(n) => n.to_le_bytes().to_vec(),
        WasmVal::I64(n) | WasmVal::F64Bits(n) => n.to_le_bytes().to_vec(),
        WasmVal::V128(b) => b.to_vec(),
    }
}
fn encoded(code: u32, seed: usize, rng: &mut SplitMix64) -> Vec<u8> {
    let mut b = vec![0xfd];
    b.extend(leb(code));
    if code <= 11 || (84..=93).contains(&code) {
        b.push(0);
        b.extend(leb([0, 1, 129, 3][seed]));
    }
    if (84..=91).contains(&code) {
        let count = 16 >> (code % 4);
        b.push(if seed % 2 == 0 { 0 } else { count - 1 } as u8);
    }
    if (21..=34).contains(&code) {
        let count = match code {
            21..=23 => 16,
            24..=26 => 8,
            27 | 28 | 31 | 32 => 4,
            _ => 2,
        };
        b.push(if seed % 2 == 0 { 0 } else { count - 1 });
    }
    if code == 12 || code == 13 {
        for _ in 0..16 {
            let x = rng.next_u64() as u8;
            b.push(if code == 13 { x % 32 } else { x });
        }
    }
    b
}
fn sample(ty: ValType, name: &str, seed: usize, operand: usize, rng: &mut SplitMix64) -> WasmVal {
    let n = rng.next_u64();
    match ty {
        ValType::I32 if name.starts_with("v128.load") || name.starts_with("v128.store") => {
            WasmVal::I32([0, 21, 13, 65534][seed])
        }
        ValType::I32 => WasmVal::I32([0, 31, 64, u32::MAX][seed]),
        ValType::I64 => WasmVal::I64(n),
        ValType::F32 => WasmVal::F32Bits(n as u32),
        ValType::F64 => WasmVal::F64Bits(n),
        ValType::V128 => {
            let mut b = [0; 16];
            for v in &mut b {
                *v = rng.next_u64() as u8;
            }
            // Keep arithmetic comparisons outside the spec's nondeterministic NaN choice.
            let source = if name.contains("demote") || name.contains("trunc_sat_f64") {
                64
            } else if name.contains("promote") || name.contains("trunc_sat_f32") {
                32
            } else if name.starts_with("f32") && !name.contains("convert") {
                32
            } else if name.starts_with("f64") && !name.contains("convert") {
                64
            } else {
                0
            };
            if source == 32 {
                for (i, c) in b.chunks_exact_mut(4).enumerate() {
                    c.copy_from_slice(
                        &[0.25f32, 0.5, 1.5, 2.5, 4.5, 65535.75, 2147483648., 0.125]
                            [(i + seed + operand) % 8]
                            .to_le_bytes(),
                    );
                }
            } else if source == 64 {
                for (i, c) in b.chunks_exact_mut(8).enumerate() {
                    c.copy_from_slice(
                        &[0.25f64, 0.5, 1.5, 2.5, 2147483648., 4294967297., 0.125, 6.5]
                            [(i + seed + operand) % 8]
                            .to_le_bytes(),
                    );
                }
            } else if seed <= 1 {
                let edge = [0, 1, 127, 128, 255, 254, 0x40, 0xc0];
                for (i, x) in b.iter_mut().enumerate() {
                    *x = edge[(i + seed * 3 + operand * 5) % 8];
                }
            }
            WasmVal::V128(b)
        }
        _ => unreachable!(),
    }
}
#[test]
fn every_defined_instruction_matches_v8_execution_and_memory() {
    let mut rng = SplitMix64::new(0xb53167);
    let mut input = String::new();
    let mut expected = Vec::new();
    let mut count = 0;
    for code in 0..256 {
        for seed in 0..4 {
            let bytes = encoded(code, seed, &mut rng);
            let Ok((d, n)) = decode(&bytes) else { continue };
            assert_eq!(n, bytes.len());
            if seed == 0 {
                count += 1;
            }
            let (types, ret) = d.signature();
            let args: Vec<_> = types
                .iter()
                .enumerate()
                .map(|(i, &v)| sample(v, d.mnemonic(), seed, i, &mut rng))
                .collect();
            let sig = FuncSig::new(types, ret.into_iter().collect());
            let block = CompiledBlock::compile(&bytes, sig.clone(), true).unwrap();
            let mut im = vec![0; 65536];
            for (i, b) in im[..512].iter_mut().enumerate() {
                *b = (37 * i + 11) as u8;
            }
            let mut cm = im.clone();
            let pred = interpret(&bytes, &sig, &args, true, &mut im, 7).unwrap();
            let actual = block.execute(&args, &mut cm, 7).unwrap();
            assert_eq!(pred, actual, "{} {seed}", d.mnemonic());
            assert_eq!(im, cm);
            let result = match actual {
                ExecutionOutcome::Values {
                    results,
                    remaining_fuel: 6,
                } => results
                    .first()
                    .map(|&v| hex(&result_bytes(v)))
                    .unwrap_or_default(),
                ExecutionOutcome::Trapped {
                    reason: TrapReason::OutOfBoundsMemoryAccess,
                    remaining_fuel: 6,
                } => "trap".into(),
                other => panic!("{other:?}"),
            };
            expected.push((
                d.mnemonic(),
                seed,
                format!("{result}|{:016x}", fnv1a64(&cm)),
            ));
            writeln!(
                input,
                "{} {}",
                ret.map(|t| t.byte_width()).unwrap_or(0),
                hex(&module(&bytes, &args, ret))
            )
            .unwrap();
        }
    }
    assert_eq!(count, 236);
    assert_eq!(expected.len(), 944);
    // Compile a chain that consumes intermediate vector slots and performs a
    // real memory write. One changed constant must reach the final memory hash.
    let mut hashes = Vec::new();
    for change in [0u8, 1] {
        let mut body = vec![0xfd, 12];
        body.extend([0x32; 16]);
        body.extend([0xfd, 12]);
        let mut imm = [0x21; 16];
        imm[15] ^= change;
        body.extend(imm);
        body.extend([0xfd, 110, 0xfd, 11, 0, 0]);
        let sig = FuncSig::new(vec![ValType::I32], vec![]);
        let args = [WasmVal::I32(63)];
        let mut memory = vec![0; 65536];
        for (i, b) in memory[..512].iter_mut().enumerate() {
            *b = (37 * i + 11) as u8;
        }
        let mut reference = memory.clone();
        let out = CompiledBlock::compile(&body, sig.clone(), true)
            .unwrap()
            .execute(&args, &mut memory, 4)
            .unwrap();
        assert_eq!(
            out,
            interpret(&body, &sig, &args, true, &mut reference, 4).unwrap()
        );
        assert_eq!(memory, reference);
        assert_eq!(
            out,
            ExecutionOutcome::Values {
                results: vec![],
                remaining_fuel: 0
            }
        );
        let hash = fnv1a64(&memory);
        hashes.push(hash);
        expected.push((
            "four-instruction store",
            usize::from(change),
            format!("|{hash:016x}"),
        ));
        writeln!(input, "0 {}", hex(&module(&body, &args, None))).unwrap();
    }
    assert_ne!(hashes[0], hashes[1]);
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/oracle.js");
    let mut child = Command::new("node")
        .arg(script)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let output = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert_eq!(text.lines().count(), expected.len());
    for ((name, seed, want), got) in expected.into_iter().zip(text.lines()) {
        assert_eq!(want, got, "{name}, seed {seed}");
    }
}
