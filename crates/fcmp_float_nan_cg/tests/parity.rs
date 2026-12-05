use fcmp_abi::{fnv1a64, ExecutionOutcome, FuncSig, SplitMix64, TrapReason, ValType, WasmVal};
use fcmp_float_nan_cg::{compile, decode_x64_outcome};
use fcmp_interp_alu::ScalarFunction;
use fcmp_ir_interp::Program;
use std::{
    collections::BTreeSet,
    fmt::Write as _,
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

fn leb(mut n: usize) -> Vec<u8> {
    let mut v = Vec::new();
    loop {
        let d = (n & 127) as u8;
        n >>= 7;
        v.push(d | if n > 0 { 128 } else { 0 });
        if n == 0 {
            return v;
        }
    }
}
fn section(w: &mut Vec<u8>, id: u8, data: Vec<u8>) {
    w.push(id);
    w.extend(leb(data.len()));
    w.extend(data);
}
fn expr(id: usize) -> Vec<u8> {
    let k = id % 8;
    let mut v = vec![0x20, 0];
    if id % 3 == 1 {
        v.extend([0x1a, 0x20, 0]);
    }
    if id >= 8 {
        v.extend([0xfc, k as u8]);
    } else {
        v.push(if k >= 4 {
            0xae + k as u8 - 4
        } else {
            0xa8 + k as u8
        });
    }
    if id % 3 == 1 {
        v.extend([0x20, 0, 0x1a]);
    }
    v.push(11);
    v
}
fn sig(id: usize) -> FuncSig {
    FuncSig::new(
        vec![if id & 2 == 0 {
            ValType::F32
        } else {
            ValType::F64
        }],
        vec![if id & 4 == 0 {
            ValType::I32
        } else {
            ValType::I64
        }],
    )
}
fn module() -> Vec<u8> {
    let mut w = b"\0asm\x01\0\0\0".to_vec();
    let mut types = vec![16];
    let mut funcs = vec![16];
    let mut bodies = vec![16];
    for id in 0..16 {
        types.extend([
            96,
            1,
            if id & 2 == 0 { 125 } else { 124 },
            1,
            if id & 4 == 0 { 127 } else { 126 },
        ]);
        funcs.push(id as u8);
        let e = expr(id);
        bodies.extend(leb(1 + e.len()));
        bodies.push(0);
        bodies.extend(e);
    }
    section(&mut w, 1, types);
    section(&mut w, 3, funcs);
    section(&mut w, 5, vec![1, 0, 1]);
    section(&mut w, 10, bodies);
    w
}

/// Decode the IEEE fields as an integer significand times a power of two.
/// No machine float operation or native integer cast enters this reference.
fn expected(id: usize, bits: u64) -> Option<u64> {
    let (p, eb) = if id & 2 == 0 { (23, 8) } else { (52, 11) };
    let w = if id & 4 == 0 { 32 } else { 64 };
    let signed = id & 1 == 0;
    let sat = id >= 8;
    let sign = bits & (1u64 << (p + eb)) != 0;
    let expmask = (1u64 << eb) - 1;
    let e = (bits >> p) & expmask;
    let fraction = bits & ((1u64 << p) - 1);
    let limit = 1u128 << (w - u32::from(signed));
    let mask = (1u128 << w) - 1;
    if e == expmask {
        return if !sat {
            None
        } else if fraction != 0 {
            Some(0)
        } else if sign {
            Some(if signed { limit as u64 } else { 0 })
        } else {
            Some((limit - 1) as u64)
        };
    }
    let e = e as i32 - ((1 << (eb - 1)) - 1);
    let m = if e < 0 {
        0
    } else if e > 64 {
        u128::MAX
    } else {
        let f = u128::from(fraction | (1u64 << p));
        if e >= p {
            f << (e - p)
        } else {
            f >> (p - e)
        }
    };
    if sign {
        let lower = if signed { limit } else { 0 };
        if m > lower && !sat {
            None
        } else {
            Some((0u128.wrapping_sub(m.min(lower)) & mask) as u64)
        }
    } else if m >= limit && !sat {
        None
    } else {
        Some(m.min(limit - 1) as u64)
    }
}
fn corpus(id: usize) -> BTreeSet<u64> {
    let (p, eb, bias) = if id & 2 == 0 {
        (23u32, 8u32, 127u64)
    } else {
        (52, 11, 1023)
    };
    let sign = 1u64 << (p + eb);
    let maxe = (1u64 << eb) - 1;
    let frac = (1u64 << p) - 1;
    let mut v = BTreeSet::new();
    let mut rng = SplitMix64::new(0x5741534d + id as u64);
    for e in 0..=maxe {
        v.insert(
            (e << p) | (rng.next_u64() & frac) | if rng.next_u64() & 1 != 0 { sign } else { 0 },
        );
    }
    for e in [
        0,
        1,
        bias - 1,
        bias,
        bias + 1,
        bias + 30,
        bias + 31,
        bias + 32,
        bias + 62,
        bias + 63,
        bias + 64,
        maxe - 1,
        maxe,
    ] {
        for f in [0, 1, 2, frac / 2, frac / 2 + 1, frac - 1, frac] {
            v.insert(e << p | f);
            v.insert(sign | (e << p) | f);
        }
    }
    for exp in [0, 31, 32, 63, 64] {
        let z = (bias + exp) << p;
        let neighbor = 1u64 << p.saturating_sub(exp as u32);
        for threshold in [z, z + neighbor] {
            for k in threshold - 5..=threshold + 5 {
                v.insert(k);
                v.insert(k | sign);
            }
        }
    }
    v
}
fn checked(cmd: &mut Command) {
    let o = cmd.output().unwrap();
    if !o.stdout.is_empty() {
        print!("{}", String::from_utf8_lossy(&o.stdout));
    }
    assert!(
        o.status.success(),
        "{} {}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
}
#[test]
fn execution_on_both_isas_matches_bits_interpreters_and_v8() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let d = std::env::temp_dir().join(format!("fcmp-trunc-native-{}", std::process::id()));
    fs::create_dir_all(&d).unwrap();
    let wasm = module();
    let leaves = compile(&wasm).unwrap();
    assert_eq!(leaves.len(), 16);
    let prog = Program::compile(&wasm).unwrap();
    let (mut state, _) = prog.instantiate(99).unwrap();
    let state = state.as_mut().unwrap();
    let mut memory = vec![0u8; 65536];
    for (i, b) in memory[..257].iter_mut().enumerate() {
        *b = (i * 29) as u8;
    }
    state
        .memory
        .as_mut()
        .unwrap()
        .write(0, 0, &memory[..257])
        .unwrap();
    let mut table = vec![];
    let mut proof_rows = String::new();
    let mut x64 = String::new();
    let mut arm = include_str!("guest.s").to_owned();
    writeln!(arm, "fnv_expected:.quad {}", fnv1a64(&memory)).unwrap();
    let mut calls = 0;
    for (id, leaf) in leaves.iter().enumerate() {
        assert_eq!(leaf.function_index, id as u32);
        x64.push_str(&leaf.emit_x64());
        writeln!(arm, ".balign 4\nfn{id}:").unwrap();
        let code = leaf.emit_arm64().unwrap();
        assert_eq!(code.inputs, 1);
        assert_eq!(code.result_type, sig(id).results[0]);
        for word in code.words {
            writeln!(arm, ".inst {word:#010x}").unwrap();
        }
        let reference = ScalarFunction::compile(&expr(id), sig(id)).unwrap();
        for (idx, bits) in corpus(id).into_iter().enumerate() {
            let arg = if id & 2 == 0 {
                WasmVal::F32Bits(bits as u32)
            } else {
                WasmVal::F64Bits(bits)
            };
            let raw = if id & 2 == 0 {
                bits | 0xfabd_c0de_0000_0000
            } else {
                bits
            };
            let want = expected(id, bits);
            let fuels: &[u64] = if idx % 29 == 0 {
                &[0, 1, 2, 3, 4, 5, 6, 7, 11]
            } else {
                &[7]
            };
            for &fuel in fuels {
                let through = if id % 3 == 1 { 4 } else { 2 };
                let total = if id % 3 == 1 { 7 } else { 3 };
                let (status, val, left) = if fuel < through {
                    (5, 0, 0)
                } else if let Some(v) = want {
                    if fuel < total {
                        (5, 0, 0)
                    } else {
                        (0, v, fuel - total)
                    }
                } else {
                    (2, 0, fuel - through)
                };
                let canonical = decode_x64_outcome(status, left, &sig(id).results, &[val]).unwrap();
                assert_eq!(reference.execute(&[arg], fuel).unwrap(), canonical);
                assert_eq!(
                    prog.invoke(state, id as u32, &[arg], fuel).unwrap(),
                    canonical
                );
                if status != 5 {
                    writeln!(proof_rows, "{id} {raw} {status} {val}").unwrap();
                }
                for f in [id as u64, raw, fuel, status.into(), val, left] {
                    table.extend(f.to_le_bytes());
                }
                calls += 1;
            }
        }
    }
    assert_eq!(state.memory.as_ref().unwrap().fnv1a64(), fnv1a64(&memory));
    let driver = d.join("word_oracle.lean");
    let canonical_proof =
        fs::read_to_string(root.join("../../formal_specs/TruncSatClampingSoundness.lean")).unwrap();
    fs::write(&driver, canonical_proof + include_str!("proof_main.lean")).unwrap();
    let text = d.join("cases.txt");
    fs::write(&text, proof_rows).unwrap();
    checked(Command::new("lean").arg("--run").arg(driver).arg(text));
    let data = d.join("cases.bin");
    fs::write(&data, table).unwrap();
    fs::write(d.join("leaves.S"), x64).unwrap();
    checked(
        Command::new("cc")
            .arg("-O2")
            .arg(root.join("tests/native.c"))
            .arg(d.join("leaves.S"))
            .arg("-o")
            .arg(d.join("native")),
    );
    checked(Command::new(d.join("native")).arg(&data));
    checked(
        Command::new("node")
            .arg(root.join("tests/engine.cjs"))
            .arg(&data),
    );
    arm.push_str(".section .rodata\n.balign 8\nfunctions:\n");
    for i in 0..16 {
        writeln!(arm, ".quad fn{i}").unwrap();
    }
    writeln!(
        arm,
        "records:.incbin \"{}\"\nrecords_end:\n.data\nguard:",
        data.display()
    )
    .unwrap();
    for &b in &memory[..257] {
        writeln!(arm, ".byte {b}").unwrap();
    }
    arm.push_str(".zero 65279\n");
    let helper: PathBuf = root.join("../fcmp_isel_arm64_alu/tests/run_guest.py");
    let mut child = Command::new("python3")
        .arg(helper)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(arm.as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    println!(
        "{calls} x64/A64/SSA executions, guard FNV {:016x}",
        fnv1a64(&memory)
    );
    fs::remove_dir_all(d).unwrap();
}
#[test]
fn malformed_invalid_and_unsupported_inputs_return_errors() {
    let m = module();
    for n in 0..m.len() {
        let r = compile(&m[..n]);
        if n == 8 || n == 10 + usize::from(m[9]) {
            assert!(r.unwrap().is_empty());
        } else {
            assert!(r.is_err(), "accepted truncated module at byte {n}");
        }
    }
    let mut wrong = m.clone();
    let ix = wrong
        .windows(4)
        .position(|x| x == [0x20, 0, 0xa8, 11])
        .unwrap();
    wrong[ix + 2] = 0xaa;
    assert!(compile(&wrong).is_err());
    let mut bad = m.clone();
    bad[ix] = 0xff;
    assert!(compile(&bad).is_err());
    assert!(fcmp_float_nan_cg::Conversion::decode(0xfc, Some(8)).is_err());
    assert!(fcmp_float_nan_cg::Conversion::decode(0xa8, Some(0)).is_err());
    assert_eq!(
        decode_x64_outcome(2, 4, &[], &[]).unwrap(),
        ExecutionOutcome::Trapped {
            reason: TrapReason::IntegerConversionOverflow,
            remaining_fuel: 4
        }
    );
}
