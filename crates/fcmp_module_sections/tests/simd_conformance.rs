use fcmp_abi::{CompileError, ValType};
use fcmp_module_sections::parse_module;
fn module(expr: &[u8], memory: bool) -> Vec<u8> {
    let mut b = b"\0asm\x01\0\0\0".to_vec();
    b.extend([1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0]);
    if memory {
        b.extend([5, 3, 1, 0, 1]);
    }
    assert!(expr.len() < 110);
    b.extend([10, expr.len() as u8 + 4, 1, expr.len() as u8 + 2, 0]);
    b.extend(expr);
    b.push(11);
    b
}
#[test]
fn module_dispatch_respects_nested_floors_and_validates_dead_immediates() {
    let mut outer = vec![0xfd, 12];
    outer.extend([0; 16]);
    let mut below = outer.clone();
    below.extend([2, 0x40, 0xfd, 0x4d, 0x1a, 11, 0x1a]);
    assert!(matches!(
        parse_module(&module(&below, false)),
        Err(CompileError::OperandStackTypeMismatch {
            expected: ValType::V128,
            actual: None
        })
    ));
    let mut dead = outer;
    dead.extend([2, 0x40, 0, 0xfd, 0x4d, 0x1a, 11, 0x1a]);
    assert!(parse_module(&module(&dead, false)).is_ok());
    let mut typed = vec![0x41, 0, 4, 0x40, 0, 0x41, 0, 0xfd, 0x4d, 26, 5, 1, 11];
    assert!(matches!(
        parse_module(&module(&typed, false)),
        Err(CompileError::OperandStackTypeMismatch {
            expected: ValType::V128,
            actual: Some(ValType::I32)
        })
    ));
    typed.drain(5..7);
    assert!(parse_module(&module(&typed, false)).is_ok());
    assert!(
        matches!(parse_module(&module(&[0,0xfd,84,0,0,16,26],true)),Err(CompileError::TranslationValidationFailure(s)) if s.contains("lane index"))
    );
    assert!(matches!(
        parse_module(&module(&[0, 0xfd, 84, 0, 0, 15, 26], false)),
        Err(CompileError::UnknownIndex {
            kind: "memory",
            index: 0
        })
    ));
    assert!(parse_module(&module(&[0, 0xfd, 84, 0, 0, 15, 26], true)).is_ok());
}
#[test]
fn padded_opcode_is_consumed_exactly_and_scalar_validation_survives_dispatch() {
    assert!(parse_module(&module(
        &[0, 0xfd, 0xcd, 0x80, 0x80, 0x80, 0, 26, 0x41, 7, 26],
        false
    ))
    .is_ok());
    assert!(matches!(
        parse_module(&module(&[0, 0xfd, 0x80, 0x80, 0x80, 0x80, 0x10], true)),
        Err(CompileError::InvalidLeb128Encoding)
    ));
    assert!(parse_module(&module(&[0x41, 1, 0x42, 0, 0x6a, 26], false)).is_err());
}

#[test]
fn production_module_reader_and_v8_agree_on_every_core_simd_subopcode() {
    use fcmp_simd_validator::{validate_one, Frame};
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let mut input = String::new();
    let mut cases = Vec::new();
    let mut count = 0;
    let mut case = |op: u32, label: &str, expression: &[u8], want: bool| {
        let bytes = module(expression, true);
        let got = parse_module(&bytes).is_ok();
        assert_eq!(got, want, "module reader {op:#x} {label}");
        for b in bytes {
            use std::fmt::Write;
            write!(input, "{b:02x}").unwrap();
        }
        input.push('\n');
        cases.push((op, label.to_owned(), want));
    };
    let push = |ty: ValType, b: &mut Vec<u8>| match ty {
        ValType::I32 => b.extend([0x41, 0]),
        ValType::I64 => b.extend([0x42, 0]),
        ValType::F32 => b.extend([0x43, 0, 0, 0, 0]),
        ValType::F64 => b.extend([0x44, 0, 0, 0, 0, 0, 0, 0, 0]),
        ValType::V128 => {
            b.extend([0xfd, 12]);
            b.extend([0; 16]);
        }
        _ => panic!("unexpected SIMD reference operand"),
    };
    for op in 0..256 {
        let mut prefix = vec![0xfd];
        if op < 128 {
            prefix.push(op as u8)
        } else {
            prefix.extend([(op & 127) as u8 | 128, 1]);
        }
        let mut buffer = prefix.clone();
        buffer.extend([0; 16]);
        let mut stack = vec![];
        let decoded = validate_one(
            &buffer,
            true,
            Frame {
                height: 0,
                unreachable: true,
            },
            &mut stack,
        );
        let Ok((inst, used)) = decoded else {
            let mut body = vec![0];
            body.extend(prefix);
            body.push(0);
            case(op, "reserved", &body, false);
            continue;
        };
        count += 1;
        let bytes = &buffer[..used];
        let (args, result) = inst.signature();
        let mut good = Vec::new();
        for &t in &args {
            push(t, &mut good);
        }
        good.extend(bytes);
        if result.is_some() {
            good.push(26);
        }
        case(op, "reachable", &good, true);
        let mut dead = vec![0];
        dead.extend(bytes);
        dead.push(0);
        case(op, "unreachable", &dead, true);
        if let Some(&t) = args.last() {
            let mut bad = vec![0];
            push(
                if t == ValType::I32 {
                    ValType::F32
                } else {
                    ValType::I32
                },
                &mut bad,
            );
            bad.extend(bytes);
            bad.push(0);
            case(op, "explicit type survives unreachable", &bad, false);
        }
    }
    assert_eq!(count, 236);
    let js="const fs=require('node:fs');for(const s of fs.readFileSync(0,'utf8').trim().split('\\n'))console.log(+WebAssembly.validate(Buffer.from(s,'hex')))";
    let mut p = Command::new("node")
        .args(["-e", js])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = p.stdin.take().unwrap();
    let sender = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let out = p.wait_with_output().unwrap();
    sender.join().unwrap().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let output = String::from_utf8(out.stdout).unwrap();
    assert_eq!(output.lines().count(), cases.len());
    println!("production parser/V8 modules: {}", cases.len());
    for ((op, label, want), line) in cases.into_iter().zip(output.lines()) {
        assert_eq!(line, if want { "1" } else { "0" }, "V8 {op:#x} {label}");
    }
}
