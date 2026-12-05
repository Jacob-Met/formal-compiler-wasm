use fcmp_abi::SplitMix64;
use fcmp_instr_scalar::*;
use std::process::Command;
use ValType::*;

fn void() -> FuncSig {
    FuncSig::new(vec![], vec![])
}
fn body(bytes: &[u8], ctx: &Context, out: Vec<ValType>) -> bool {
    validate_body(bytes, ctx, &FuncSig::new(vec![], out), &[]).is_ok()
}

#[test]
fn forms_indices_control_and_polymorphic_stack() {
    let ctx = Context {
        types: vec![FuncSig::new(vec![I32], vec![I32])],
        functions: vec![0],
        tables: vec![FuncRef, ExternRef],
        elements: vec![ExternRef],
        memory_count: 1,
        data_count: Some(1),
        declared_functions: [0].into_iter().collect(),
        ..Context::default()
    };
    let good: &[&[u8]] = &[
        &[0x41, 1, 0x41, 0, 0x04, 0, 0x05, 0x0b, 0x1a, 0x0b], // multivalue type-index if
        &[0, 0x1b, 0x1a, 0x0b],
        &[0, 0x11, 0, 0, 0x1a, 0x0b],
        &[0x02, 0x40, 0x41, 0, 0x0e, 1, 0, 0, 0x0b, 0x0b],
        &[0xd2, 0, 0xd1, 0x1a, 0x0b],
        &[0, 0xfc, 8, 0, 0, 0x0b],
        &[0, 0xfc, 12, 0, 1, 0x0b],
        &[0, 0xfc, 14, 1, 1, 0x0b],
        &[0, 0xfc, 17, 1, 0x0b],
        &[0xd0, 0x70, 0xd0, 0x70, 0x41, 0, 0x1c, 1, 0x70, 0x1a, 0x0b],
        &[0x41, 0, 0x28, 2, 0xff, 0xff, 0xff, 0xff, 15, 0x1a, 0x0b],
    ];
    for &bytes in good {
        assert!(body(bytes, &ctx, vec![]), "{bytes:x?}")
    }
    let bad: &[&[u8]] = &[
        &[0x02, 0x40, 0x05, 0x0b, 0x0b],
        &[0x41, 0, 0x04, 0x7f, 0x41, 1, 0x0b, 0x1a, 0x0b],
        &[0x0b, 0x01],
        &[0x02, 0x40, 0x0b],
        &[0x0d, 4, 0x0b],
        &[0x41, 0, 0x28, 3, 0, 0x1a, 0x0b],
        &[0, 0x11, 0, 1, 0x0b],
        &[0, 0xfc, 12, 0, 0, 0x0b],
        &[0, 0xfc, 14, 0, 1, 0x0b],
        &[0, 0xfc, 8, 1, 0, 0x0b],
        &[0xd0, 0x70, 0xd0, 0x70, 0x41, 0, 0x1b, 0x1a, 0x0b],
        &[0, 0x41, 0, 0x7c, 0x0b],
        &[0xd2, 1, 0x1a, 0x0b],
        &[0x02, 0x40, 0x41, 1, 0x0b, 0x1a, 0x0b],
    ];
    for &bytes in bad {
        assert!(!body(bytes, &ctx, vec![]), "{bytes:x?}")
    }
    assert!(!body(&[0, 0xfc, 9, 0, 0x0b], &Context::default(), vec![]));
    let mut no_refs = ctx.clone();
    no_refs.declared_functions.clear();
    assert!(!body(&[0xd2, 0, 0x1a, 0x0b], &no_refs, vec![]));
    let func = FuncSig::new(vec![I32, I64], vec![I64]);
    assert!(validate_body(&[0x20, 1, 0x22, 2, 0x0b], &ctx, &func, &[I64]).is_ok());
    assert!(validate_body(&[0x20, 0, 0x22, 2, 0x0b], &ctx, &func, &[I64]).is_err());
}

#[test]
fn boundaries_and_reserved_encodings() {
    for &(op, n) in &[(0x41, 5), (0x42, 10)] {
        let mut padded = vec![op];
        padded.extend(vec![0xff; n - 1]);
        padded.push(0x7f);
        let (v, used) = decode_one(&padded).unwrap();
        assert_eq!(used, n + 1);
        assert_eq!(
            v.immediate,
            if op == 0x41 {
                Immediate::Bits32(u32::MAX)
            } else {
                Immediate::Bits64(u64::MAX)
            }
        );
        *padded.last_mut().unwrap() = 0x21;
        assert!(decode_one(&padded).is_err());
    }
    for &bytes in &[
        &[0x3f, 0x80, 0][..],
        &[0xfc, 10, 0, 1],
        &[0x1c, 2, 0x7f, 0x7f],
        &[0x0e, 0xff, 0xff, 0xff, 0xff, 15],
        &[0xd0, 0x7f],
        &[0xfc, 18],
        &[0x02, 0x7a],
    ] {
        assert!(decode_one(bytes).is_err())
    }
    let (i, used) = decode_one(&[0x28, 0x82, 0, 0x80, 1, 0xff]).unwrap();
    assert_eq!(used, 5);
    assert_eq!(
        i.immediate,
        Immediate::Mem(MemArg {
            align_log2: 2,
            offset: 128,
            mem_idx: 0
        })
    );
    for op in 0u8..=0xdf {
        let known =
            matches!(op,0x00..=0x05|0x0b..=0x11|0x1a..=0x1c|0x20..=0x26|0x28..=0xc4|0xd0..=0xd2);
        let mut bytes = vec![op, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        if op == 0x1c {
            bytes[1] = 1;
            bytes[2] = 0x7f
        }
        if op == 0xd0 {
            bytes[1] = 0x70
        }
        assert_eq!(decode_one(&bytes).is_ok(), known, "opcode {op:x}");
    }
    for op in 0..=17 {
        let (ins, n) = decode_one(&[0xfc, op, 0, 0]).unwrap();
        assert_eq!(ins.subopcode, Some(u32::from(op)));
        assert_eq!(
            n,
            if op < 8 {
                2
            } else if [8, 10, 12, 14].contains(&op) {
                4
            } else {
                3
            }
        );
    }
    let mut rng = SplitMix64::new(7391);
    for _ in 0..8192 {
        let n = (rng.next_u64() % 32) as usize;
        let bytes: Vec<_> = (0..n).map(|_| rng.next_u64() as u8).collect();
        if let Ok((_, used)) = decode_one(&bytes) {
            assert!(used > 0 && used <= n)
        }
        let _ = validate_body(&bytes, &Context::default(), &void(), &[]);
    }
}

#[test]
fn every_numeric_signature_matches_an_independent_wasm_engine() {
    // Generate modules independently in V8, including invalid type substitutions.
    // No signature lookup table is shared between the oracle and implementation.
    let program = r#"
      const bits=[], types=[127,126,125,124];
      const constants=[[65,0],[66,0],[67,0,0,0,0],[68,0,0,0,0,0,0,0,0]];
      for(let op=0x45;op<=0xcc;op++)for(let a=0;a<4;a++)for(let count=1;count<=2;count++)for(const result of types){
        const instruction=op<=0xc4?[op]:[252,op-0xc5];
        const body=[0,...constants[a],...(count===2?constants[a]:[]),...instruction,11];
        const code=[0,97,115,109,1,0,0,0,1,5,1,96,0,1,result,3,2,1,0,10,body.length+2,1,body.length,...body];
        bits.push(WebAssembly.validate(new Uint8Array(code))?1:0);
      }
      process.stdout.write(Buffer.from(bits));"#;
    let native = Command::new("node").args(["-e", program]).output().unwrap();
    assert!(native.status.success());
    let consts: &[&[u8]] = &[
        &[65, 0],
        &[66, 0],
        &[67, 0, 0, 0, 0],
        &[68, 0, 0, 0, 0, 0, 0, 0, 0],
    ];
    let mut actual = Vec::new();
    for op in 0x45..=0xcc {
        for &c in consts {
            for count in 1..=2 {
                for r in [I32, I64, F32, F64] {
                    let mut b = c.repeat(count);
                    if op <= 0xc4 {
                        b.push(op)
                    } else {
                        b.extend([252, op - 0xc5])
                    }
                    b.push(11);
                    actual.push(u8::from(body(&b, &Context::default(), vec![r])));
                }
            }
        }
    }
    assert_eq!(actual, native.stdout);
}

#[test]
fn float_payloads_unsigned_extremes_and_truncation() {
    for bits in [0u32, 0x8000_0000, 0x7f80_0000, 0x7fa1_2345, 0xffff_ffff] {
        let mut b = vec![0x43];
        b.extend(bits.to_le_bytes());
        assert_eq!(decode_one(&b).unwrap().0.immediate, Immediate::Bits32(bits));
        for end in 0..b.len() {
            assert!(decode_one(&b[..end]).is_err())
        }
    }
    for bits in [
        0u64,
        1 << 63,
        0x7ff0_0000_0000_0000,
        0x7ff8_0000_0000_4512,
        u64::MAX,
    ] {
        let mut b = vec![0x44];
        b.extend(bits.to_le_bytes());
        assert_eq!(decode_one(&b).unwrap().0.immediate, Immediate::Bits64(bits));
        for end in 0..b.len() {
            assert!(decode_one(&b[..end]).is_err())
        }
    }
    let max = [0x20, 0xff, 0xff, 0xff, 0xff, 15];
    assert_eq!(
        decode_one(&max).unwrap().0.immediate,
        Immediate::Index(u32::MAX)
    );
    let mut invalid = max;
    invalid[5] = 16;
    assert!(decode_one(&invalid).is_err());
    let b = [0x02, 0xff, 0xff, 0xff, 0xff, 15];
    assert_eq!(
        decode_one(&b).unwrap().0.immediate,
        Immediate::Block(BlockType::TypeIndex(u32::MAX))
    );
}
