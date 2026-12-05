use fcmp_global_init_valid::*;

fn vecleb(mut n: usize) -> Vec<u8> {
    let mut bytes = vec![];
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        bytes.push(if n == 0 { b } else { b | 128 });
        if n == 0 {
            return bytes;
        }
    }
}
fn module(sections: &[(u8, Vec<u8>)]) -> Vec<u8> {
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    for (id, payload) in sections {
        bytes.push(*id);
        bytes.extend(vecleb(payload.len()));
        bytes.extend(payload);
    }
    bytes
}
fn expr_section(t: u8, expr: &[u8]) -> Vec<u8> {
    let mut v = vec![1, t, 0];
    v.extend(expr);
    v.push(11);
    v
}
fn no_start(_: StartCall<'_>, _: &Instance<'_>, _: &mut Store, _: u64) -> ExecutionOutcome {
    panic!("unexpected start")
}
#[test]
fn literal_payloads_are_bit_exact_and_type_checked() {
    let mut simd = vec![0xfd, 0x8c, 0];
    let vector: [u8; 16] = std::array::from_fn(|i| (7 * i + 1) as u8);
    simd.extend(vector);
    let c32 = 0x7f80_0001u32;
    let c64 = 0xfff0_0000_0000_0123u64;
    let mut f32 = vec![0x43];
    f32.extend(c32.to_le_bytes());
    let mut f64 = vec![0x44];
    f64.extend(c64.to_le_bytes());
    for (t, expr, want) in [
        (
            0x7f,
            vec![0x41, 0xff, 0xff, 0xff, 0xff, 0x7f],
            Value::Bits(WasmVal::I32(u32::MAX)),
        ),
        (
            0x7e,
            vec![0x42, 0x7e],
            Value::Bits(WasmVal::I64(u64::MAX - 1)),
        ),
        (0x7d, f32, Value::Bits(WasmVal::F32Bits(c32))),
        (0x7c, f64, Value::Bits(WasmVal::F64Bits(c64))),
        (0x7b, simd, Value::Bits(WasmVal::V128(vector))),
        (0x70, vec![0xd0, 0x70], Value::Func(None)),
        (0x6f, vec![0xd0, 0x6f], Value::Extern(None)),
    ] {
        let bytes = module(&[(6, expr_section(t, &expr)), (7, vec![1, 1, b'x', 3, 0])]);
        let plan = validate_module(&bytes).unwrap();
        let mut store = Store::default();
        let inst = plan
            .instantiate(&mut store, |_| None, 55, no_start)
            .unwrap()
            .instance
            .unwrap();
        assert_eq!(store.global(inst.export("x").unwrap()).unwrap(), want);
        let wrong = if t == 0x7f { 0x7d } else { 0x7f };
        assert!(matches!(
            validate_module(&module(&[(6, expr_section(wrong, &expr))])),
            Err(CompileError::OperandStackTypeMismatch { .. })
        ));
        for cut in 1..bytes.len() {
            let _ = validate_module(&bytes[..cut]);
        }
    }
}
#[test]
fn strict_const_boundaries_and_one_byte_mutations() {
    // One imported global. Reading the earlier defined global, even immutable,
    // is forbidden by Core 2.0. Its index is in bounds in the full namespace.
    let import = vec![1, 1, b'm', 1, b'g', 3, 0x7f, 0];
    let global = vec![2, 0x7f, 0, 0x23, 0, 11, 0x7f, 1, 0x23, 0, 11];
    let exports = vec![2, 1, b'a', 3, 1, 1, b'b', 3, 2];
    let valid = module(&[
        (2, import.clone()),
        (6, global.clone()),
        (7, exports.clone()),
    ]);
    assert!(validate_module(&valid).is_ok());
    for (space, index, replacement) in [
        (0, 7, 1),
        (1, 9, 1),
        (1, 9, 2),
        (1, 9, 31),
        (1, 6, 0x7e),
        (1, 7, 2),
        (1, 8, 0x24),
        (1, 10, 0x00),
        (2, 6, b'a'),
        (2, 8, 3),
    ] {
        let mut blocks = [
            (2, import.clone()),
            (6, global.clone()),
            (7, exports.clone()),
        ];
        blocks[space].1[index] = replacement;
        let changed = module(&blocks);
        assert_eq!(
            valid.iter().zip(&changed).filter(|(a, b)| a != b).count(),
            1
        );
        assert!(
            validate_module(&changed).is_err(),
            "mutation {space} {index}"
        );
    }
    for expr in [
        vec![],
        vec![0x41, 0, 0x41, 1],
        vec![0x41, 1, 0x41, 2, 0x6a],
        vec![0x41, 0xff, 0xff, 0xff, 0xff, 0x08],
        vec![0xfd, 13, 0],
        vec![0xd2, 0],
        vec![0xd0, 0x7f],
    ] {
        assert!(validate_module(&module(&[(6, expr_section(0x7f, &expr))])).is_err());
    }
    let mut bad = valid.clone();
    bad.extend([0, 0xff, 0xff, 0xff, 0xff, 0x10]);
    assert!(validate_module(&bad).is_err());
}
#[test]
fn real_function_body_store_checks_even_when_unreachable() {
    for (mutable, valid) in [(0, false), (1, true)] {
        let body = vec![1, 6, 0, 0x00, 0x24, 0, 0x01, 0x0b];
        let bytes = module(&[
            (1, vec![1, 0x60, 0, 0]),
            (3, vec![1, 0]),
            (6, vec![1, 0x7f, mutable, 0x41, 0, 0x0b]),
            (10, body),
        ]);
        assert_eq!(validate_module(&bytes).is_ok(), valid);
    }
}
#[test]
fn reference_identity_interleaved_imports_and_active_passive_segments() {
    let bytes = module(&[
        (1, vec![1, 0x60, 0, 0]),
        (
            2,
            vec![
                3, 1, b'm', 1, b'f', 0, 0, 1, b'm', 1, b'g', 3, 0x70, 0, 1, b'm', 1, b't', 1, 0x70,
                1, 2, 3,
            ],
        ),
        (6, vec![1, 0x70, 0, 0x23, 0, 11]),
        (7, vec![2, 1, b't', 1, 0, 1, b'g', 3, 1]),
        // Active expression segment at slot 1, passive and declarative function lists.
        (
            9,
            vec![3, 4, 0x41, 1, 11, 1, 0xd2, 0, 11, 1, 0, 1, 0, 3, 0, 1, 0],
        ),
        (11, vec![1, 1, 3, 1, 2, 3]),
    ]);
    let plan = validate_module(&bytes).unwrap();
    let mut s = Store::default();
    let sig = FuncSig::new(vec![], vec![]);
    s.add_function(sig.clone());
    let f = s.add_function(sig);
    let Address::Func(id) = f else { unreachable!() };
    let reference = Value::Func(Some(id));
    let g = s
        .add_global(
            GlobalType {
                value: ValType::FuncRef,
                mutable: false,
            },
            reference,
        )
        .unwrap();
    let t = s
        .add_table(
            ValType::FuncRef,
            Limits {
                min: 2,
                max: Some(2),
            },
        )
        .unwrap();
    let result = plan
        .instantiate(
            &mut s,
            |i| {
                Some(match i.name {
                    "f" => f,
                    "g" => g,
                    _ => t,
                })
            },
            9,
            no_start,
        )
        .unwrap();
    let inst = result.instance.unwrap();
    assert_eq!(s.table_value(t, 0).unwrap(), Value::Func(None));
    assert_eq!(s.table_value(t, 1).unwrap(), reference);
    assert_eq!(s.global(inst.export("g").unwrap()).unwrap(), reference);
    assert_eq!(inst.passive_data(0).unwrap(), [1, 2, 3]);
    assert_eq!(inst.passive_elements(0).unwrap(), []);
    assert_eq!(inst.passive_elements(1).unwrap(), [reference]);
    assert_eq!(inst.passive_elements(2).unwrap(), []);
}

#[test]
fn maximum_memory_and_imported_start_dispatch() {
    let bytes = module(&[
        (1, vec![1, 0x60, 0, 0]),
        (2, vec![1, 1, b'm', 1, b'f', 0, 0]),
        (8, vec![0]),
    ]);
    let plan = validate_module(&bytes).unwrap();
    let mut s = Store::default();
    let f = s.add_function(FuncSig::new(vec![], vec![]));
    let memory = s
        .add_memory(Limits {
            min: 65536,
            max: Some(65536),
        })
        .unwrap();
    let result = plan
        .instantiate(
            &mut s,
            |_| Some(f),
            7,
            |call, _, store, fuel| {
                assert_eq!(call.address, f);
                assert_eq!(call.body, None);
                store.write_memory(memory, u32::MAX, &[9]).unwrap();
                assert!(store.write_memory(memory, u32::MAX, &[3, 4]).is_err());
                assert_eq!(store.memory_byte(memory, u32::MAX).unwrap(), 9);
                ExecutionOutcome::Values {
                    results: vec![],
                    remaining_fuel: fuel - 1,
                }
            },
        )
        .unwrap();
    assert_eq!(
        result.outcome,
        ExecutionOutcome::Values {
            results: vec![],
            remaining_fuel: 6
        }
    );
}
#[test]
fn duplicate_imports_preserve_aliasing_and_table_store_checks() {
    let declarations = vec![
        2, 1, b'm', 1, b'x', 3, 0x7f, 1, 1, b'm', 1, b'x', 3, 0x7f, 1,
    ];
    let bytes = module(&[
        (2, declarations),
        (7, vec![2, 1, b'a', 3, 0, 1, b'b', 3, 1]),
    ]);
    let plan = validate_module(&bytes).unwrap();
    let mut s = Store::default();
    let g = s
        .add_global(
            GlobalType {
                value: ValType::I32,
                mutable: true,
            },
            Value::Bits(WasmVal::I32(0)),
        )
        .unwrap();
    let inst = plan
        .instantiate(&mut s, |_| Some(g), 1, no_start)
        .unwrap()
        .instance
        .unwrap();
    s.set_global(inst.export("a").unwrap(), Value::Bits(WasmVal::I32(23)))
        .unwrap();
    assert_eq!(
        s.global(inst.export("b").unwrap()).unwrap(),
        Value::Bits(WasmVal::I32(23))
    );
    let t = s
        .add_table(ValType::ExternRef, Limits { min: 1, max: None })
        .unwrap();
    s.set_table(t, 0, Value::Extern(Some(0xa1))).unwrap();
    assert!(s.set_table(t, 1, Value::Extern(None)).is_err());
    assert!(s.set_table(t, 0, Value::Func(None)).is_err());
    assert_eq!(s.table_value(t, 0).unwrap(), Value::Extern(Some(0xa1)));
}
