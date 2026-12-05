use fcmp_abi::{fnv1a64, SplitMix64};
use fcmp_isel_x64_simd::*;
fn leb(mut x: usize) -> Vec<u8> {
    let mut b = vec![];
    loop {
        let v = (x & 127) as u8;
        x >>= 7;
        b.push(if x == 0 { v } else { v | 128 });
        if x == 0 {
            return b;
        }
    }
}
fn sec(m: &mut Vec<u8>, id: u8, b: &[u8]) {
    m.push(id);
    m.extend(leb(b.len()));
    m.extend(b)
}
fn module(params: &[u8], results: &[u8], expr: &[u8], mem: bool) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    let mut t = vec![1, 0x60, params.len() as u8];
    t.extend(params);
    t.push(results.len() as u8);
    t.extend(results);
    sec(&mut m, 1, &t);
    sec(&mut m, 3, &[1, 0]);
    if mem {
        sec(&mut m, 5, &[1, 0, 1])
    }
    let mut code = vec![0];
    code.extend(expr);
    code.push(0x0b);
    let mut bodies = vec![1];
    bodies.extend(leb(code.len()));
    bodies.extend(code);
    sec(&mut m, 10, &bodies);
    m
}
fn random(r: &mut SplitMix64) -> [u8; 16] {
    let mut a = [0; 16];
    a[..8].copy_from_slice(&r.next_u64().to_le_bytes());
    a[8..].copy_from_slice(&r.next_u64().to_le_bytes());
    a
}
fn compiled(op: u32, arity: usize) -> Vec<u8> {
    let mut e = vec![];
    for i in 0..arity {
        e.extend([0x20, i as u8])
    }
    e.push(0xfd);
    e.extend(leb(op as usize));
    module(&vec![0x7b; arity], &[0x7b], &e, false)
}
#[test]
fn swizzle_unsigned_all_bytes_and_signed_dot_wrap() {
    let a = std::array::from_fn(|i| (37 * i + 11) as u8);
    for base in 0..256 {
        let ix = std::array::from_fn(|j| (base + j) as u8);
        let truth = std::array::from_fn(|j| if ix[j] < 16 { a[ix[j] as usize] } else { 0 });
        assert_eq!(
            Kernel::Swizzle.evaluate(a, ix, [0; 16], Backend::Auto),
            truth
        );
    }
    let min = [0x00, 0x80].repeat(8).try_into().unwrap();
    assert_eq!(
        Kernel::DotI16.evaluate(min, min, [0; 16], Backend::Auto),
        [0, 0, 0, 0x80].repeat(4).as_slice()
    );
}
#[test]
fn actual_module_matches_reference_and_dense_vectors() {
    let mut rng = SplitMix64::new(0x3891);
    for (k, op, arity) in [
        (Kernel::Swizzle, 14, 2),
        (Kernel::Bitselect, 0x52, 3),
        (Kernel::DotI16, 0xba, 2),
        (Kernel::MinF32, 0xe8, 2),
        (Kernel::MaxF32, 0xe9, 2),
    ] {
        let m = compiled(op, arity);
        let f = Function::compile(&m, 0).unwrap();
        assert_eq!(f.selected_count(k), 1);
        let ir = fcmp_ir_interp::Program::compile(&m).unwrap();
        let mut state = ir.instantiate(100).unwrap().0.unwrap();
        for i in 0..600 {
            let a = random(&mut rng);
            let mut b = random(&mut rng);
            let mut c = random(&mut rng);
            if i % 5 == 0 {
                b = a
            }
            if i % 7 == 0 {
                c = b
            }
            if i % 9 == 0 {
                c = a
            }
            let ar = [WasmVal::V128(a), WasmVal::V128(b), WasmVal::V128(c)];
            let args = &ar[..arity];
            let fuel = if i < 12 { i } else { 90 };
            let expected = ir.invoke(&mut state, 0, args, fuel).unwrap();
            for mode in [Backend::Auto, Backend::Portable] {
                assert_eq!(f.execute(args, &mut [], fuel, mode).unwrap(), expected)
            }
            let bits = match k {
                Kernel::DotI16 => {
                    let mut o = [0; 16];
                    for lane in 0..4 {
                        let ext = |x: &[u8; 16], p: usize| {
                            i64::from(i16::from_le_bytes([x[p], x[p + 1]]))
                        };
                        let p = 4 * lane;
                        let d = ext(&a, p) * ext(&b, p) + ext(&a, p + 2) * ext(&b, p + 2);
                        o[p..p + 4].copy_from_slice(&(d as u32).to_le_bytes());
                    }
                    o
                }
                Kernel::Bitselect => std::array::from_fn(|i| (a[i] & c[i]) | (!c[i] & b[i])),
                Kernel::Swizzle => {
                    std::array::from_fn(|i| a.get(b[i] as usize).copied().unwrap_or(0))
                }
                _ => continue,
            };
            assert_eq!(k.evaluate(a, b, c, Backend::Auto), bits);
        }
    }
}
#[test]
fn float_nan_payload_both_zero_orders_and_subnormals() {
    let patterns: [u32; 18] = [
        0,
        1,
        0x007fffff,
        0x00800000,
        0x80000000,
        0x80000001,
        0x807fffff,
        0x7f800000,
        0xff800000,
        0x7fa00005,
        0x7fc00001,
        0xffa12345,
        0xffc0beef,
        1.0f32.to_bits(),
        (-2.0f32).to_bits(),
        0x7f7fffff,
        0xff7fffff,
        0x80800000,
    ];
    for (i, &x) in patterns.iter().enumerate() {
        for (j, &y) in patterns.iter().enumerate() {
            let left = [x, y, patterns[(i + 2) % 18], patterns[(j + 5) % 18]];
            let right = [y, x, patterns[(j + 3) % 18], patterns[(i + 9) % 18]];
            let pack = |a: [u32; 4]| -> [u8; 16] {
                std::array::from_fn(|i| a[i / 4].to_le_bytes()[i % 4])
            };
            for k in [Kernel::MinF32, Kernel::MaxF32] {
                let truth = std::array::from_fn(|i| {
                    let a = f32::from_bits(left[i]);
                    let b = f32::from_bits(right[i]);
                    if a.is_nan() || b.is_nan() {
                        0x7fc00000
                    } else if a == b {
                        if k == Kernel::MinF32 {
                            left[i] | right[i]
                        } else {
                            left[i] & right[i]
                        }
                    } else if (a < b) == (k == Kernel::MinF32) {
                        left[i]
                    } else {
                        right[i]
                    }
                });
                for mode in [Backend::Auto, Backend::Portable] {
                    assert_eq!(
                        k.evaluate(pack(left), pack(right), [0; 16], mode),
                        pack(truth)
                    )
                }
            }
        }
    }
}
#[test]
fn memory_fuel_aliases_and_conditional_phi() {
    // One module stores bitselected bytes, reloads them, then uses aliased
    // locals in four native operations. An OOB store cannot modify memory.
    let e = [
        0x20, 0, 0x20, 1, 0x20, 2, 0x20, 3, 0xfd, 0x52, 0xfd, 0x0b, 0, 0, 0x20, 0, 0xfd, 0x00, 0,
        0, 0x20, 2, 0xfd, 14, 0x20, 1, 0xfd, 0xba, 1, 0x20, 1, 0xfd, 0xe8, 1, 0x20, 2, 0xfd, 0xe9,
        1,
    ];
    let m = module(&[0x7f, 0x7b, 0x7b, 0x7b], &[0x7b], &e, true);
    let f = Function::compile(&m, 0).unwrap();
    let ir = fcmp_ir_interp::Program::compile(&m).unwrap();
    let mut r = SplitMix64::new(8188);
    for address in [0, 23, 65520, 65521, u32::MAX] {
        for fuel in 0..23 {
            let mut state = ir.instantiate(10).unwrap().0.unwrap();
            let args = [
                WasmVal::I32(address),
                WasmVal::V128(random(&mut r)),
                WasmVal::V128(random(&mut r)),
                WasmVal::V128(random(&mut r)),
            ];
            let expected = ir.invoke(&mut state, 0, &args, fuel).unwrap();
            let mut bytes = vec![0; 65536];
            state
                .memory
                .as_ref()
                .unwrap()
                .read(0, 0, &mut bytes)
                .unwrap();
            for mode in [Backend::Auto, Backend::Portable] {
                let mut mem = vec![0; 65536];
                assert_eq!(f.execute(&args, &mut mem, fuel, mode).unwrap(), expected);
                assert_eq!(fnv1a64(&mem), fnv1a64(&bytes));
                assert_eq!(mem, bytes)
            }
        }
    }
    let m = module(
        &[0x7f, 0x7b, 0x7b],
        &[0x7b],
        &[
            0x20, 0, 0x04, 0x7b, 0x20, 1, 0x20, 1, 0xfd, 0xba, 1, 0x05, 0x20, 2, 0x20, 2, 0xfd, 14,
            0x0b,
        ],
        false,
    );
    let f = Function::compile(&m, 0).unwrap();
    let ir = fcmp_ir_interp::Program::compile(&m).unwrap();
    for cond in [0, 1, u32::MAX] {
        for fuel in 0..20 {
            let a = [
                WasmVal::I32(cond),
                WasmVal::V128(random(&mut r)),
                WasmVal::V128(random(&mut r)),
            ];
            let mut state = ir.instantiate(10).unwrap().0.unwrap();
            assert_eq!(
                f.execute(&a, &mut [], fuel, Backend::Auto).unwrap(),
                ir.invoke(&mut state, 0, &a, fuel).unwrap()
            )
        }
    }
}
#[cfg(target_arch = "x86_64")]
#[test]
fn altered_denormal_mode_preserves_exact_v128_bits() {
    use std::arch::asm;
    if !std::is_x86_feature_detected!("avx2") {
        return;
    }
    fn read() -> u32 {
        let mut csr = 0u32;
        unsafe { asm!("stmxcsr [{p}]",p=in(reg)&mut csr,options(nostack,preserves_flags)) };
        csr
    }
    struct Restore(u32);
    impl Drop for Restore {
        fn drop(&mut self) {
            unsafe { asm!("ldmxcsr [{p}]",p=in(reg)&self.0,options(nostack,preserves_flags)) }
        }
    }
    let restore = Restore(read());
    let altered = restore.0 | 0x8040;
    unsafe { asm!("ldmxcsr [{p}]",p=in(reg)&altered,options(nostack,preserves_flags)) };
    let pos = [1, 0, 0, 0].repeat(4).try_into().unwrap();
    let minus = [1, 0, 0, 0x80].repeat(4).try_into().unwrap();
    let lo = Kernel::MinF32.evaluate(pos, minus, [0; 16], Backend::Auto);
    let hi = Kernel::MaxF32.evaluate(pos, minus, [0; 16], Backend::Auto);
    let after = read();
    drop(restore);
    assert_eq!(lo, minus);
    assert_eq!(hi, pos);
    assert_eq!(after & 0xffc0, altered & 0xffc0);
}
#[test]
fn malformed_module_types_and_indices() {
    let m = compiled(0x52, 3);
    for i in 0..m.len() {
        assert!(Function::compile(&m[..i], 0).is_err());
    }
    assert!(Function::compile(&m, 98).is_err());
    let f = Function::compile(&m, 0).unwrap();
    assert!(f
        .execute(&[WasmVal::I32(1); 3], &mut [], 10, Backend::Auto)
        .is_err());
    for expr in [
        &[0xfd, 0xba][..],
        &[0xfd, 0xff, 0xff, 0xff, 0xff, 0x1f],
        &[0x20, 0, 0xfd, 0x0e],
        &[0x20, 0, 0xfd, 0, 0, 0],
        &[0xfd, 0x0c, 1],
    ] {
        assert!(Function::compile(&module(&[0x7f], &[0x7b], expr, false), 0).is_err());
    }
}
