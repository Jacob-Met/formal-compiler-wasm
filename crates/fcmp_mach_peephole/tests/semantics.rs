use fcmp_mach_peephole::*;
use std::{path::Path, process::Command};
use TargetIsa::{AArch64Neon as Arm, X86_64Avx2 as X86};
use Width::{W32, W64};
fn module() -> Vec<u8> {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/peephole.wat");
    let r = Command::new("wat2wasm")
        .arg(p)
        .arg("--output=-")
        .output()
        .unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    r.stdout
}
fn op(k: Transfer, w: Width, base: usize, reg: usize, offset: i64, fuel: u64) -> Access {
    Access {
        kind: k,
        width: w,
        base,
        reg,
        offset,
        fuel,
    }
}
#[test]
fn actual_wasm_both_targets_match_shadow_fuel_traps_and_memory() {
    let bytes = module();
    let names = ["zero", "store", "load", "extend", "choose"];
    let mut comparisons = 0;
    for isa in [X86, Arm] {
        let raw: Vec<_> = (0..5)
            .map(|i| compile(&bytes, i, isa, false).unwrap())
            .collect();
        let opt: Vec<_> = (0..5)
            .map(|i| compile(&bytes, i, isa, true).unwrap())
            .collect();
        let code = |i: usize| opt[i].blocks().flatten().copied().collect::<Vec<_>>();
        assert!(code(0).iter().any(|o| matches!(o, Op::SubFlags(..))));
        assert!(!code(0).iter().any(|o| matches!(o, Op::CmpZero(..))));
        assert!(code(1).iter().any(|o| matches!(o, Op::GuardedPair(..))) == (isa == Arm));
        assert!(code(2).iter().any(|o| matches!(o, Op::GuardedPair(..))) == (isa == Arm));
        assert!(!code(3).iter().any(|o| matches!(o, Op::ZeroExtend(..))));
        for addr in [0u32, 1, 8, 65520, 65528, 65532, u32::MAX] {
            for gas in 0..15 {
                let mut vm = fcmp_shadow_vm::Vm::new(fcmp_shadow_vm::Limits {
                    memory_pages: 1,
                    table_elements: 1,
                });
                vm.instantiate("m", fcmp_shadow_vm::Module::compile(&bytes).unwrap(), 0)
                    .unwrap();
                let mut m0 = vec![0; 65536];
                let mut m1 = m0.clone();
                let args = [
                    vec![WasmVal::I64(0x8000000000000000), WasmVal::I64(gas)],
                    vec![
                        WasmVal::I32(addr),
                        WasmVal::I64(0xfedcba9876543210),
                        WasmVal::I64(0x0807060504030201),
                    ],
                    vec![WasmVal::I32(addr)],
                    vec![WasmVal::I32(addr), WasmVal::I32(3)],
                    vec![WasmVal::I32(addr), WasmVal::I32(23), WasmVal::I32(91)],
                ];
                for (i, argv) in args.iter().enumerate() {
                    let expected = vm.invoke("m", names[i], argv, gas).unwrap();
                    let hash = vm.memory_digest("m", "mem").unwrap();
                    assert_eq!(
                        raw[i].invoke(argv, &mut m0, gas).unwrap(),
                        expected,
                        "raw {isa:?} {} {addr} {gas}",
                        names[i]
                    );
                    assert_eq!(
                        opt[i].invoke(argv, &mut m1, gas).unwrap(),
                        expected,
                        "opt {isa:?} {} {addr} {gas}",
                        names[i]
                    );
                    assert_eq!(fcmp_abi::fnv1a64(&m0), hash);
                    assert_eq!(fcmp_abi::fnv1a64(&m1), hash);
                    comparisons += 2;
                }
            }
        }
        assert!(compile(&bytes, 5, isa, true).is_err());
        for invalid in [&bytes[..3], &bytes[..9], &bytes[..bytes.len() - 1]] {
            assert!(compile(invalid, 0, isa, true).is_err());
        }
    }
    eprintln!("{comparisons} before/after ABI and byte-memory comparisons");
}
#[test]
fn all_observed_flag_masks_and_partial_register_writes() {
    let mut rng = fcmp_abi::SplitMix64::new(183);
    let mut runs = 0;
    for isa in [X86, Arm] {
        for w in [W32, W64] {
            for mask in 0..=if isa == Arm { 15 } else { 63 } {
                for i in 0..24 {
                    let mut q = [
                        rng.next_u64(),
                        rng.next_u64(),
                        rng.next_u64(),
                        rng.next_u64(),
                    ];
                    if i < 6 {
                        q[0] = [0, 1, 0x80000000, u32::MAX as u64, 1 << 63, u64::MAX][i];
                        q[1] = [1, 0, 1, 0, 1, u64::MAX][i];
                    }
                    let ops = [
                        Op::Mov(W64, 0, 0),
                        Op::Mov(W32, 2, 2),
                        Op::ZeroExtend(2, 2),
                        Op::Sub(w, 0, 1),
                        Op::CmpZero(w, 0),
                        Op::Imm(W64, 3, 0),
                    ];
                    let code = opt::optimize(isa, &ops, mask).unwrap();
                    let (mut a, mut b) = (q, q);
                    let (mut af, mut bf) = (
                        Flags {
                            bits: 31,
                            defined: 63,
                        },
                        Flags {
                            bits: 31,
                            defined: 63,
                        },
                    );
                    run_block(isa, &ops, &mut a, &mut af, &mut [], &mut 0)
                        .unwrap()
                        .unwrap();
                    run_block(isa, &code, &mut b, &mut bf, &mut [], &mut 0)
                        .unwrap()
                        .unwrap();
                    assert_eq!(a, b);
                    assert_eq!(af.bits & mask, bf.bits & mask);
                    assert_eq!(af.defined & mask, bf.defined & mask);
                    assert_eq!(a[2], q[2] as u32 as u64);
                    runs += 1;
                }
            }
        }
    }
    // Flags used in the middle of the block must protect a MOV-zero even with no live-out flags.
    let raw = [Op::CmpZero(W64, 0), Op::Imm(W32, 1, 0), Op::Set(2, Flag::Z)];
    assert!(matches!(
        opt::optimize(X86, &raw, 0).unwrap()[1],
        Op::Imm(..)
    ));
    assert!(matches!(
        opt::optimize(X86, &[Op::Imm(W64, 1, 0)], 0).unwrap()[0],
        Op::XorZero(1)
    ));
    eprintln!("{runs} flag/width differential cases");
}
#[test]
fn pair_address_alias_offset_and_partial_store_boundaries() {
    for kind in [Transfer::Load, Transfer::Store] {
        for w in [W32, W64] {
            let k = w.bytes_for_test();
            for scaled in [-65, -64, -1, 0, 63, 64] {
                for (base, r, s) in [(0, 1, 2), (0, 0, 1), (0, 1, 0), (0, 1, 1)] {
                    let a = op(kind, w, base, r, scaled * k, 3);
                    let b = op(kind, w, base, s, (scaled + 1) * k, 2);
                    let allowed = (-64..=63).contains(&scaled)
                        && r != s
                        && (kind != Transfer::Load || r != base);
                    assert_eq!(can_pair(a, b), allowed);
                    let code = opt::optimize(Arm, &[Op::Mem(a), Op::Mem(b)], 0).unwrap();
                    assert_eq!(matches!(code[0], Op::GuardedPair(..)), allowed);
                    for addr in [0, 7, 8, 12, 16, 20, 24, 31, 256, 512, u32::MAX as u64] {
                        for fuel in 0..=5 {
                            let regs = [addr, 0x0706050403020100, 0xfedcba9876543210];
                            let (mut a0, mut a1) = (regs, regs);
                            let m: [u8; 32] = std::array::from_fn(|i| i as u8);
                            let (mut m0, mut m1) = (m, m);
                            let (mut f0, mut f1) = (fuel, fuel);
                            let e0 = run_block(
                                Arm,
                                &[Op::Mem(a), Op::Mem(b)],
                                &mut a0,
                                &mut Flags::default(),
                                &mut m0,
                                &mut f0,
                            )
                            .unwrap();
                            let e1 = run_block(
                                Arm,
                                &code,
                                &mut a1,
                                &mut Flags::default(),
                                &mut m1,
                                &mut f1,
                            )
                            .unwrap();
                            assert_eq!((e0, a0, m0, f0), (e1, a1, m1, f1));
                        }
                    }
                }
            }
        }
    }
    let a = op(Transfer::Store, W64, 0, 1, 0, 1);
    let mut b = a;
    b.reg = 2;
    b.offset = 8;
    let mut m = [0_u8; 8];
    let mut fuel = 1;
    let e = run_block(
        Arm,
        &[Op::GuardedPair(a, b)],
        &mut [0, 0x1234, 7],
        &mut Flags::default(),
        &mut m,
        &mut fuel,
    )
    .unwrap();
    assert_eq!(e, Err(TrapReason::FuelExhausted));
    assert_eq!(u64::from_le_bytes(m), 0x1234);
}
trait WidthBytes {
    fn bytes_for_test(self) -> i64;
}
impl WidthBytes for Width {
    fn bytes_for_test(self) -> i64 {
        match self {
            W32 => 4,
            W64 => 8,
        }
    }
}

#[test]
fn aarch64_pair_word_round_trips_signed_scaled_immediates() {
    for width in [W32, W64] {
        for kind in [Transfer::Load, Transfer::Store] {
            let k = width.bytes_for_test();
            for imm in -64..=63 {
                let a = op(kind, width, 17, 2, imm * k, 1);
                let b = Access {
                    reg: 11,
                    offset: a.offset + k,
                    ..a
                };
                let bits = pair_word(a, b).unwrap();
                assert_eq!(
                    bits & 0x7fc00000,
                    if kind == Transfer::Load {
                        0x29400000
                    } else {
                        0x29000000
                    }
                );
                assert_eq!((bits >> 31) != 0, width == W64);
                let signed = (((bits >> 15) as i32 & 127) << 25) >> 25;
                assert_eq!(i64::from(signed) * k, a.offset);
                assert_eq!((bits >> 5) & 31, 17);
                assert_eq!(bits & 31, 2);
                assert_eq!((bits >> 10) & 31, 11);
            }
        }
    }
    let a = op(Transfer::Load, W64, 31, 0, 0, 1);
    assert!(pair_word(
        a,
        Access {
            reg: 1,
            offset: 8,
            ..a
        }
    )
    .is_none());
}

#[test]
fn a_32_bit_self_move_with_live_upper_input_is_observable() {
    for isa in [Arm, X86] {
        let ops = opt::optimize(isa, &[Op::Mov(W32, 0, 0)], 0).unwrap();
        let mut regs = [0xcafe_0123_ffff_0007];
        run_block(isa, &ops, &mut regs, &mut Flags::default(), &mut [], &mut 0)
            .unwrap()
            .unwrap();
        assert_eq!(regs[0], 0xffff_0007);
    }
}
#[test]
fn first_load_can_replace_the_address_register_for_the_second_load() {
    let a = op(Transfer::Load, W64, 0, 0, 0, 1);
    let b = Access {
        reg: 1,
        offset: 8,
        ..a
    };
    let optimized = opt::optimize(Arm, &[Op::Mem(a), Op::Mem(b)], 0).unwrap();
    let mut mem = [0; 24];
    mem[..8].copy_from_slice(&8u64.to_le_bytes());
    mem[8..16].copy_from_slice(&11u64.to_le_bytes());
    mem[16..].copy_from_slice(&29u64.to_le_bytes());
    let mut regs = [0, 0];
    run_block(
        Arm,
        &optimized,
        &mut regs,
        &mut Flags::default(),
        &mut mem,
        &mut 2,
    )
    .unwrap()
    .unwrap();
    assert_eq!(regs, [8, 29]);
}

#[test]
fn flags_live_on_early_exit_survive_a_later_flag_definition() {
    let ops = [
        Op::CmpZero(W64, 0),
        Op::Imm(W64, 1, 0),
        Op::Fuel(1),
        Op::CmpZero(W64, 1),
    ];
    let code = opt::optimize(X86, &ops, Flag::Z.bit()).unwrap();
    let mut f = Flags::default();
    assert_eq!(
        run_block(X86, &code, &mut [7, 9], &mut f, &mut [], &mut 0).unwrap(),
        Err(TrapReason::FuelExhausted)
    );
    assert_eq!(f.bits & Flag::Z.bit(), 0);
}
