#[path = "../../fcmp_disasm_verify/tests/support/mod.rs"]
mod assembler;
use fcmp_abi::{SplitMix64, TargetIsa::AArch64Neon};
use fcmp_disasm_verify::{decode, verify, Bank, Instruction, Operand, Register};
use fcmp_emit_arm64::*;
use std::fmt::Write;
fn r(n: u8, bits: u16) -> Operand {
    Operand::Register(Register {
        bank: Bank::Gpr,
        number: n,
        bits,
        element_bits: 0,
    })
}
fn logical_cases(bits: u32) -> Vec<u64> {
    let mut masks = std::collections::BTreeSet::new();
    for log in 1..=bits.trailing_zeros() {
        let length = 1 << log;
        for ones in 1..length {
            for first in 0..length {
                let mut v = 0u64;
                for bit in 0..bits {
                    if (bit + length - first) % length < ones {
                        v |= 1 << bit
                    }
                }
                masks.insert(v);
            }
        }
    }
    masks.into_iter().collect()
}
#[test]
fn exhaust_logical_immediates_with_llvm_and_independent_decoder() {
    let mut asm = String::new();
    let mut bytes = Vec::new();
    let mut want = Vec::new();
    let mut rng = SplitMix64::new(0x1001ca1);
    for (width, bits, count, reg) in [(Width::W32, 32, 1302, "w"), (Width::X64, 64, 5334, "x")] {
        let masks = logical_cases(bits);
        assert_eq!(masks.len(), count);
        for (i, v) in masks.into_iter().enumerate() {
            let d = (rng.next_u64() % 31) as u8;
            let n = (rng.next_u64() % 31) as u8;
            let (op, name) = [
                (Logical::And, "and"),
                (Logical::Orr, "orr"),
                (Logical::Eor, "eor"),
                (Logical::Ands, "ands"),
            ][i % 4];
            let word = logical(op, width, d, n, v).unwrap();
            bytes.extend(word.to_le_bytes());
            writeln!(asm, "{name} {reg}{d},{reg}{n},#0x{v:x}").unwrap();
            want.push(Instruction {
                opcode: name,
                operands: vec![
                    r(d, bits as u16),
                    r(n, bits as u16),
                    Operand::Immediate(i128::from(v)),
                ],
            });
        }
        assert!(logical_fields(width, 0).is_err());
        assert!(logical_fields(width, if bits == 32 { 0xffff_ffff } else { u64::MAX }).is_err());
    }
    let assembled = assembler::Assembly::new(AArch64Neon, &asm).object();
    assert_eq!(bytes, assembled);
    verify(AArch64Neon, &bytes, &want).unwrap();
    bytes[0] ^= 1;
    assert!(verify(AArch64Neon, &bytes, &want).is_err());
    assert!(logical_fields(Width::X64, 0x5555_aaaa_ff00_1234).is_err());
    assert!(logical_fields(Width::W32, 1 << 32).is_err());
}
#[test]
fn constants_and_address_limits() {
    let mut rng = SplitMix64::new(0x314159);
    for width in [Width::W32, Width::X64] {
        for i in 0..800 {
            let value = match i % 9 {
                0 => 0,
                1 => 0xffff_0000,
                2 => 0x4000_0000,
                _ => rng.next_u64(),
            };
            let value = if width == Width::W32 {
                u64::from(value as u32)
            } else {
                value
            };
            let d = (i % 31) as u8;
            let bytes: Vec<_> = mov_wide(width, d, value)
                .unwrap()
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect();
            let mut actual = 0u64;
            for (index, dcd) in decode(AArch64Neon, &bytes).unwrap().into_iter().enumerate() {
                assert_eq!(
                    dcd.instruction.opcode,
                    if index == 0 { "movz" } else { "movk" }
                );
                let [reg, Operand::Immediate(imm), Operand::Shift("lsl", shift)] =
                    dcd.instruction.operands.as_slice()
                else {
                    panic!()
                };
                assert_eq!(*reg, r(d, if width == Width::W32 { 32 } else { 64 }));
                actual = (actual & !(0xffff_u64 << shift)) | ((*imm as u64) << shift);
            }
            assert_eq!(actual, value)
        }
    }
    let mut asm = String::new();
    let mut bytes = vec![];
    for (access, src, mul, suffix) in [
        (Access::Byte, "w7", 1, "b"),
        (Access::Half, "w7", 2, "h"),
        (Access::Word, "w7", 4, ""),
        (Access::Double, "x7", 8, ""),
        (Access::Quad, "q7", 16, ""),
    ] {
        for load in [false, true] {
            for offset in [-256, -1, 0, 1, 127, 255, 256, 4095 * mul] {
                let w = load_store(load, access, 7, 29, offset).unwrap();
                let scaled = offset >= 0 && offset % mul == 0;
                let stem = match (load, scaled) {
                    (true, true) => "ldr",
                    (false, true) => "str",
                    (true, false) => "ldur",
                    (false, false) => "stur",
                };
                writeln!(asm, "{stem}{suffix} {src},[x29,#{offset}]").unwrap();
                bytes.extend(w.to_le_bytes());
            }
            assert!(load_store(load, access, 7, 29, -257).is_err());
            assert!(load_store(load, access, 7, 29, 4096 * mul).is_err());
        }
    }
    assert_eq!(bytes, assembler::Assembly::new(AArch64Neon, &asm).object());
    assert!(mov_wide(Width::W32, 0, 1 << 32).is_err());
    assert!(mov_wide(Width::X64, 32, 0).is_err());
}
