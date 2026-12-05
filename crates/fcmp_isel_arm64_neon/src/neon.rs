use crate::{bad, Result};
use fcmp_instr_simd128::Instruction;
use std::fmt::Write;

/// Register convention for this leaf: input vectors v1,v2,v3 in Wasm order,
/// output v0. v4,v5 and x10 are temporaries, with IEEE FPCR in the caller.
pub(crate) fn emit(i: &Instruction, out: &mut String) -> Result<()> {
    let op = i.opcode();
    let binary = match op {
        0x0e => Some("tbl v0.16b, {v1.16b}, v2.16b"),
        0x4d => Some("not v0.16b, v1.16b"),
        0x4e => Some("and v0.16b, v1.16b, v2.16b"),
        0x4f => Some("bic v0.16b, v1.16b, v2.16b"),
        0x50 => Some("orr v0.16b, v1.16b, v2.16b"),
        0x51 => Some("eor v0.16b, v1.16b, v2.16b"),
        0x52 => Some("mov v0.16b, v3.16b\n bsl v0.16b, v1.16b, v2.16b"),
        0x82 => Some("sqrdmulh v0.8h, v1.8h, v2.8h"),
        _ => None,
    };
    if let Some(text) = binary {
        writeln!(out, " {text}").unwrap();
        return Ok(());
    }
    match op {
        0x0d => {
            let fcmp_instr_simd128::Immediate::Shuffle(mask) = i.immediate() else {
                return Err(bad("shuffle mask"));
            };
            constant(out, 3, &mask);
            writeln!(out, " tbl v0.16b, {{v1.16b, v2.16b}}, v3.16b").unwrap();
        }
        0x7c..=0x7f => {
            let inst = if op & 1 == 0 { "saddlp" } else { "uaddlp" };
            let (dest, src) = if op < 0x7e {
                ("8h", "16b")
            } else {
                ("4s", "8h")
            };
            writeln!(out, " {inst} v0.{dest}, v1.{src}").unwrap();
        }
        0x9c..=0x9f | 0xbc..=0xbf | 0xdc..=0xdf => {
            let (dest, lo, hi) = match op >> 5 {
                4 => ("8h", "8b", "16b"),
                5 => ("4s", "4h", "8h"),
                _ => ("2d", "2s", "4s"),
            };
            let base = if op & 2 == 0 { "smull" } else { "umull" };
            let (suffix, src) = if op & 1 == 0 { ("", lo) } else { ("2", hi) };
            writeln!(out, " {base}{suffix} v0.{dest}, v1.{src}, v2.{src}").unwrap();
        }
        0x6e..=0x73 | 0x8e..=0x93 => {
            let lane = if op < 0x80 { "16b" } else { "8h" };
            let inst =
                ["add", "sqadd", "uqadd", "sub", "sqsub", "uqsub"][((op & 31) - 14) as usize];
            writeln!(out, " {inst} v0.{lane}, v1.{lane}, v2.{lane}").unwrap();
        }
        0xe8 | 0xe9 | 0xf4 | 0xf5 => {
            let (lane, canonical, reg) = if op <= 0xe9 {
                ("4s", 0x7fc00000u64, "w10")
            } else {
                ("2d", 0x7ff8000000000000u64, "x10")
            };
            let inst = if op & 1 == 0 { "fmin" } else { "fmax" };
            writeln!(out," {inst} v0.{lane}, v1.{lane}, v2.{lane}\n fcmeq v4.{lane}, v0.{lane}, v0.{lane}\n mov {reg}, #{canonical:#x}\n dup v5.{lane}, {reg}\n bsl v4.16b, v0.16b, v5.16b\n mov v0.16b, v4.16b").unwrap();
        }
        _ => {
            return Err(bad(format!(
                "unsupported NEON instruction {}",
                i.mnemonic()
            )))
        }
    }
    Ok(())
}

pub(crate) fn imm64(out: &mut String, reg: &str, value: u64) {
    writeln!(out, " movz {reg}, #{}", value as u16).unwrap();
    for shift in [16, 32, 48] {
        let chunk = (value >> shift) as u16;
        if chunk != 0 {
            writeln!(out, " movk {reg}, #{chunk}, lsl #{shift}").unwrap()
        }
    }
}
pub(crate) fn constant(out: &mut String, reg: u8, bytes: &[u8; 16]) {
    let lo = u64::from_le_bytes(bytes[..8].try_into().unwrap());
    let hi = u64::from_le_bytes(bytes[8..].try_into().unwrap());
    imm64(out, "x10", lo);
    writeln!(out, " fmov d{reg}, x10").unwrap();
    imm64(out, "x10", hi);
    writeln!(out, " mov v{reg}.d[1], x10").unwrap();
}
