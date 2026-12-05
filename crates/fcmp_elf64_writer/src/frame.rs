use crate::{bad, put32, Relocation, Result, TargetIsa, Unwind, UnwindOp};

fn uleb(bytes: &mut Vec<u8>, mut n: u64) {
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        bytes.push(if n == 0 { b } else { b | 128 });
        if n == 0 {
            break;
        }
    }
}
fn finish(buf: &mut Vec<u8>, start: usize) -> Result<()> {
    while buf.len() % 8 != 0 {
        buf.push(0);
    } // DW_CFA_nop padding belongs to this record.
    let len = u32::try_from(buf.len() - start - 4).map_err(|_| bad("CFI record overflow"))?;
    buf[start..start + 4].copy_from_slice(&len.to_le_bytes());
    Ok(())
}
pub(crate) fn cie(isa: TargetIsa) -> Result<Vec<u8>> {
    let mut b = vec![0; 8]; // DWARF32 length, .eh_frame CIE id=0.
    b.extend_from_slice(b"\x01zR\0");
    let (sp, ra, saved): (_, _, &[u8]) = match isa {
        TargetIsa::X86_64Avx2 => (7, 16, &[3, 6, 12, 13, 14, 15]),
        TargetIsa::AArch64Neon => (31, 30, &[19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]),
    };
    b.extend_from_slice(&[1, 0x78, ra, 1, 0x1b]); // code factor 1, data factor -8, pcrel|sdata4.
    b.extend_from_slice(&[12, sp, if isa == TargetIsa::X86_64Avx2 { 8 } else { 0 }]);
    if isa == TargetIsa::X86_64Avx2 {
        b.extend_from_slice(&[0x80 | ra, 1]);
    }
    for reg in saved {
        b.extend_from_slice(&[8, *reg]);
    }
    finish(&mut b, 0)?;
    Ok(b)
}
fn advance(out: &mut Vec<u8>, delta: u32) {
    match delta {
        0 => (),
        1..=63 => out.push(0x40 | delta as u8),
        64..=255 => out.extend_from_slice(&[2, delta as u8]),
        256..=65535 => {
            out.push(3);
            out.extend_from_slice(&(delta as u16).to_le_bytes());
        }
        _ => {
            out.push(4);
            put32(out, delta);
        }
    }
}
pub(crate) fn fde(
    out: &mut Vec<u8>,
    isa: TargetIsa,
    size: u32,
    ops: &[Unwind],
    symbol: u32,
) -> Result<Relocation> {
    let start = out.len();
    put32(out, 0);
    put32(
        out,
        u32::try_from(start + 4).map_err(|_| bad("CIE pointer overflow"))?,
    );
    let field = out.len() as u64;
    put32(out, 0);
    put32(out, size);
    out.push(0); // z-augmentation has no per-FDE data.
    let mut pc = 0;
    let cfa_max = if isa == TargetIsa::X86_64Avx2 { 15 } else { 31 };
    let valid_register = |r: u8| match isa {
        TargetIsa::X86_64Avx2 => r <= 32,
        TargetIsa::AArch64Neon => r <= 31 || (64..=95).contains(&r),
    };
    let register_opcode = |out: &mut Vec<u8>, r: u8, compact: u8, extended: u8| {
        if r < 64 {
            out.push(compact | r);
        } else {
            out.push(extended);
            uleb(out, r.into());
        }
    };
    for row in ops {
        if row.pc < pc || row.pc >= size || (isa == TargetIsa::AArch64Neon && row.pc % 4 != 0) {
            return Err(bad("CFI row outside function or out of order"));
        }
        advance(out, row.pc - pc);
        pc = row.pc;
        match row.op {
            UnwindOp::Cfa { reg, offset } if reg <= cfa_max => {
                out.extend_from_slice(&[12, reg]);
                uleb(out, offset.into());
            }
            UnwindOp::Saved { reg, cfa_bytes }
                if valid_register(reg) && cfa_bytes <= 0 && cfa_bytes % 8 == 0 =>
            {
                register_opcode(out, reg, 0x80, 5);
                uleb(out, u64::from(cfa_bytes.unsigned_abs() / 8));
            }
            UnwindOp::Restore { reg } if valid_register(reg) => register_opcode(out, reg, 0xc0, 6),
            UnwindOp::SameValue { reg } if valid_register(reg) => {
                out.push(8);
                uleb(out, reg.into());
            }
            _ => return Err(bad("invalid CFI register or saved-register offset")),
        }
    }
    finish(out, start)?;
    let kind = if isa == TargetIsa::X86_64Avx2 { 2 } else { 261 };
    Ok(Relocation {
        offset: field,
        symbol,
        kind,
        addend: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn location_increments_and_extended_registers_encode_without_truncation() {
        let mut got = Vec::new();
        for delta in [0, 1, 63, 64, 255, 256, 65535, 65536] {
            advance(&mut got, delta);
        }
        assert_eq!(
            got,
            [0x41, 0x7f, 2, 64, 2, 255, 3, 0, 1, 3, 255, 255, 4, 0, 0, 1, 0]
        );
        let mut out = cie(TargetIsa::AArch64Neon).unwrap();
        let start = out.len();
        let fix = fde(
            &mut out,
            TargetIsa::AArch64Neon,
            12,
            &[
                Unwind {
                    pc: 4,
                    op: UnwindOp::Saved {
                        reg: 72,
                        cfa_bytes: -16,
                    },
                },
                Unwind {
                    pc: 8,
                    op: UnwindOp::Restore { reg: 72 },
                },
            ],
            4,
        )
        .unwrap();
        assert_eq!(fix.offset, start as u64 + 8);
        assert_eq!(&out[start + 17..start + 24], &[0x44, 5, 72, 2, 0x44, 6, 72]);
    }
}
