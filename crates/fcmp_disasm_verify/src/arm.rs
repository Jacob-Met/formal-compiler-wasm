use super::neon::SIMD;
use super::*;
type Answer = Result<(Instruction, Option<Field>)>;
fn sx(v: u32, bits: u32) -> i64 {
    ((i64::from(v) << (64 - bits)) as i64) >> (64 - bits)
}
fn g(n: u8, w: u16, sp: bool) -> Register {
    if n == 31 {
        reg(if sp { Bank::StackPointer } else { Bank::Zero }, 31, w)
    } else {
        gp(n, w)
    }
}
fn done(s: &'static str, args: Vec<Operand>) -> Answer {
    Ok((op(s, args), None))
}
fn field(s: &'static str, args: Vec<Operand>, kind: Fixup, encoded: i64) -> Answer {
    Ok((
        op(s, args),
        Some(Field {
            kind,
            byte_offset: 0,
            encoded,
        }),
    ))
}
fn mask(width: u32) -> u64 {
    u64::MAX >> (64 - width)
}
// ARM DecodeBitMasks: rotate a run of ones inside the smallest element, then repeat it.
fn bitmask(n: u32, r: u32, s: u32, width: u16) -> Result<u64> {
    let ns = (n << 6) | (!s & 63);
    if ns < 2 {
        return Err(bad("reserved logical immediate"));
    }
    let len = 31 - ns.leading_zeros();
    let elem = 1 << len;
    let ones = (s & (elem - 1)) + 1;
    if ones == elem || elem > u32::from(width) {
        return Err(bad("invalid logical element"));
    }
    let rot = r & (elem - 1);
    let x = mask(ones);
    let v = if rot == 0 {
        x
    } else {
        (x >> rot) | (x << (elem - rot))
    } & mask(elem);
    let mut result = 0;
    for pos in (0..u32::from(width)).step_by(elem as usize) {
        result |= v << pos;
    }
    Ok(result)
}
fn memory(w: u32) -> Option<Answer> {
    let rt = (w & 31) as u8;
    let rn = ((w >> 5) & 31) as u8;
    let size = (w >> 30) & 3;
    let base = Some(g(rn, 64, true));
    let simd = w & (1 << 26) != 0;
    if w & 0x3a000000 == 0x28000000 {
        let opc = w >> 30;
        let width = if simd {
            match opc {
                0 => 32,
                1 => 64,
                2 => 128,
                _ => return Some(Err(bad("reserved pair width"))),
            }
        } else {
            match opc {
                0 => 32,
                2 => 64,
                _ => return Some(Err(bad("unsupported pair width"))),
            }
        };
        let mode = match (w >> 23) & 3 {
            1 => AddressMode::PostIndex,
            2 => AddressMode::Offset,
            3 => AddressMode::PreIndex,
            _ => return Some(Err(bad("unsupported non-temporal pair"))),
        };
        let mem = Memory {
            bits: width,
            base,
            index: None,
            scale: 1,
            displacement: sx((w >> 15) & 127, 7) * i64::from(width / 8),
            mode,
        };
        let v = |r| {
            R(if simd {
                vec_reg(r, width, 0)
            } else {
                g(r, width, false)
            })
        };
        return Some(done(
            if w & (1 << 22) != 0 { "ldp" } else { "stp" },
            vec![v(rt), v(((w >> 10) & 31) as u8), Operand::Memory(mem)],
        ));
    }
    let class = w & 0x3b000000;
    if class != 0x39000000 && class != 0x38000000 {
        return None;
    }
    let opc = (w >> 22) & 3;
    let width = if simd && opc >= 2 {
        if size != 0 {
            return Some(Err(bad("reserved vector load width")));
        }
        128
    } else {
        8 << size
    };
    let signed = !simd && opc >= 2;
    if signed && (size == 3 || size == 2 && opc == 3) {
        return Some(Err(bad("unsupported prefetch or signed load")));
    }
    let load = opc != 0 && (!simd || opc & 1 != 0);
    let rtwidth = if signed {
        if opc == 2 {
            64
        } else {
            32
        }
    } else {
        width.max(32)
    };
    let dst = R(if simd {
        vec_reg(rt, width, 0)
    } else {
        g(rt, rtwidth, false)
    });
    let mut mem = Memory {
        bits: width,
        base,
        index: None,
        scale: 1,
        displacement: 0,
        mode: AddressMode::Offset,
    };
    let unscaled = class == 0x38000000 && w & (1 << 21) == 0 && (w >> 10) & 3 == 0;
    let name = match (load, signed, width, unscaled, simd) {
        (true, true, 8, true, _) => "ldursb",
        (true, true, 16, true, _) => "ldursh",
        (true, true, 32, true, _) => "ldursw",
        (true, true, 8, false, _) => "ldrsb",
        (true, true, 16, false, _) => "ldrsh",
        (true, true, 32, false, _) => "ldrsw",
        (true, false, 8, true, false) => "ldurb",
        (false, false, 8, true, false) => "sturb",
        (true, false, 16, true, false) => "ldurh",
        (false, false, 16, true, false) => "sturh",
        (true, false, 8, false, false) => "ldrb",
        (false, false, 8, false, false) => "strb",
        (true, false, 16, false, false) => "ldrh",
        (false, false, 16, false, false) => "strh",
        (true, _, _, true, _) => "ldur",
        (false, _, _, true, _) => "stur",
        (true, _, _, false, _) => "ldr",
        _ => "str",
    };
    let mut modifier = None;
    if class == 0x39000000 {
        let disp = i64::from((w >> 10) & 4095) * i64::from(width / 8);
        mem.displacement = disp;
        return Some(field(
            name,
            vec![dst, Operand::Memory(mem)],
            Fixup::ArmLoadStoreLo12((width / 8) as u8),
            disp,
        ));
    }
    if w & (1 << 21) != 0 {
        if (w >> 10) & 3 != 2 {
            return Some(Err(bad("reserved register-offset load")));
        }
        let ext = (w >> 13) & 7;
        let (iw, kind) = match ext {
            2 => (32, "uxtw"),
            3 => (64, "lsl"),
            6 => (32, "sxtw"),
            7 => (64, "sxtx"),
            _ => return Some(Err(bad("invalid address extension"))),
        };
        mem.index = Some(g(((w >> 16) & 31) as u8, iw, false));
        let shift = if w & (1 << 12) != 0 {
            (width / 8).trailing_zeros() as u8
        } else {
            0
        };
        mem.scale = 1 << shift;
        modifier = Some(Operand::Shift(kind, shift));
    } else {
        mem.displacement = sx((w >> 12) & 511, 9);
        mem.mode = match (w >> 10) & 3 {
            0 => AddressMode::Offset,
            1 => AddressMode::PostIndex,
            3 => AddressMode::PreIndex,
            _ => return Some(Err(bad("unsupported unprivileged load"))),
        };
    }
    let mut operands = vec![dst, Operand::Memory(mem)];
    if let Some(m) = modifier {
        operands.push(m);
    }
    Some(done(name, operands))
}
pub(super) fn one(w: u32) -> Answer {
    let width = if w >> 31 == 0 { 32 } else { 64 };
    let d = (w & 31) as u8;
    let n = ((w >> 5) & 31) as u8;
    let m = ((w >> 16) & 31) as u8;
    let rd = R(g(d, width, false));
    let rn = R(g(n, width, false));
    let rm = R(g(m, width, false));
    if w & 0x7c000000 == 0x14000000 {
        let off = sx(w & 0x03ffffff, 26) * 4;
        let (name, kind) = if w >> 31 == 0 {
            ("b", Fixup::ArmJump26)
        } else {
            ("bl", Fixup::ArmCall26)
        };
        return field(name, vec![Rel(off)], kind, off);
    }
    if w & 0xff000010 == 0x54000000 {
        let off = sx((w >> 5) & 0x7ffff, 19) * 4;
        return field(
            "b.cond",
            vec![Cond((w & 15) as u8), Rel(off)],
            Fixup::ArmCond19,
            off,
        );
    }
    if w & 0x7e000000 == 0x34000000 {
        let off = sx((w >> 5) & 0x7ffff, 19) * 4;
        return field(
            if w & (1 << 24) == 0 { "cbz" } else { "cbnz" },
            vec![rd, Rel(off)],
            Fixup::ArmCond19,
            off,
        );
    }
    if w & 0x7e000000 == 0x36000000 {
        let bit = ((w >> 26) & 32) | ((w >> 19) & 31);
        return done(
            if w & (1 << 24) == 0 { "tbz" } else { "tbnz" },
            vec![rd, I(bit.into()), Rel(sx((w >> 5) & 0x3fff, 14) * 4)],
        );
    }
    if w & 0xfffffc1f == 0xd61f0000 || w & 0xfffffc1f == 0xd63f0000 || w & 0xfffffc1f == 0xd65f0000
    {
        return done(
            match (w >> 21) & 3 {
                0 => "br",
                1 => "blr",
                _ => "ret",
            },
            vec![R(g(n, 64, false))],
        );
    }
    if w & 0x1f000000 == 0x10000000 {
        let val = sx((((w >> 5) & 0x7ffff) << 2) | ((w >> 29) & 3), 21);
        let dst = R(g(d, 64, false));
        return if w >> 31 != 0 {
            field(
                "adrp",
                vec![dst, Rel(val * 4096)],
                Fixup::ArmPage21,
                val * 4096,
            )
        } else {
            done("adr", vec![dst, Rel(val)])
        };
    }
    if w & 0x3b000000 == 0x18000000 {
        let opc = w >> 30;
        let width = if w & (1 << 26) != 0 {
            match opc {
                0 => 32,
                1 => 64,
                2 => 128,
                _ => return Err(bad("bad literal width")),
            }
        } else if opc == 0 {
            32
        } else if opc <= 2 {
            64
        } else {
            return Err(bad("unsupported prefetch"));
        };
        let dst = R(if w & (1 << 26) != 0 {
            vec_reg(d, width, 0)
        } else {
            g(d, width, false)
        });
        return done(
            if opc == 2 && w & (1 << 26) == 0 {
                "ldrsw"
            } else {
                "ldr"
            },
            vec![dst, Rel(sx((w >> 5) & 0x7ffff, 19) * 4)],
        );
    }
    if let Some(a) = memory(w) {
        return a;
    }
    if w & 0x1f800000 == 0x11000000 {
        let flags = w & (1 << 29) != 0;
        let sub = w & (1 << 30) != 0;
        let name = match (sub, flags) {
            (false, false) => "add",
            (false, true) => "adds",
            (true, false) => "sub",
            _ => "subs",
        };
        let imm = i128::from((w >> 10) & 4095);
        let shift = ((w >> 22) & 1) * 12;
        let args = vec![
            R(g(d, width, !flags)),
            R(g(n, width, true)),
            I(imm),
            Operand::Shift("lsl", shift as u8),
        ];
        return if !flags && !sub && shift == 0 {
            field(name, args, Fixup::ArmAddLo12, imm as i64)
        } else {
            done(name, args)
        };
    }
    if w & 0x1f800000 == 0x12000000 {
        let name = ["and", "orr", "eor", "ands"][((w >> 29) & 3) as usize];
        let val = bitmask((w >> 22) & 1, (w >> 16) & 63, (w >> 10) & 63, width)?;
        return done(
            name,
            vec![R(g(d, width, name != "ands")), rn, I(val.into())],
        );
    }
    if w & 0x1f800000 == 0x12800000 {
        let hw = (w >> 21) & 3;
        if hw * 16 >= u32::from(width) {
            return Err(bad("invalid wide immediate shift"));
        }
        let name = match (w >> 29) & 3 {
            0 => "movn",
            2 => "movz",
            3 => "movk",
            _ => return Err(bad("reserved wide immediate")),
        };
        return done(
            name,
            vec![
                rd,
                I(((w >> 5) & 65535).into()),
                Operand::Shift("lsl", (hw * 16) as u8),
            ],
        );
    }
    if w & 0x1f800000 == 0x13000000 {
        let r = (w >> 16) & 63;
        let s = (w >> 10) & 63;
        if r >= u32::from(width) || s >= u32::from(width) || ((w >> 22) & 1) != w >> 31 {
            return Err(bad("reserved bitfield"));
        }
        let name = match (w >> 29) & 3 {
            0 => "sbfm",
            1 => "bfm",
            2 => "ubfm",
            _ => return Err(bad("invalid bitfield opcode")),
        };
        return done(name, vec![rd, rn, I(r.into()), I(s.into())]);
    }
    let class = w & 0x1f000000;
    if class == 0x0b000000 || class == 0x0a000000 {
        let arithmetic = class == 0x0b000000;
        let name = if arithmetic {
            ["add", "adds", "sub", "subs"][((w >> 29) & 3) as usize]
        } else {
            ["and", "bic", "orr", "orn", "eor", "eon", "ands", "bics"]
                [((((w >> 29) & 3) << 1) | ((w >> 21) & 1)) as usize]
        };
        if arithmetic && w & (1 << 21) != 0 {
            let ext = ((w >> 13) & 7) as usize;
            let shift = ((w >> 10) & 7) as u8;
            if shift > 4 || w & (3 << 22) != 0 {
                return Err(bad("bad extended register"));
            }
            let mw = if ext & 3 == 3 { width } else { 32 };
            return done(
                name,
                vec![
                    R(g(d, width, w & (1 << 29) == 0)),
                    R(g(n, width, true)),
                    R(g(m, mw, false)),
                    Operand::Shift(
                        [
                            "uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx",
                        ][ext],
                        shift,
                    ),
                ],
            );
        }
        let shift = (w >> 22) & 3;
        let amt = (w >> 10) & 63;
        if arithmetic && shift == 3 || amt >= u32::from(width) {
            return Err(bad("reserved register shift"));
        }
        return done(
            name,
            vec![
                rd,
                rn,
                rm,
                Operand::Shift(["lsl", "lsr", "asr", "ror"][shift as usize], amt as u8),
            ],
        );
    }
    if w & 0x7fe00000 == 0x1b000000 {
        return done(
            if w & (1 << 15) == 0 { "madd" } else { "msub" },
            vec![rd, rn, rm, R(g(((w >> 10) & 31) as u8, width, false))],
        );
    }
    if w & 0x3fe00800 == 0x1a800000 {
        return done(
            ["csel", "csinc", "csinv", "csneg"][(((w >> 29) & 2) | ((w >> 10) & 1)) as usize],
            vec![rd, rn, rm, Cond(((w >> 12) & 15) as u8)],
        );
    }
    for (base, name) in [
        (0x1ac00800, "udiv"),
        (0x1ac00c00, "sdiv"),
        (0x1ac02000, "lslv"),
        (0x1ac02400, "lsrv"),
        (0x1ac02800, "asrv"),
        (0x1ac02c00, "rorv"),
    ] {
        if w & 0x7fe0fc00 == base {
            return done(name, vec![rd, rn, rm]);
        }
    }
    for (base, name) in [(0x5ac00000, "rbit"), (0x5ac01000, "clz")] {
        if w & 0x7ffffc00 == base {
            return done(name, vec![rd, rn]);
        }
    }
    if w == 0xd503201f {
        return done("nop", vec![]);
    }
    if w & 0xfffff0ff == 0xd50330df {
        return done("isb", vec![I(((w >> 8) & 15).into())]);
    }
    for (base, read, sys) in [
        (0xd53b4400, true, "fpcr"),
        (0xd53b4420, true, "fpsr"),
        (0xd51b4400, false, "fpcr"),
        (0xd51b4420, false, "fpsr"),
    ] {
        if w & !31 == base {
            let r = R(g(d, 64, false));
            let s = Operand::System(sys);
            return done(
                if read { "mrs" } else { "msr" },
                if read { vec![r, s] } else { vec![s, r] },
            );
        }
    }
    for &(fixed, name, dw, de, nw, ne, mw, me) in SIMD {
        let mask = if mw != 0 { 0xffe0fc00 } else { 0xfffffc00 };
        if w & mask == fixed {
            let mut v = vec![R(vec_reg(d, dw, de)), R(vec_reg(n, nw, ne))];
            if mw != 0 {
                v.push(R(vec_reg(m, mw, me)));
            }
            return done(name, v);
        }
    }
    if w & 0xffe09c00 == 0x4e000000 {
        return done(
            "tbl",
            vec![
                R(vec_reg(d, 128, 8)),
                Operand::RegisterList(vec_reg(n, 128, 8), (((w >> 13) & 3) + 1) as u8),
                R(vec_reg(m, 128, 8)),
            ],
        );
    }
    for (fixed, vw, gwidth, to_vec) in [
        (0x9e670000, 64, 64, true),
        (0x1e270000, 32, 32, true),
        (0x9e660000, 64, 64, false),
        (0x1e260000, 32, 32, false),
    ] {
        if w & 0xfffffc00 == fixed {
            return done(
                "fmov",
                if to_vec {
                    vec![R(vec_reg(d, vw, 0)), R(g(n, gwidth, false))]
                } else {
                    vec![R(g(d, gwidth, false)), R(vec_reg(n, vw, 0))]
                },
            );
        }
    }
    if w & 0xfffffc00 == 0x0e31b800 {
        return done("addv", vec![R(vec_reg(d, 8, 0)), R(vec_reg(n, 64, 8))]);
    }
    let fixed = w & 0xbfe0fc00;
    if matches!(fixed, 0x0e001c00 | 0x0e003c00 | 0x0e000c00) {
        let imm = (w >> 16) & 31;
        if imm == 0 {
            return Err(bad("invalid vector lane"));
        }
        let shift = imm.trailing_zeros();
        if shift > 3 {
            return Err(bad("invalid element size"));
        }
        let elem = 8 << shift;
        let lane = (imm >> (shift + 1)) as u8;
        let q = w & (1 << 30) != 0;
        let gw = if elem == 64 { 64 } else { 32 };
        return match fixed {
            0x0e001c00 if q => done(
                "ins",
                vec![
                    Operand::Lane(vec_reg(d, 128, elem), lane),
                    R(g(n, gw, false)),
                ],
            ),
            0x0e003c00 if q == (elem == 64) => done(
                "umov",
                vec![
                    R(g(d, gw, false)),
                    Operand::Lane(vec_reg(n, 128, elem), lane),
                ],
            ),
            0x0e000c00 if lane == 0 && (q || elem != 64) => done(
                "dup",
                vec![
                    R(vec_reg(d, if q { 128 } else { 64 }, elem)),
                    R(g(n, gw, false)),
                ],
            ),
            _ => Err(bad("unsupported lane form")),
        };
    }
    Err(bad("unsupported AArch64 word"))
}
