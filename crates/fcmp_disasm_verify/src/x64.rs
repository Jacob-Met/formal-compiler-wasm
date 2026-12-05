use super::*;
const ALU: [&str; 8] = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"];
struct Reader<'a> {
    b: &'a [u8],
    i: usize,
    rex: u8,
    has_rex: bool,
    pp: u8,
    field: Option<Field>,
}
impl Reader<'_> {
    fn byte(&mut self) -> Result<u8> {
        if self.i >= 15 {
            return Err(bad("x86 instruction exceeds 15 bytes"));
        }
        let v = *self
            .b
            .get(self.i)
            .ok_or_else(|| bad("truncated x86 instruction"))?;
        self.i += 1;
        Ok(v)
    }
    fn num(&mut self, n: u8, signed: bool) -> Result<i128> {
        let mut v = 0i128;
        for i in 0..n {
            v |= i128::from(self.byte()?) << (8 * i);
        }
        let shift = 128 - 8 * u32::from(n);
        Ok(if signed { (v << shift) >> shift } else { v })
    }
    fn width(&self) -> u16 {
        if self.rex & 8 != 0 {
            64
        } else if self.pp == 1 {
            16
        } else {
            32
        }
    }
    fn gpr(&self, n: u8, w: u16) -> Register {
        if w == 8 && !self.has_rex && (4..8).contains(&n) {
            reg(Bank::HighByte, n - 4, 8)
        } else {
            gp(n, w)
        }
    }
    fn rm(&mut self, byte: u8, w: u16, vector: bool) -> Result<Operand> {
        let mode = byte >> 6;
        let raw = byte & 7;
        let b = (self.rex & 1) << 3;
        let x = (self.rex & 2) << 2;
        if mode == 3 {
            return Ok(R(if vector {
                vec_reg(raw | b, w, 0)
            } else {
                self.gpr(raw | b, w)
            }));
        }
        let mut index = None;
        let mut scale = 1;
        let mut base = Some(gp(raw | b, 64));
        let mut disp = 0;
        if raw == 4 {
            let sib = self.byte()?;
            let j = (sib >> 3) & 7;
            let r = sib & 7;
            base = Some(gp(r | b, 64));
            if j != 4 || x != 0 {
                index = Some(gp(j | x, 64));
                scale = 1 << (sib >> 6);
            }
            if mode == 0 && r == 5 {
                base = None;
                disp = self.num(4, true)? as i64;
            }
        } else if mode == 0 && raw == 5 {
            base = Some(reg(Bank::InstructionPointer, 0, 64));
            let at = self.i as u8;
            disp = self.num(4, true)? as i64;
            self.field = Some(Field {
                kind: Fixup::X86Pc32,
                byte_offset: at,
                encoded: disp,
            });
        }
        if mode == 1 {
            disp = self.num(1, true)? as i64;
        }
        if mode == 2 {
            disp = self.num(4, true)? as i64;
        }
        Ok(Operand::Memory(Memory {
            bits: w,
            base,
            index,
            scale,
            displacement: disp,
            mode: AddressMode::Offset,
        }))
    }
    fn rn(&self, m: u8) -> u8 {
        ((m >> 3) & 7) | ((self.rex & 4) << 1)
    }
    fn branch(&mut self, name: &'static str, cc: Option<u8>, n: u8) -> Result<Instruction> {
        let at = self.i as u8;
        let d = self.num(n, true)? as i64;
        if n == 4 {
            self.field = Some(Field {
                kind: Fixup::X86Pc32,
                byte_offset: at,
                encoded: d,
            });
        }
        let mut args = vec![];
        if let Some(c) = cc {
            args.push(Cond(c));
        }
        args.push(Rel(d));
        Ok(op(name, args))
    }
    fn regs(&mut self, name: &'static str, w: u16, to_reg: bool) -> Result<Instruction> {
        let m = self.byte()?;
        let a = R(self.gpr(self.rn(m), w));
        let b = self.rm(m, w, false)?;
        Ok(op(name, if to_reg { vec![a, b] } else { vec![b, a] }))
    }
    fn scalar(&mut self, c: u8) -> Result<Instruction> {
        if self.pp == 2 && c == 0x90 && self.rex == 0 {
            return Ok(op("pause", vec![]));
        }
        if self.pp > 1 && c != 0x0f {
            return Err(bad("unsupported repeat prefix"));
        }
        let w = self.width();
        let size = (w.min(32) / 8) as u8;
        let ext = (self.rex & 1) << 3;
        if c <= 0x3d && c & 7 <= 5 {
            let name = ALU[(c >> 3) as usize];
            let width = if c & 1 == 0 { 8 } else { w };
            if c & 7 <= 3 {
                return self.regs(name, width, c & 2 != 0);
            }
            return Ok(op(
                name,
                vec![
                    R(self.gpr(0, width)),
                    I(self.num(if width == 8 { 1 } else { size }, width == 64)?),
                ],
            ));
        }
        match c {
            0x0f => self.escape(),
            0x50..=0x5f => Ok(op(
                if c & 8 == 0 { "push" } else { "pop" },
                vec![R(gp((c & 7) | ext, if self.pp == 1 { 16 } else { 64 }))],
            )),
            0x63 if w == 64 => {
                let m = self.byte()?;
                Ok(op(
                    "movsxd",
                    vec![R(gp(self.rn(m), 64)), self.rm(m, 32, false)?],
                ))
            }
            0x68 | 0x6a => Ok(op(
                "push",
                vec![I(self.num(if c == 0x6a { 1 } else { size }, true)?)],
            )),
            0x69 | 0x6b => {
                let m = self.byte()?;
                Ok(op(
                    "imul",
                    vec![
                        R(gp(self.rn(m), w)),
                        self.rm(m, w, false)?,
                        I(self.num(if c == 0x6b { 1 } else { size }, true)?),
                    ],
                ))
            }
            0x70..=0x7f => self.branch("jcc", Some(c & 15), 1),
            0x80 | 0x81 | 0x83 => {
                let m = self.byte()?;
                let g = (m >> 3) & 7;
                let width = if c == 0x80 { 8 } else { w };
                Ok(op(
                    ALU[g as usize],
                    vec![
                        self.rm(m, width, false)?,
                        I(self.num(if c == 0x81 { size } else { 1 }, c == 0x83 || w == 64)?),
                    ],
                ))
            }
            0x84..=0x8b => self.regs(
                match c & 0xfe {
                    0x84 => "test",
                    0x86 => "xchg",
                    _ => "mov",
                },
                if c & 1 == 0 { 8 } else { w },
                c & 0xfe == 0x8a,
            ),
            0x8d => {
                let m = self.byte()?;
                if m >> 6 == 3 {
                    return Err(bad("LEA needs a memory operand"));
                }
                Ok(op("lea", vec![R(gp(self.rn(m), w)), self.rm(m, w, false)?]))
            }
            0x90 if ext == 0 => Ok(op("nop", vec![])),
            0x99 => Ok(op(
                match w {
                    64 => "cqo",
                    32 => "cdq",
                    _ => "cwd",
                },
                vec![],
            )),
            0xa8 | 0xa9 => {
                let width = if c == 0xa8 { 8 } else { w };
                Ok(op(
                    "test",
                    vec![
                        R(self.gpr(0, width)),
                        I(self.num(if c == 0xa8 { 1 } else { size }, w == 64)?),
                    ],
                ))
            }
            0xb0..=0xbf => {
                let width = if c < 0xb8 { 8 } else { w };
                Ok(op(
                    "mov",
                    vec![
                        R(self.gpr((c & 7) | ext, width)),
                        I(self.num((width / 8) as u8, false)?),
                    ],
                ))
            }
            0xc0 | 0xc1 | 0xd0..=0xd3 => {
                let m = self.byte()?;
                let g = (m >> 3) & 7;
                let width = if c & 1 == 0 { 8 } else { w };
                let dst = self.rm(m, width, false)?;
                let count = match c {
                    0xc0 | 0xc1 => I(self.num(1, false)?),
                    0xd0 | 0xd1 => I(1),
                    _ => R(gp(1, 8)),
                };
                Ok(op(
                    ["rol", "ror", "rcl", "rcr", "shl", "shr", "shl", "sar"][g as usize],
                    vec![dst, count],
                ))
            }
            0xc2 => Ok(op("ret", vec![I(self.num(2, false)?)])),
            0xc3 => Ok(op("ret", vec![])),
            0xc9 => Ok(op("leave", vec![])),
            0xc6 | 0xc7 => {
                let m = self.byte()?;
                if (m >> 3) & 7 != 0 {
                    return Err(bad("bad mov extension"));
                }
                Ok(op(
                    "mov",
                    vec![
                        self.rm(m, if c == 0xc6 { 8 } else { w }, false)?,
                        I(self.num(if c == 0xc6 { 1 } else { size }, c == 0xc7 && w == 64)?),
                    ],
                ))
            }
            0xe8 | 0xe9 | 0xeb => self.branch(
                if c == 0xe8 { "call" } else { "jmp" },
                None,
                if c == 0xeb { 1 } else { 4 },
            ),
            0xf6 | 0xf7 => {
                let m = self.byte()?;
                let g = (m >> 3) & 7;
                let width = if c == 0xf6 { 8 } else { w };
                let mut args = vec![self.rm(m, width, false)?];
                if g == 1 {
                    return Err(bad("reserved unary group"));
                }
                if g == 0 {
                    args.push(I(self.num(if c == 0xf6 { 1 } else { size }, width == 64)?));
                }
                Ok(op(
                    ["test", "", "not", "neg", "mul", "imul", "div", "idiv"][g as usize],
                    args,
                ))
            }
            0xfe | 0xff => {
                let m = self.byte()?;
                let g = (m >> 3) & 7;
                let name = match g {
                    0 => "inc",
                    1 => "dec",
                    2 if c == 0xff => "call",
                    4 if c == 0xff => "jmp",
                    6 if c == 0xff => "push",
                    _ => return Err(bad("unsupported FF group")),
                };
                Ok(op(
                    name,
                    vec![self.rm(
                        m,
                        if c == 0xfe {
                            8
                        } else if g >= 2 {
                            64
                        } else {
                            w
                        },
                        false,
                    )?],
                ))
            }
            _ => Err(bad("unsupported x86 opcode")),
        }
    }
    fn escape(&mut self) -> Result<Instruction> {
        let c = self.byte()?;
        let w = self.width();
        match c {
            0x38 => {
                let next = self.byte()?;
                self.vector(2, next, None)
            }
            0x0b => Ok(op("ud2", vec![])),
            0x1f => {
                let m = self.byte()?;
                if (m >> 3) & 7 != 0 {
                    return Err(bad("unsupported NOP extension"));
                }
                Ok(op("nop", vec![self.rm(m, w, false)?]))
            }
            0x40..=0x4f => {
                let m = self.byte()?;
                Ok(op(
                    "cmovcc",
                    vec![Cond(c & 15), R(gp(self.rn(m), w)), self.rm(m, w, false)?],
                ))
            }
            0x80..=0x8f => self.branch("jcc", Some(c & 15), 4),
            0x90..=0x9f => {
                let m = self.byte()?;
                Ok(op("setcc", vec![Cond(c & 15), self.rm(m, 8, false)?]))
            }
            0xaf => self.regs("imul", w, true),
            0xb6 | 0xb7 | 0xbe | 0xbf => {
                let m = self.byte()?;
                Ok(op(
                    if c & 8 != 0 { "movsx" } else { "movzx" },
                    vec![
                        R(gp(self.rn(m), w)),
                        self.rm(m, if c & 1 == 0 { 8 } else { 16 }, false)?,
                    ],
                ))
            }
            0xb8 if self.pp == 2 => self.regs("popcnt", w, true),
            0xbc | 0xbd => self.regs(
                match (c, self.pp) {
                    (0xbc, 2) => "tzcnt",
                    (0xbd, 2) => "lzcnt",
                    (0xbc, _) => "bsf",
                    _ => "bsr",
                },
                w,
                true,
            ),
            0xae => {
                let m = self.byte()?;
                let g = (m >> 3) & 7;
                if m >> 6 == 3 || !(g == 2 || g == 3) {
                    return Err(bad("unsupported MXCSR form"));
                }
                Ok(op(
                    if g == 2 { "ldmxcsr" } else { "stmxcsr" },
                    vec![self.rm(m, 32, false)?],
                ))
            }
            _ => self.vector(1, c, None),
        }
    }
    fn vector(&mut self, map: u8, c: u8, v: Option<(u8, u16)>) -> Result<Instruction> {
        let (src, w) = v.unwrap_or((0, 128));
        let m = self.byte()?;
        if v.is_none() && map == 1 && matches!(c, 0x10 | 0x11) && matches!(self.pp, 2 | 3) {
            let bits = if self.pp == 2 { 32 } else { 64 };
            let a = R(vec_reg(self.rn(m), 128, 0));
            let b = self.rm(m, if m >> 6 == 3 { 128 } else { bits }, true)?;
            return Ok(op(
                if bits == 32 { "movss" } else { "movsd" },
                if c == 0x11 { vec![b, a] } else { vec![a, b] },
            ));
        }
        let forms: &[(u8, u8, u8, &str, &str)] = &[
            (1, 0x54, 0, "andps", "vandps"),
            (1, 0x55, 0, "andnps", "vandnps"),
            (1, 0x56, 0, "orps", "vorps"),
            (1, 0x57, 0, "xorps", "vxorps"),
            (1, 0x5d, 0, "minps", "vminps"),
            (1, 0x5f, 0, "maxps", "vmaxps"),
            (1, 0xc2, 0, "cmpps", "vcmpps"),
            (1, 0xdb, 1, "pand", "vpand"),
            (1, 0xeb, 1, "por", "vpor"),
            (1, 0xef, 1, "pxor", "vpxor"),
            (1, 0x64, 1, "pcmpgtb", "vpcmpgtb"),
            (1, 0xf5, 1, "pmaddwd", "vpmaddwd"),
            (2, 0, 1, "pshufb", "vpshufb"),
        ];
        if let Some(&(_, _, _, legacy, avx)) =
            forms.iter().find(|f| (f.0, f.1, f.2) == (map, c, self.pp))
        {
            let mut ops = vec![R(vec_reg(self.rn(m), w, 0))];
            if v.is_some() {
                ops.push(R(vec_reg(src, w, 0)));
            }
            ops.push(self.rm(m, w, true)?);
            if map == 1 && c == 0xc2 {
                ops.push(I(self.num(1, false)?));
            }
            return Ok(op(if v.is_some() { avx } else { legacy }, ops));
        }
        let name = match (map, c, self.pp, v.is_some()) {
            (1, 0x6f | 0x7f, 1, false) => "movdqa",
            (1, 0x6f | 0x7f, 2, false) => "movdqu",
            (1, 0x6f | 0x7f, 1, true) => "vmovdqa",
            (1, 0x6f | 0x7f, 2, true) => "vmovdqu",
            (1, 0x28 | 0x29, 0, false) => "movaps",
            (1, 0x28 | 0x29, 0, true) => "vmovaps",
            (1, 0x10 | 0x11, 0, false) => "movups",
            (1, 0x10 | 0x11, 0, true) => "vmovups",
            _ => return Err(bad("unsupported vector encoding")),
        };
        if v.is_some() && src != 0 {
            return Err(bad("reserved VEX.vvvv"));
        }
        let a = R(vec_reg(self.rn(m), w, 0));
        let b = self.rm(m, w, true)?;
        Ok(op(
            name,
            if matches!(c, 0x7f | 0x29 | 0x11) {
                vec![b, a]
            } else {
                vec![a, b]
            },
        ))
    }
    fn vex(&mut self, lead: u8) -> Result<Instruction> {
        if self.pp != 0 || self.has_rex {
            return Err(bad("legacy prefix before VEX"));
        }
        self.has_rex = true;
        let first = self.byte()?;
        let (map, last) = if lead == 0xc5 {
            self.rex = (!first >> 5) & 4;
            (1, first)
        } else {
            self.rex = (!first >> 5) & 7;
            let last = self.byte()?;
            self.rex |= (last >> 4) & 8;
            (first & 31, last)
        };
        let v = (!last >> 3) & 15;
        let width = if last & 4 == 0 { 128 } else { 256 };
        self.pp = last & 3;
        let c = self.byte()?;
        if map == 1 && c == 0x77 && self.pp == 0 && v == 0 {
            return Ok(op(
                if width == 128 {
                    "vzeroupper"
                } else {
                    "vzeroall"
                },
                vec![],
            ));
        }
        if map == 2 && matches!(c, 0xf2 | 0xf5 | 0xf6 | 0xf7) || map == 3 && c == 0xf0 {
            if width != 128 {
                return Err(bad("invalid BMI vector length"));
            }
            let w = if self.rex & 8 == 0 { 32 } else { 64 };
            let m = self.byte()?;
            let d = R(gp(self.rn(m), w));
            let a = R(gp(v, w));
            let b = self.rm(m, w, false)?;
            let (name, args) = match (c, self.pp) {
                (0xf2, 0) => ("andn", vec![d, a, b]),
                (0xf5, 0) => ("bzhi", vec![d, b, a]),
                (0xf5, 2) => ("pext", vec![d, a, b]),
                (0xf5, 3) => ("pdep", vec![d, a, b]),
                (0xf6, 3) => ("mulx", vec![d, a, b]),
                (0xf7, p) => (["bextr", "shlx", "sarx", "shrx"][p as usize], vec![d, b, a]),
                (0xf0, 3) if v == 0 => ("rorx", vec![d, b, I(self.num(1, false)?)]),
                _ => return Err(bad("invalid BMI form")),
            };
            return Ok(op(name, args));
        }
        self.vector(map, c, Some((v, width)))
    }
}
pub(super) fn one(bytes: &[u8]) -> Result<(Instruction, u8, Option<Field>)> {
    let mut r = Reader {
        b: bytes,
        i: 0,
        rex: 0,
        has_rex: false,
        pp: 0,
        field: None,
    };
    let c = loop {
        let c = r.byte()?;
        match c {
            0x66 | 0xf2 | 0xf3 if !r.has_rex && r.pp == 0 => {
                r.pp = match c {
                    0x66 => 1,
                    0xf3 => 2,
                    _ => 3,
                }
            }
            0x40..=0x4f if !r.has_rex => {
                r.rex = c & 15;
                r.has_rex = true;
            }
            _ => break c,
        }
    };
    let i = if c == 0xc4 || c == 0xc5 {
        r.vex(c)?
    } else {
        r.scalar(c)?
    };
    Ok((i, r.i as u8, r.field))
}
