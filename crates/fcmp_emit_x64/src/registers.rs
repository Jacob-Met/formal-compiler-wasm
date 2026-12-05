use super::{bad, Result};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reg(pub(crate) u8);
impl Reg {
    pub fn new(n: u8) -> Result<Self> {
        if n < 16 {
            Ok(Self(n))
        } else {
            Err(bad("physical register out of range"))
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Selected {
    Nop,
    Ret,
    MovImm64(Reg, u64),
    Add64 {
        dst: Reg,
        src: Reg,
    },
    Test64 {
        lhs: Reg,
        rhs: Reg,
    },
    Load64 {
        dst: Reg,
        base: Reg,
        displacement: i32,
    },
    Store64 {
        src: Reg,
        base: Reg,
        displacement: i32,
    },
    /// Legacy destructive PADDD.
    Paddd {
        dst: Reg,
        src: Reg,
    },
    /// VEX.128.66.0F.WIG FE /r.
    Vpaddd {
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// BMI1 VEX.NDS.LZ.0F38.W1 F2 /r.
    Andn64 {
        dst: Reg,
        inverted: Reg,
        mask: Reg,
    },
}
fn rex(w: bool, reg: Reg, rm: Reg) -> u8 {
    0x40 | (u8::from(w) << 3) | ((reg.0 >> 3) << 2) | (rm.0 >> 3)
}
fn modrm(mode: u8, reg: Reg, rm: Reg) -> u8 {
    (mode << 6) | ((reg.0 & 7) << 3) | (rm.0 & 7)
}
fn memory(op: u8, reg: Reg, base: Reg, disp: i32) -> Vec<u8> {
    let mode = if disp == 0 && base.0 & 7 != 5 {
        0
    } else if i8::try_from(disp).is_ok() {
        1
    } else {
        2
    };
    let mut b = vec![rex(true, reg, base), op, modrm(mode, reg, base)];
    if base.0 & 7 == 4 {
        b.push(0x24);
    }
    match mode {
        1 => b.push(disp as u8),
        2 => b.extend(disp.to_le_bytes()),
        _ => {}
    }
    b
}
fn vex(map: u8, wpp: u8, op: u8, dst: Reg, src: Reg, rm: Reg) -> Vec<u8> {
    let r = ((!dst.0 >> 3) & 1) << 7;
    let b = ((!rm.0 >> 3) & 1) << 5;
    let v = (!src.0 & 15) << 3;
    vec![0xc4, r | 0x40 | b | map, wpp | v, op, modrm(3, dst, rm)]
}
impl Selected {
    pub(crate) fn bytes(self) -> Vec<u8> {
        match self {
            Self::Nop => vec![0x90],
            Self::Ret => vec![0xc3],
            Self::MovImm64(dst, value) => {
                let mut b = vec![rex(true, Reg(0), dst), 0xb8 | (dst.0 & 7)];
                b.extend(value.to_le_bytes());
                b
            }
            Self::Add64 { dst, src } => vec![rex(true, src, dst), 0x01, modrm(3, src, dst)],
            Self::Test64 { lhs, rhs } => vec![rex(true, rhs, lhs), 0x85, modrm(3, rhs, lhs)],
            Self::Load64 {
                dst,
                base,
                displacement,
            } => memory(0x8b, dst, base, displacement),
            Self::Store64 {
                src,
                base,
                displacement,
            } => memory(0x89, src, base, displacement),
            Self::Paddd { dst, src } => {
                let mut b = vec![0x66];
                let prefix = rex(false, dst, src);
                if prefix != 0x40 {
                    b.push(prefix);
                }
                b.extend([0x0f, 0xfe, modrm(3, dst, src)]);
                b
            }
            Self::Vpaddd { dst, left, right } => vex(1, 1, 0xfe, dst, left, right),
            Self::Andn64 {
                dst,
                inverted,
                mask,
            } => vex(2, 0x80, 0xf2, dst, inverted, mask),
        }
    }
}
