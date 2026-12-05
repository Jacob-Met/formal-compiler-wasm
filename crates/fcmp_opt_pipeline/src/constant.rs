use fcmp_abi::{ValType, WasmVal as V};
use fcmp_cfg_lifter::{Opcode, Operation};
use fcmp_instr_scalar::{Immediate as I, Instruction};
pub(crate) use fcmp_sccp::Lattice as L;
pub(crate) fn meet(a: L, b: L) -> L {
    match (a, b) {
        (L::Top, x) | (x, L::Top) => x,
        (L::Const(a), L::Const(b)) if a == b => L::Const(a),
        _ => L::Overdefined,
    }
}
pub(crate) fn zero(t: ValType) -> L {
    L::Const(match t {
        ValType::I32 => V::I32(0),
        ValType::I64 => V::I64(0),
        ValType::F32 => V::F32Bits(0),
        ValType::F64 => V::F64Bits(0),
        ValType::V128 => V::V128([0; 16]),
        _ => return L::Overdefined,
    })
}
/// Total immutable operations only; excludes fuel globals, memory, calls and traps.
pub(crate) fn total(op: &Opcode) -> bool {
    match op {
        Opcode::Scalar(i) => {
            i.subopcode.is_none()
                && matches!(i.opcode,
        0x1b|0x1c|0x41..=0x6c|0x71..=0x7e|0x83..=0x8a|0xa7|0xac|0xad|0xc0..=0xc4)
        }
        _ => false,
    }
}
pub(crate) fn literal(op: &Opcode) -> Option<V> {
    match op {
        Opcode::Scalar(i) => match (i.opcode, &i.immediate) {
            (0x41, I::Bits32(x)) => Some(V::I32(*x)),
            (0x42, I::Bits64(x)) => Some(V::I64(*x)),
            (0x43, I::Bits32(x)) => Some(V::F32Bits(*x)),
            (0x44, I::Bits64(x)) => Some(V::F64Bits(*x)),
            _ => None,
        },
        _ => None,
    }
}
pub(crate) fn materialize(v: V) -> Option<Opcode> {
    let (opcode, immediate) = match v {
        V::I32(x) => (0x41, I::Bits32(x)),
        V::I64(x) => (0x42, I::Bits64(x)),
        V::F32Bits(x) => (0x43, I::Bits32(x)),
        V::F64Bits(x) => (0x44, I::Bits64(x)),
        _ => return None,
    };
    Some(Opcode::Scalar(Instruction {
        opcode,
        subopcode: None,
        immediate,
    }))
}
pub(crate) fn evaluate(op: &Operation, values: &[L]) -> L {
    if let Some(v) = literal(&op.opcode) {
        return L::Const(v);
    }
    if !total(&op.opcode) {
        return L::Overdefined;
    }
    let Opcode::Scalar(i) = &op.opcode else {
        return L::Overdefined;
    };
    let a: Vec<L> = op.inputs.iter().map(|&v| values[v]).collect();
    if matches!(i.opcode, 0x1b | 0x1c) && a.len() == 3 {
        return match a[2] {
            L::Const(V::I32(c)) => {
                if c != 0 {
                    a[0]
                } else {
                    a[1]
                }
            }
            L::Top => L::Top,
            _ => meet(a[0], a[1]),
        };
    }
    if a.iter().any(|v| *v == L::Overdefined) {
        return L::Overdefined;
    }
    if a.iter().any(|v| *v == L::Top) {
        return L::Top;
    }
    let a: Vec<V> = a
        .iter()
        .filter_map(|v| if let L::Const(v) = v { Some(*v) } else { None })
        .collect();
    let v = match (i.opcode, a.as_slice()) {
        (0x45, [V::I32(x)]) => V::I32(u32::from(*x == 0)),
        (0x50, [V::I64(x)]) => V::I32(u32::from(*x == 0)),
        (0x67, [V::I32(x)]) => V::I32(x.leading_zeros()),
        (0x68, [V::I32(x)]) => V::I32(x.trailing_zeros()),
        (0x69, [V::I32(x)]) => V::I32(x.count_ones()),
        (0x79, [V::I64(x)]) => V::I64(x.leading_zeros() as u64),
        (0x7a, [V::I64(x)]) => V::I64(x.trailing_zeros() as u64),
        (0x7b, [V::I64(x)]) => V::I64(x.count_ones() as u64),
        (0xa7, [V::I64(x)]) => V::I32(*x as u32),
        (0xac, [V::I32(x)]) => V::I64(*x as i32 as i64 as u64),
        (0xad, [V::I32(x)]) => V::I64(*x as u64),
        (0xc0, [V::I32(x)]) => V::I32(*x as i8 as i32 as u32),
        (0xc1, [V::I32(x)]) => V::I32(*x as i16 as i32 as u32),
        (0xc2, [V::I64(x)]) => V::I64(*x as i8 as i64 as u64),
        (0xc3, [V::I64(x)]) => V::I64(*x as i16 as i64 as u64),
        (0xc4, [V::I64(x)]) => V::I64(*x as i32 as i64 as u64),
        (c, [V::I32(a), V::I32(b)]) => V::I32(match c {
            0x46 => u32::from(a == b),
            0x47 => u32::from(a != b),
            0x48 => u32::from((*a as i32) < (*b as i32)),
            0x49 => u32::from(a < b),
            0x4a => u32::from((*a as i32) > (*b as i32)),
            0x4b => u32::from(a > b),
            0x4c => u32::from((*a as i32) <= (*b as i32)),
            0x4d => u32::from(a <= b),
            0x4e => u32::from((*a as i32) >= (*b as i32)),
            0x4f => u32::from(a >= b),
            0x6a => a.wrapping_add(*b),
            0x6b => a.wrapping_sub(*b),
            0x6c => a.wrapping_mul(*b),
            0x71 => a & b,
            0x72 => a | b,
            0x73 => a ^ b,
            0x74 => a.wrapping_shl(*b),
            0x75 => (*a as i32).wrapping_shr(*b) as u32,
            0x76 => a.wrapping_shr(*b),
            0x77 => a.rotate_left(*b),
            0x78 => a.rotate_right(*b),
            _ => return L::Overdefined,
        }),
        (c, [V::I64(a), V::I64(b)]) => {
            if (0x51..=0x5a).contains(&c) {
                V::I32(u32::from(match c {
                    0x51 => a == b,
                    0x52 => a != b,
                    0x53 => (*a as i64) < (*b as i64),
                    0x54 => a < b,
                    0x55 => (*a as i64) > (*b as i64),
                    0x56 => a > b,
                    0x57 => (*a as i64) <= (*b as i64),
                    0x58 => a <= b,
                    0x59 => (*a as i64) >= (*b as i64),
                    _ => a >= b,
                }))
            } else {
                V::I64(match c {
                    0x7c => a.wrapping_add(*b),
                    0x7d => a.wrapping_sub(*b),
                    0x7e => a.wrapping_mul(*b),
                    0x83 => a & b,
                    0x84 => a | b,
                    0x85 => a ^ b,
                    0x86 => a.wrapping_shl(*b as u32),
                    0x87 => (*a as i64).wrapping_shr(*b as u32) as u64,
                    0x88 => a.wrapping_shr(*b as u32),
                    0x89 => a.rotate_left(*b as u32),
                    0x8a => a.rotate_right(*b as u32),
                    _ => return L::Overdefined,
                })
            }
        }
        _ => return L::Overdefined,
    };
    L::Const(v)
}
