use fcmp_instr_scalar::Immediate as Scalar;
use fcmp_instr_simd128::Immediate as Simd;
use fcmp_ssa_ir::{Effect, Opcode, Operation, ValType};

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub(crate) enum Literal {
    None,
    Word(u64),
    Bytes([u8; 16]),
    Type(ValType),
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub(crate) struct Shape {
    opcode: u8,
    subopcode: Option<u32>,
    immediate: Literal,
    pub(crate) commutative: bool,
}

pub(crate) fn shape(op: &Operation, immutable: &[bool]) -> Option<Shape> {
    let pure = op.effects().contains(Effect::Pure);
    match op.opcode() {
        Opcode::Scalar(i) => {
            if !pure
                && !matches!((&i.opcode, &i.immediate),
                (0x23, Scalar::Index(g)) if immutable.get(*g as usize) == Some(&true))
            {
                return None;
            }
            let immediate = match i.immediate {
                Scalar::None => Literal::None,
                Scalar::Index(n) | Scalar::Bits32(n) => Literal::Word(u64::from(n)),
                Scalar::Bits64(n) => Literal::Word(n),
                Scalar::Type(t) => Literal::Type(t),
                _ => return None,
            };
            // Integer eq/ne, add/mul, and/or/xor. Keep floating operands in
            // source order so NaN payload selection remains bit-exact.
            let commutative = matches!(i.opcode, 0x46 | 0x47 | 0x51 | 0x52 |
                0x6a | 0x6c | 0x71..=0x73 | 0x7c | 0x7e | 0x83..=0x85);
            Some(Shape {
                opcode: i.opcode,
                subopcode: i.subopcode,
                immediate,
                commutative,
            })
        }
        Opcode::Simd(i) if pure => {
            let immediate = match i.immediate() {
                Simd::None => Literal::None,
                Simd::Constant(bytes) | Simd::Shuffle(bytes) => Literal::Bytes(bytes),
                Simd::Lane(lane) => Literal::Word(u64::from(lane)),
                Simd::Memory { .. } => return None,
            };
            let (lanes, operation) = i.mnemonic().split_once('.')?;
            let commutative = (lanes == "v128" && matches!(operation, "and" | "or" | "xor"))
                || (lanes.starts_with('i')
                    && matches!(
                        operation,
                        "add"
                            | "mul"
                            | "eq"
                            | "ne"
                            | "add_sat_s"
                            | "add_sat_u"
                            | "min_s"
                            | "min_u"
                            | "max_s"
                            | "max_u"
                            | "avgr_u"
                    ));
            Some(Shape {
                opcode: 0xfd,
                subopcode: Some(i.opcode()),
                immediate,
                commutative,
            })
        }
        _ => None,
    }
}
