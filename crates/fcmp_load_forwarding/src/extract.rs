use super::facts::Fact;
use fcmp_abi::ValType;
use fcmp_instr_scalar::{Immediate, Instruction};
use fcmp_ir_interp::{Opcode, Operation};
pub(super) struct Expr {
    pub ty: ValType,
    pub op: Operation,
}
pub(super) struct Plan {
    pub result: usize,
    pub exprs: Vec<Expr>,
}
pub(super) fn plan(
    old: Fact,
    load: Fact,
    src: ValType,
    dst: ValType,
    start_id: usize,
) -> Option<Plan> {
    if !old.range.contains(load.range) {
        return None;
    }
    let delta = load.range.start - old.range.start;
    let mut result = old.value;
    let mut exprs = Vec::new();
    if old.code < 0x36 {
        return (old.code == load.code && delta == 0).then_some(Plan { result, exprs });
    }
    if !matches!(src, ValType::I32 | ValType::I64) || !matches!(dst, ValType::I32 | ValType::I64) {
        return (src == dst && delta == 0 && old.range.width == load.range.width)
            .then_some(Plan { result, exprs });
    }
    let wide = src == ValType::I64;
    let bits = if wide { 64 } else { 32 };
    let width = u32::from(load.range.width) * 8;
    let shift = 8 * delta as u32;
    let signed = matches!(load.code, 0x2c | 0x2e | 0x30 | 0x32 | 0x34);
    let mut emit = |ty, opcode, immediate, inputs| {
        let id = start_id + exprs.len();
        exprs.push(Expr {
            ty,
            op: Operation {
                opcode: Opcode::Scalar(Instruction {
                    opcode,
                    immediate,
                    subopcode: None,
                }),
                inputs,
                outputs: vec![id],
            },
        });
        id
    };
    let cnst = |x: u64| {
        if wide {
            Immediate::Bits64(x)
        } else {
            Immediate::Bits32(x as u32)
        }
    };
    let const_op = if wide { 0x42 } else { 0x41 };
    let count = (shift > 0).then(|| emit(src, const_op, cnst(u64::from(shift)), vec![]));
    let mask = (!signed && width + shift < bits)
        .then(|| emit(src, const_op, cnst((1u64 << width) - 1), vec![]));
    if let Some(c) = count {
        result = emit(
            src,
            if wide { 0x88 } else { 0x76 },
            Immediate::None,
            vec![result, c],
        )
    }
    if let Some(c) = mask {
        result = emit(
            src,
            if wide { 0x83 } else { 0x71 },
            Immediate::None,
            vec![result, c],
        )
    }
    if signed && width < bits {
        let opcode = match (wide, width) {
            (false, 8) => 0xc0,
            (false, 16) => 0xc1,
            (true, 8) => 0xc2,
            (true, 16) => 0xc3,
            (true, 32) => 0xc4,
            _ => return None,
        };
        result = emit(src, opcode, Immediate::None, vec![result])
    }
    if src != dst {
        let code = if wide {
            0xa7
        } else if signed {
            0xac
        } else {
            0xad
        };
        result = emit(dst, code, Immediate::None, vec![result])
    }
    Some(Plan { result, exprs })
}
