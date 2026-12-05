use crate::{
    decode_one, invalid, BlockType, CompileError, FuncSig, Immediate, Instruction, Result, ValType,
};
use std::collections::BTreeSet;
use ValType::*;

#[derive(Clone, Copy, Debug)]
pub struct Global {
    pub value: ValType,
    pub mutable: bool,
}
/// Module declarations visible to the function. Function entries are signature
/// indices; ref.func additionally requires membership in the module's refs set.
#[derive(Clone, Debug, Default)]
pub struct Context {
    pub types: Vec<FuncSig>,
    pub functions: Vec<u32>,
    pub globals: Vec<Global>,
    pub tables: Vec<ValType>,
    pub elements: Vec<ValType>,
    pub memory_count: u32,
    pub data_count: Option<u32>,
    pub declared_functions: BTreeSet<u32>,
}
fn lookup<'a, T>(a: &'a [T], i: u32, k: &'static str) -> Result<&'a T> {
    a.get(i as usize)
        .ok_or(CompileError::UnknownIndex { kind: k, index: i })
}
fn is_ref(t: ValType) -> bool {
    matches!(t, FuncRef | ExternRef)
}
struct Frame {
    op: u8,
    signature: FuncSig,
    height: usize,
    dead: bool,
}
struct Validator<'a> {
    ctx: &'a Context,
    locals: Vec<ValType>,
    stack: Vec<Option<ValType>>,
    frames: Vec<Frame>,
}
impl Validator<'_> {
    fn frame(&self) -> Result<&Frame> {
        self.frames
            .last()
            .ok_or(CompileError::ControlFrameUnbalanced { depth: 0 })
    }
    fn pop(&mut self, expected: Option<ValType>) -> Result<Option<ValType>> {
        let f = self.frame()?;
        if self.stack.len() == f.height {
            if f.dead {
                return Ok(None);
            }
            return Err(expected.map_or_else(
                || invalid("operand stack underflow"),
                |t| CompileError::OperandStackTypeMismatch {
                    expected: t,
                    actual: None,
                },
            ));
        }
        let actual = self
            .stack
            .pop()
            .ok_or_else(|| invalid("operand stack underflow"))?;
        if let (Some(t), Some(a)) = (expected, actual) {
            if t != a {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected: t,
                    actual,
                });
            }
        }
        Ok(actual)
    }
    fn pop_types(&mut self, types: &[ValType]) -> Result<()> {
        for &t in types.iter().rev() {
            self.pop(Some(t))?;
        }
        Ok(())
    }
    fn push(&mut self, types: &[ValType]) {
        self.stack.extend(types.iter().copied().map(Some))
    }
    fn apply(&mut self, inputs: &[ValType], outputs: &[ValType]) -> Result<()> {
        self.pop_types(inputs)?;
        self.push(outputs);
        Ok(())
    }
    fn dead(&mut self) -> Result<()> {
        let frame = self
            .frames
            .last_mut()
            .ok_or_else(|| invalid("missing control frame"))?;
        self.stack.truncate(frame.height);
        frame.dead = true;
        Ok(())
    }
    fn enter(&mut self, op: u8, sig: FuncSig) -> Result<()> {
        self.pop_types(&sig.params)?;
        let height = self.stack.len();
        self.push(&sig.params);
        self.frames.push(Frame {
            op,
            signature: sig,
            height,
            dead: false,
        });
        Ok(())
    }
    fn close(&mut self) -> Result<Frame> {
        let outputs = self.frame()?.signature.results.clone();
        self.pop_types(&outputs)?;
        if self.stack.len() != self.frame()?.height {
            return Err(invalid("extra operands at end of block"));
        }
        self.frames
            .pop()
            .ok_or_else(|| invalid("missing control frame"))
    }
    fn label(&self, i: u32) -> Result<&[ValType]> {
        let f = self
            .frames
            .iter()
            .rev()
            .nth(i as usize)
            .ok_or(CompileError::UnknownIndex {
                kind: "label",
                index: i,
            })?;
        Ok(if f.op == 3 {
            &f.signature.params
        } else {
            &f.signature.results
        })
    }
    fn memory(&self) -> Result<()> {
        if self.ctx.memory_count == 1 {
            Ok(())
        } else {
            Err(CompileError::UnknownIndex {
                kind: "memory",
                index: 0,
            })
        }
    }
    fn table(&self, i: u32) -> Result<ValType> {
        let t = *lookup(&self.ctx.tables, i, "table")?;
        if !is_ref(t) {
            return Err(invalid("non-reference table element"));
        }
        Ok(t)
    }
    fn data(&self, i: u32) -> Result<()> {
        if self.ctx.data_count.is_some_and(|n| i < n) {
            Ok(())
        } else {
            Err(CompileError::UnknownIndex {
                kind: "data",
                index: i,
            })
        }
    }
    fn signature(&self, bt: BlockType) -> Result<FuncSig> {
        match bt {
            BlockType::Empty => Ok(FuncSig::new(vec![], vec![])),
            BlockType::Value(t) => Ok(FuncSig::new(vec![], vec![t])),
            BlockType::TypeIndex(i) => Ok(lookup(&self.ctx.types, i, "type")?.clone()),
        }
    }
    fn call_sig(&mut self, sig: FuncSig) -> Result<()> {
        self.apply(&sig.params, &sig.results)
    }
    fn instruction(&mut self, i: &Instruction) -> Result<()> {
        let op = i.opcode;
        match (op, &i.immediate) {
            (0x00, _) => self.dead(),
            (0x01, _) => Ok(()),
            (0x02..=0x04, Immediate::Block(bt)) => {
                if op == 4 {
                    self.pop(Some(I32))?;
                }
                let sig = self.signature(*bt)?;
                self.enter(op, sig)
            }
            (0x05, _) => {
                if self.frame()?.op != 4 {
                    return Err(invalid("else outside if"));
                }
                let frame = self.close()?;
                self.push(&frame.signature.params);
                self.frames.push(Frame {
                    op: 5,
                    dead: false,
                    ..frame
                });
                Ok(())
            }
            (0x0b, _) => {
                let frame = self.close()?;
                if frame.op == 4 && frame.signature.params != frame.signature.results {
                    return Err(invalid("implicit else has incompatible type"));
                }
                self.push(&frame.signature.results);
                Ok(())
            }
            (0x0c | 0x0d, Immediate::Index(depth)) => {
                if op == 0x0d {
                    self.pop(Some(I32))?;
                }
                let ts = self.label(*depth)?.to_vec();
                self.pop_types(&ts)?;
                if op == 0x0d {
                    self.push(&ts);
                    Ok(())
                } else {
                    self.dead()
                }
            }
            (0x0e, Immediate::BrTable { targets, default }) => {
                self.pop(Some(I32))?;
                let dest = self.label(*default)?.to_vec();
                for &depth in targets {
                    let ts = self.label(depth)?.to_vec();
                    if ts.len() != dest.len() {
                        return Err(invalid("branch table label arity mismatch"));
                    }
                    let mut actual = Vec::with_capacity(ts.len());
                    for &t in ts.iter().rev() {
                        actual.push(self.pop(Some(t))?)
                    }
                    self.stack.extend(actual.into_iter().rev());
                }
                self.pop_types(&dest)?;
                self.dead()
            }
            (0x0f, _) => {
                let ts = self
                    .frames
                    .first()
                    .ok_or_else(|| invalid("return outside a function"))?
                    .signature
                    .results
                    .clone();
                self.pop_types(&ts)?;
                self.dead()
            }
            (0x10, Immediate::Index(f)) => {
                let ty = *lookup(&self.ctx.functions, *f, "function")?;
                self.call_sig(lookup(&self.ctx.types, ty, "type")?.clone())
            }
            (0x11, Immediate::Pair(ty, table)) => {
                if self.table(*table)? != FuncRef {
                    return Err(invalid("indirect call needs funcref table"));
                }
                self.pop(Some(I32))?;
                self.call_sig(lookup(&self.ctx.types, *ty, "type")?.clone())
            }
            (0x1a, _) => {
                self.pop(None)?;
                Ok(())
            }
            (0x1b, _) => {
                self.pop(Some(I32))?;
                let b = self.pop(None)?;
                let a = self.pop(b)?;
                let t = a.or(b);
                if t.is_some_and(is_ref) {
                    return Err(invalid("untyped select requires number or vector"));
                }
                self.stack.push(t);
                Ok(())
            }
            (0x1c, Immediate::Type(t)) => self.apply(&[*t, *t, I32], &[*t]),
            (0x20..=0x22, Immediate::Index(n)) => {
                let t = *lookup(&self.locals, *n, "local")?;
                if op != 0x20 {
                    self.pop(Some(t))?;
                }
                if op != 0x21 {
                    self.push(&[t])
                }
                Ok(())
            }
            (0x23 | 0x24, Immediate::Index(n)) => {
                let g = *lookup(&self.ctx.globals, *n, "global")?;
                if op == 0x23 {
                    self.push(&[g.value])
                } else {
                    if !g.mutable {
                        return Err(invalid("write to immutable global"));
                    }
                    self.pop(Some(g.value))?;
                }
                Ok(())
            }
            (0x25 | 0x26, Immediate::Index(n)) => {
                let t = self.table(*n)?;
                if op == 0x25 {
                    self.apply(&[I32], &[t])
                } else {
                    self.apply(&[I32, t], &[])
                }
            }
            (0x28..=0x3e, Immediate::Mem(m)) => {
                self.memory()?;
                let (t, align) = match op {
                    0x28 | 0x36 => (I32, 2),
                    0x29 | 0x37 => (I64, 3),
                    0x2a | 0x38 => (F32, 2),
                    0x2b | 0x39 => (F64, 3),
                    0x2c | 0x2d | 0x3a => (I32, 0),
                    0x2e | 0x2f | 0x3b => (I32, 1),
                    0x30 | 0x31 | 0x3c => (I64, 0),
                    0x32 | 0x33 | 0x3d => (I64, 1),
                    _ => (I64, 2),
                };
                if m.align_log2 > align {
                    return Err(invalid("memory alignment exceeds natural alignment"));
                }
                if op < 0x36 {
                    self.apply(&[I32], &[t])
                } else {
                    self.apply(&[I32, t], &[])
                }
            }
            (0x3f | 0x40, _) => {
                self.memory()?;
                if op == 0x40 {
                    self.pop(Some(I32))?;
                }
                self.push(&[I32]);
                Ok(())
            }
            (0x41..=0x44, _) => {
                self.push(&[[I32, I64, F32, F64][(op - 0x41) as usize]]);
                Ok(())
            }
            (0x45..=0xc4, _) => {
                let (a, binary, b) = numeric(op);
                self.pop(Some(a))?;
                if binary {
                    self.pop(Some(a))?;
                }
                self.push(&[b]);
                Ok(())
            }
            (0xd0, Immediate::Type(t)) => {
                self.push(&[*t]);
                Ok(())
            }
            (0xd1, _) => {
                if self.pop(None)?.is_some_and(|t| !is_ref(t)) {
                    return Err(invalid("ref.is_null requires a reference"));
                }
                self.push(&[I32]);
                Ok(())
            }
            (0xd2, Immediate::Index(f)) => {
                lookup(&self.ctx.functions, *f, "function")?;
                if !self.ctx.declared_functions.contains(f) {
                    return Err(invalid("undeclared function reference"));
                }
                self.push(&[FuncRef]);
                Ok(())
            }
            (0xfc, _) => self.bulk(i),
            _ => Err(invalid("invalid scalar instruction")),
        }
    }
    fn bulk(&mut self, i: &Instruction) -> Result<()> {
        match (i.subopcode, &i.immediate) {
            (Some(v @ 0..=7), _) => self.apply(
                &[if v % 4 < 2 { F32 } else { F64 }],
                &[if v < 4 { I32 } else { I64 }],
            ),
            (Some(8), Immediate::Pair(d, _)) => {
                self.memory()?;
                self.data(*d)?;
                self.apply(&[I32; 3], &[])
            }
            (Some(9), Immediate::Index(d)) => self.data(*d),
            (Some(10 | 11), _) => {
                self.memory()?;
                self.apply(&[I32; 3], &[])
            }
            (Some(12), Immediate::Pair(e, t)) => {
                if *lookup(&self.ctx.elements, *e, "element")? != self.table(*t)? {
                    return Err(invalid("table.init element type mismatch"));
                }
                self.apply(&[I32; 3], &[])
            }
            (Some(13), Immediate::Index(e)) => {
                lookup(&self.ctx.elements, *e, "element")?;
                Ok(())
            }
            (Some(14), Immediate::Pair(a, b)) => {
                if self.table(*a)? != self.table(*b)? {
                    return Err(invalid("table.copy type mismatch"));
                }
                self.apply(&[I32; 3], &[])
            }
            (Some(v @ 15..=17), Immediate::Index(t)) => {
                let r = self.table(*t)?;
                match v {
                    15 => self.apply(&[r, I32], &[I32]),
                    16 => self.apply(&[], &[I32]),
                    _ => self.apply(&[I32, r, I32], &[]),
                }
            }
            _ => Err(invalid("invalid miscellaneous instruction")),
        }
    }
}

fn numeric(op: u8) -> (ValType, bool, ValType) {
    match op {
        0x45 => (I32, false, I32),
        0x46..=0x4f => (I32, true, I32),
        0x50 => (I64, false, I32),
        0x51..=0x5a => (I64, true, I32),
        0x5b..=0x60 => (F32, true, I32),
        0x61..=0x66 => (F64, true, I32),
        0x67..=0x69 => (I32, false, I32),
        0x6a..=0x78 => (I32, true, I32),
        0x79..=0x7b => (I64, false, I64),
        0x7c..=0x8a => (I64, true, I64),
        0x8b..=0x91 => (F32, false, F32),
        0x92..=0x98 => (F32, true, F32),
        0x99..=0x9f => (F64, false, F64),
        0xa0..=0xa6 => (F64, true, F64),
        0xa7 => (I64, false, I32),
        0xa8 | 0xa9 => (F32, false, I32),
        0xaa | 0xab => (F64, false, I32),
        0xac | 0xad => (I32, false, I64),
        0xae | 0xaf => (F32, false, I64),
        0xb0 | 0xb1 => (F64, false, I64),
        0xb2 | 0xb3 => (I32, false, F32),
        0xb4 | 0xb5 => (I64, false, F32),
        0xb6 => (F64, false, F32),
        0xb7 | 0xb8 => (I32, false, F64),
        0xb9 | 0xba => (I64, false, F64),
        0xbb => (F32, false, F64),
        0xbc => (F32, false, I32),
        0xbd => (F64, false, I64),
        0xbe => (I32, false, F32),
        0xbf => (I64, false, F64),
        0xc0 | 0xc1 => (I32, false, I32),
        _ => (I64, false, I64),
    }
}

/// Validate a complete instruction expression including the final end. The
/// signature provides parameters first; local declarations follow separately.
pub fn validate_body(
    bytes: &[u8],
    ctx: &Context,
    sig: &FuncSig,
    locals: &[ValType],
) -> Result<Vec<Instruction>> {
    if ctx.memory_count > 1 {
        return Err(invalid("multiple memories are outside Wasm 2.0"));
    }
    let mut all = sig.params.clone();
    all.extend_from_slice(locals);
    let mut v = Validator {
        ctx,
        locals: all,
        stack: Vec::new(),
        frames: vec![Frame {
            op: 0xff,
            signature: FuncSig::new(vec![], sig.results.clone()),
            height: 0,
            dead: false,
        }],
    };
    let mut decoded = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        if v.frames.is_empty() {
            return Err(invalid("trailing instructions after function end"));
        }
        let (i, n) = decode_one(&bytes[at..])?;
        at += n;
        v.instruction(&i)?;
        decoded.push(i);
    }
    if !v.frames.is_empty() {
        return Err(CompileError::ControlFrameUnbalanced {
            depth: v.frames.len(),
        });
    }
    Ok(decoded)
}
