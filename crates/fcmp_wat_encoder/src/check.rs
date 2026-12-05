use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Func,
    Block,
    Loop,
    If,
    Else,
}
struct Frame<'a> {
    kind: Kind,
    start: &'a [ValType],
    end: &'a [ValType],
    height: usize,
    dead: bool,
}
struct Checker<'a> {
    stack: Vec<ValType>,
    frames: Vec<Frame<'a>>,
}

impl<'a> Checker<'a> {
    fn top(&self) -> Result<&Frame<'a>> {
        self.frames
            .last()
            .ok_or(CompileError::ControlFrameUnbalanced { depth: 0 })
    }
    fn pop(&mut self, expect: Option<ValType>) -> Result<()> {
        let f = self.top()?;
        if self.stack.len() == f.height {
            if f.dead {
                return Ok(());
            }
            return Err(CompileError::OperandStackTypeMismatch {
                expected: expect.unwrap_or(I32),
                actual: None,
            });
        }
        let actual = self.stack.pop();
        if let Some(expected) = expect {
            if actual != Some(expected) {
                return Err(CompileError::OperandStackTypeMismatch { expected, actual });
            }
        }
        Ok(())
    }
    fn take(&mut self, types: &[ValType]) -> Result<()> {
        for &t in types.iter().rev() {
            self.pop(Some(t))?;
        }
        Ok(())
    }
    fn dead(&mut self) -> Result<()> {
        let height = self.top()?.height;
        self.stack.truncate(height);
        self.frames
            .last_mut()
            .ok_or_else(|| err("missing control frame"))?
            .dead = true;
        Ok(())
    }
    fn close(&mut self) -> Result<Frame<'a>> {
        let end = self.top()?.end;
        self.take(end)?;
        let f = self
            .frames
            .pop()
            .ok_or_else(|| err("unbalanced control frame"))?;
        if self.stack.len() != f.height {
            return Err(err("extra block operands"));
        }
        Ok(f)
    }
}

pub(super) fn function(m: &WasmModuleBuilder, f: &Function) -> Result<()> {
    let sig = m
        .types
        .get(f.type_index as usize)
        .ok_or(index_error("type", f.type_index))?;
    let local_count = f
        .locals
        .iter()
        .try_fold(count(sig.params.len())?, |n, (k, _)| {
            n.checked_add(*k).ok_or_else(|| err("local count overflow"))
        })?;
    let local = |i: u32| -> Result<ValType> {
        if i >= local_count {
            return Err(index_error("local", i));
        }
        if let Some(t) = sig.params.get(i as usize) {
            return Ok(*t);
        }
        let mut at = i - sig.params.len() as u32;
        for &(n, t) in &f.locals {
            if at < n {
                return Ok(t);
            }
            at -= n;
        }
        Err(index_error("local", i))
    };
    let mut c = Checker {
        stack: Vec::new(),
        frames: vec![Frame {
            kind: Kind::Func,
            start: &[],
            end: &sig.results,
            height: 0,
            dead: false,
        }],
    };
    for op in &f.body {
        match op {
            Op::Unreachable => c.dead()?,
            Op::Nop => {}
            Op::Drop => c.pop(None)?,
            Op::Block(b) | Op::Loop(b) | Op::If(b) => {
                let kind = match op {
                    Op::If(_) => Kind::If,
                    Op::Loop(_) => Kind::Loop,
                    _ => Kind::Block,
                };
                if kind == Kind::If {
                    c.pop(Some(I32))?;
                }
                let (start, end): (&[ValType], &[ValType]) = match b {
                    BlockType::Empty => (&[], &[]),
                    BlockType::Value(t) => (&[], std::slice::from_ref(t)),
                    BlockType::Type(i) => {
                        let t = m.types.get(*i as usize).ok_or(index_error("type", *i))?;
                        (&t.params, &t.results)
                    }
                };
                c.take(start)?;
                c.frames.push(Frame {
                    kind,
                    start,
                    end,
                    height: c.stack.len(),
                    dead: false,
                });
                c.stack.extend_from_slice(start);
            }
            Op::Else => {
                if c.top()?.kind != Kind::If {
                    return Err(err("else outside if"));
                }
                let mut f = c.close()?;
                f.kind = Kind::Else;
                f.dead = false;
                c.stack.extend_from_slice(f.start);
                c.frames.push(f);
            }
            Op::End => {
                if c.frames.len() == 1 {
                    return Err(err("early function end"));
                }
                let f = c.close()?;
                if f.kind == Kind::If && f.start != f.end {
                    return Err(err("if requires matching else"));
                }
                c.stack.extend_from_slice(f.end);
            }
            Op::Br(n) | Op::BrIf(n) => {
                let conditional = matches!(op, Op::BrIf(_));
                if conditional {
                    c.pop(Some(I32))?;
                }
                let label = c
                    .frames
                    .iter()
                    .rev()
                    .nth(*n as usize)
                    .ok_or(index_error("label", *n))?;
                let types = if label.kind == Kind::Loop {
                    label.start
                } else {
                    label.end
                };
                c.take(types)?;
                if conditional {
                    c.stack.extend_from_slice(types);
                } else {
                    c.dead()?;
                }
            }
            Op::Return => {
                c.take(&sig.results)?;
                c.dead()?;
            }
            Op::Call(n) => {
                let callee = m
                    .funcs
                    .get(*n as usize)
                    .ok_or(index_error("function", *n))?;
                let s = m
                    .types
                    .get(callee.type_index as usize)
                    .ok_or(index_error("type", callee.type_index))?;
                c.take(&s.params)?;
                c.stack.extend_from_slice(&s.results);
            }
            Op::LocalGet(i) => c.stack.push(local(*i)?),
            Op::LocalSet(i) => c.pop(Some(local(*i)?))?,
            Op::LocalTee(i) => {
                let t = local(*i)?;
                c.pop(Some(t))?;
                c.stack.push(t);
            }
            Op::I32Const(_) => c.stack.push(I32),
            Op::I64Const(_) => c.stack.push(I64),
            Op::F32Const(_) => c.stack.push(F32),
            Op::F64Const(_) => c.stack.push(F64),
            Op::Numeric(n) => {
                let (src, dst) = n.effect();
                c.take(src)?;
                c.stack.extend_from_slice(dst);
            }
            Op::I32Load { align, .. } | Op::I32Store { align, .. } => {
                if m.memory.is_none() {
                    return Err(index_error("memory", 0));
                }
                if *align > 2 {
                    return Err(err("alignment exceeds natural width"));
                }
                if matches!(op, Op::I32Store { .. }) {
                    c.take(&[I32, I32])?;
                } else {
                    c.pop(Some(I32))?;
                    c.stack.push(I32);
                }
            }
            Op::V128Const(_) => c.stack.push(V128),
            Op::I32x4Add => {
                c.take(&[V128, V128])?;
                c.stack.push(V128);
            }
            Op::I32x4Extract(lane) => {
                if *lane >= 4 {
                    return Err(err("i32x4 lane out of bounds"));
                }
                c.pop(Some(V128))?;
                c.stack.push(I32);
            }
        }
    }
    if c.frames.len() != 1 {
        return Err(CompileError::ControlFrameUnbalanced {
            depth: c.frames.len() - 1,
        });
    }
    c.close()?;
    Ok(())
}
