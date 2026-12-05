#![forbid(unsafe_code)]
//! Lower validated WebAssembly control expressions to typed, constant-time
//! branch destinations. PCs are instruction ordinals; exit is one past the end.
pub use fcmp_abi::{CompileError, FuncSig, ValType};
pub use fcmp_instr_scalar::{BlockType, Context};
use fcmp_instr_scalar::{Immediate, Instruction};
use std::sync::Arc;
mod module;
pub use module::{validate_module, FunctionPlan};

type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Function,
    Block,
    Loop,
    If,
}
#[derive(Clone, Debug)]
pub struct Frame {
    pub kind: Kind,
    pub parent: Option<usize>,
    pub body_pc: usize,
    pub else_body: Option<usize>,
    pub end_pc: usize,
    signature: Arc<FuncSig>,
}
impl Frame {
    pub fn start_types(&self) -> &[ValType] {
        &self.signature.params
    }
    pub fn end_types(&self) -> &[ValType] {
        &self.signature.results
    }
    pub fn label_types(&self) -> &[ValType] {
        if self.kind == Kind::Loop {
            self.start_types()
        } else {
            self.end_types()
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Edge {
    Next,
    Br(usize),
    BrIf(usize),
    Table { arms: Vec<usize>, default: usize },
    If(usize),
    Else(usize),
}
#[derive(Clone, Debug)]
pub struct ControlPlan {
    frames: Vec<Frame>,
    edges: Vec<Edge>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transfer {
    Next,
    LoopBack,
    Exit,
    EnterElse,
}
#[derive(Debug, PartialEq, Eq)]
pub struct Destination<'a> {
    pub pc: usize,
    pub frame: Option<usize>,
    pub transfer: Transfer,
    pub carried: &'a [ValType],
}
impl ControlPlan {
    pub fn frames(&self) -> &[Frame] {
        &self.frames
    }
    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }
    /// Resolve a dynamic if/branch condition or unsigned br_table selector.
    /// A Next transition preserves the operand stack.
    pub fn destination(&self, pc: usize, selector: u32) -> Result<Destination<'_>> {
        let edge = self
            .edges
            .get(pc)
            .ok_or_else(|| bad("instruction PC outside validated function"))?;
        let next = || Destination {
            pc: pc + 1,
            frame: None,
            transfer: Transfer::Next,
            carried: &[],
        };
        let target = match edge {
            Edge::Next => return Ok(next()),
            Edge::Br(i) | Edge::Else(i) => *i,
            Edge::BrIf(i) => {
                if selector != 0 {
                    *i
                } else {
                    return Ok(next());
                }
            }
            Edge::Table { arms, default } => *arms.get(selector as usize).unwrap_or(default),
            Edge::If(i) => {
                if selector != 0 {
                    return Ok(next());
                }
                let f = &self.frames[*i];
                if let Some(pc) = f.else_body {
                    return Ok(Destination {
                        pc,
                        frame: Some(*i),
                        transfer: Transfer::EnterElse,
                        carried: f.start_types(),
                    });
                }
                *i
            }
        };
        let f = &self.frames[target];
        let loop_back = f.kind == Kind::Loop;
        Ok(Destination {
            pc: if loop_back { f.body_pc } else { f.end_pc + 1 },
            frame: Some(target),
            transfer: if loop_back {
                Transfer::LoopBack
            } else {
                Transfer::Exit
            },
            carried: f.label_types(),
        })
    }
}
struct Builder<'a> {
    types: &'a [Arc<FuncSig>],
    frames: Vec<Frame>,
    active: Vec<usize>,
    edges: Vec<Edge>,
}
impl<'a> Builder<'a> {
    fn new(types: &'a [Arc<FuncSig>], results: &[ValType]) -> Self {
        Self {
            types,
            frames: vec![Frame {
                kind: Kind::Function,
                parent: None,
                body_pc: 0,
                else_body: None,
                end_pc: 0,
                signature: Arc::new(FuncSig::new(vec![], results.to_vec())),
            }],
            active: vec![0],
            edges: vec![],
        }
    }
    fn label(&self, depth: u32) -> Result<usize> {
        self.active
            .len()
            .checked_sub(1)
            .and_then(|i| i.checked_sub(depth as usize))
            .and_then(|i| self.active.get(i))
            .copied()
            .ok_or(CompileError::UnknownIndex {
                kind: "label",
                index: depth,
            })
    }
    fn accept(&mut self, ins: Instruction) -> Result<()> {
        let pc = self.edges.len();
        let top = self.label(0)?;
        let edge = match (ins.opcode, ins.immediate) {
            (op @ 0x02..=0x04, Immediate::Block(bt)) => {
                let kind = match op {
                    2 => Kind::Block,
                    3 => Kind::Loop,
                    _ => Kind::If,
                };
                let signature = match bt {
                    BlockType::Empty => Arc::new(FuncSig::new(vec![], vec![])),
                    BlockType::Value(v) => Arc::new(FuncSig::new(vec![], vec![v])),
                    BlockType::TypeIndex(i) => Arc::clone(self.types.get(i as usize).ok_or(
                        CompileError::UnknownIndex {
                            kind: "type",
                            index: i,
                        },
                    )?),
                };
                let index = self.frames.len();
                self.frames.push(Frame {
                    kind,
                    parent: Some(top),
                    body_pc: pc + 1,
                    else_body: None,
                    end_pc: 0,
                    signature,
                });
                self.active.push(index);
                if kind == Kind::If {
                    Edge::If(index)
                } else {
                    Edge::Next
                }
            }
            (0x05, _) => {
                let f = &mut self.frames[top];
                if f.kind != Kind::If || f.else_body.is_some() {
                    return Err(bad("unexpected else"));
                }
                f.else_body = Some(pc + 1);
                Edge::Else(top)
            }
            (0x0b, _) => {
                let f = &mut self.frames[top];
                if f.kind == Kind::If && f.else_body.is_none() && f.start_types() != f.end_types() {
                    return Err(bad("implicit else changes operand types"));
                }
                f.end_pc = pc;
                self.active.pop();
                Edge::Next
            }
            (0x0c, Immediate::Index(d)) => Edge::Br(self.label(d)?),
            (0x0d, Immediate::Index(d)) => Edge::BrIf(self.label(d)?),
            (0x0e, Immediate::BrTable { targets, default }) => {
                let default = self.label(default)?;
                let mut arms = Vec::with_capacity(targets.len());
                for depth in targets {
                    let target = self.label(depth)?;
                    if self.frames[target].label_types() != self.frames[default].label_types() {
                        return Err(bad("br_table target type vectors differ"));
                    }
                    arms.push(target);
                }
                Edge::Table { arms, default }
            }
            (0x0f, _) => Edge::Br(0),
            _ => Edge::Next,
        };
        self.edges.push(edge);
        Ok(())
    }
    fn finish(self) -> Result<ControlPlan> {
        if !self.active.is_empty() {
            return Err(CompileError::ControlFrameUnbalanced {
                depth: self.active.len(),
            });
        }
        Ok(ControlPlan {
            frames: self.frames,
            edges: self.edges,
        })
    }
}
/// Validate a scalar function expression, using the caller's real module
/// context for non-control instructions. Locals exclude the parameters.
pub fn validate_expression(
    bytes: &[u8],
    ctx: &Context,
    signature: &FuncSig,
    locals: &[ValType],
) -> Result<ControlPlan> {
    let decoded = fcmp_instr_scalar::validate_body(bytes, ctx, signature, locals)?;
    let types: Vec<_> = ctx.types.iter().cloned().map(Arc::new).collect();
    let mut b = Builder::new(&types, &signature.results);
    for ins in decoded {
        b.accept(ins)?;
    }
    b.finish()
}
