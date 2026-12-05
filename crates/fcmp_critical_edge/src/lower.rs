use super::*;
use fcmp_instr_scalar::{validate_body, BlockType, Immediate, Instruction};
use std::collections::VecDeque;

#[derive(Clone)]
struct Frame {
    kind: u8,
    start: usize,
    end: usize,
    otherwise: Option<usize>,
    signature: FuncSig,
    height: Option<usize>,
}
struct Layout {
    frames: Vec<Frame>,
    owner: Vec<usize>,
    labels: Vec<Vec<usize>>,
}
fn layout(code: &[Instruction], ctx: &Context, signature: &FuncSig) -> Result<Layout> {
    let mut frames = vec![Frame {
        kind: 0xff,
        start: 0,
        end: code.len(),
        otherwise: None,
        signature: FuncSig::new(vec![], signature.results.clone()),
        height: Some(0),
    }];
    let mut active = vec![0];
    let mut owner = Vec::with_capacity(code.len());
    let mut labels = Vec::with_capacity(code.len());
    for (pc, i) in code.iter().enumerate() {
        let mut at = *active
            .last()
            .ok_or_else(|| bad("instruction after function end"))?;
        let label = |depth: u32| {
            active
                .len()
                .checked_sub(depth as usize + 1)
                .and_then(|k| active.get(k))
                .copied()
                .ok_or_else(|| bad("branch depth"))
        };
        let mut dest = vec![];
        match (i.opcode, &i.immediate) {
            (0x02..=0x04, Immediate::Block(t)) => {
                let ty = match t {
                    BlockType::Empty => FuncSig::new(vec![], vec![]),
                    BlockType::Value(v) => FuncSig::new(vec![], vec![*v]),
                    BlockType::TypeIndex(n) => ctx
                        .types
                        .get(*n as usize)
                        .cloned()
                        .ok_or_else(|| bad("unknown block signature"))?,
                };
                at = frames.len();
                frames.push(Frame {
                    kind: i.opcode,
                    start: pc,
                    end: code.len(),
                    otherwise: None,
                    signature: ty,
                    height: None,
                });
                active.push(at);
            }
            (0x05, _) => frames[at].otherwise = Some(pc),
            (0x0b, _) => {
                frames[at].end = pc;
                active.pop();
            }
            (0x0c | 0x0d, Immediate::Index(d)) => dest.push(label(*d)?),
            (0x0e, Immediate::BrTable { targets, default }) => {
                for &d in targets {
                    dest.push(label(d)?);
                }
                dest.push(label(*default)?);
            }
            (0x0f, _) => dest.push(0),
            (
                0x00 | 0x01 | 0x1a | 0x20..=0x22 | 0x28 | 0x36 | 0x41..=0x46 | 0x48 | 0x6a..=0x6d,
                _,
            ) => {}
            _ => return Err(bad("valid instruction outside the SSA lowering subset")),
        }
        owner.push(at);
        labels.push(dest);
    }
    if !active.is_empty() {
        return Err(bad("unfinished control frame"));
    }
    Ok(Layout {
        frames,
        owner,
        labels,
    })
}
fn zero(ty: ValType) -> Result<WasmVal> {
    match ty {
        ValType::I32 => Ok(WasmVal::I32(0)),
        ValType::I64 => Ok(WasmVal::I64(0)),
        ValType::F32 => Ok(WasmVal::F32Bits(0)),
        ValType::F64 => Ok(WasmVal::F64Bits(0)),
        ValType::V128 => Ok(WasmVal::V128([0; 16])),
        _ => Err(bad("reference values unavailable in execution ABI")),
    }
}
struct Builder {
    entries: Vec<Option<Vec<Def>>>,
    pending: VecDeque<usize>,
    next: usize,
    exit: usize,
}
impl Builder {
    fn def(&mut self, ty: ValType) -> Result<Def> {
        if self.next >= 1_000_000 {
            return Err(bad("SSA value limit"));
        }
        let d = Def { id: self.next, ty };
        self.next += 1;
        Ok(d)
    }
    fn edge(&mut self, pc: usize, locals: &[Def], stack: &[Def]) -> Result<Edge> {
        let locals = if pc == self.exit { &[][..] } else { locals };
        let incoming = locals.iter().chain(stack);
        if let Some(params) = self
            .entries
            .get(pc)
            .ok_or_else(|| bad("PC outside function"))?
        {
            if params
                .iter()
                .map(|d| d.ty)
                .ne(incoming.clone().map(|d| d.ty))
            {
                return Err(bad("inconsistent SSA entry stack"));
            }
        } else {
            let params = incoming
                .clone()
                .map(|d| self.def(d.ty))
                .collect::<Result<Vec<_>>>()?;
            self.entries[pc] = Some(params);
            self.pending.push_back(pc);
        }
        Ok(Edge {
            target: pc + 1,
            args: incoming.map(|d| d.id).collect(),
        })
    }
    fn target(&mut self, frame: &Frame, locals: &[Def], stack: &[Def]) -> Result<Edge> {
        let looping = frame.kind == 0x03;
        let count = if looping {
            frame.signature.params.len()
        } else {
            frame.signature.results.len()
        };
        let height = frame
            .height
            .ok_or_else(|| bad("branch entered inactive frame"))?;
        let tail = stack
            .len()
            .checked_sub(count)
            .ok_or_else(|| bad("missing label arguments"))?;
        if height > tail {
            return Err(bad("label stack height"));
        }
        let mut carried = stack[..height].to_vec();
        carried.extend_from_slice(&stack[tail..]);
        self.edge(
            if looping {
                frame.start + 1
            } else {
                frame.end + 1
            },
            locals,
            &carried,
        )
    }
}
fn pop(stack: &mut Vec<Def>) -> Result<Def> {
    stack.pop().ok_or_else(|| bad("operand stack underflow"))
}

/// Translate a Wasm scalar function expression after the native Wasm 2.0
/// validator checks all instructions, including unreachable instructions.
/// Supported control includes typed blocks/loops/if, tables, returns and traps.
/// Numeric lowering covers constants, i32 eqz/eq/lt_s/add/sub/mul/div_s,
/// memory32 i32.load/store, locals and drop. Calls and exception handlers have
/// no SSA representation in this crate. Each executed source opcode costs one.
pub fn lower_body(
    bytes: &[u8],
    ctx: &Context,
    sig: &FuncSig,
    extra_locals: &[ValType],
) -> Result<Function> {
    if bytes.len() > 1_048_576 {
        return Err(bad("function expression exceeds lowering limit"));
    }
    let code = validate_body(bytes, ctx, sig, extra_locals)?;
    for &ty in sig.params.iter().chain(&sig.results).chain(extra_locals) {
        zero(ty)?;
    }
    let mut layout = layout(&code, ctx, sig)?;
    let n = code.len();
    let mut builder = Builder {
        entries: vec![None; n + 1],
        pending: VecDeque::new(),
        next: 0,
        exit: n,
    };
    let entry_params = sig
        .params
        .iter()
        .map(|&t| builder.def(t))
        .collect::<Result<Vec<_>>>()?;
    let mut locals = entry_params.clone();
    let mut init = vec![];
    for &ty in extra_locals {
        let d = builder.def(ty)?;
        init.push(Op {
            opcode: Opcode::Const(zero(ty)?),
            inputs: vec![],
            result: Some(d),
        });
        locals.push(d);
    }
    let number_locals = locals.len();
    let first = builder.edge(0, &locals, &[])?;
    let dead = Block {
        params: vec![],
        operations: vec![],
        term: Term::Trap(TrapReason::UnreachableExecuted),
        fuel: 1,
    };
    let mut blocks = vec![dead; n + 2];
    blocks[0] = Block {
        params: entry_params,
        operations: init,
        term: Term::Goto(first),
        fuel: 0,
    };
    while let Some(pc) = builder.pending.pop_front() {
        let params = builder.entries[pc]
            .as_ref()
            .ok_or_else(|| bad("missing entry shape"))?
            .clone();
        if pc == n {
            blocks[pc + 1] = Block {
                term: Term::Return(params.iter().map(|d| d.id).collect()),
                params,
                operations: vec![],
                fuel: 0,
            };
            continue;
        }
        if params.len() < number_locals {
            return Err(bad("missing local block arguments"));
        }
        let mut locals = params[..number_locals].to_vec();
        let mut stack = params[number_locals..].to_vec();
        let ins = &code[pc];
        let owner = layout.owner[pc];
        let mut operations = vec![];
        let mut term = None;
        match (ins.opcode, &ins.immediate) {
            (0x00, _) => term = Some(Term::Trap(TrapReason::UnreachableExecuted)),
            (0x01, _) => {}
            (0x02..=0x04, _) => {
                let condition = if ins.opcode == 0x04 {
                    Some(pop(&mut stack)?.id)
                } else {
                    None
                };
                let frame = &mut layout.frames[owner];
                frame.height = Some(
                    stack
                        .len()
                        .checked_sub(frame.signature.params.len())
                        .ok_or_else(|| bad("block entry height"))?,
                );
                if let Some(condition) = condition {
                    let yes = builder.edge(pc + 1, &locals, &stack)?;
                    let no = if let Some(alt) = frame.otherwise {
                        builder.edge(alt + 1, &locals, &stack)?
                    } else {
                        builder.target(frame, &locals, &stack)?
                    };
                    term = Some(Term::If { condition, yes, no });
                }
            }
            (0x05, _) => {
                term = Some(Term::Goto(builder.target(
                    &layout.frames[owner],
                    &locals,
                    &stack,
                )?))
            }
            (0x0b, _) => {} // Falling through end keeps the validated result vector.
            (0x0c | 0x0f, _) => {
                term = Some(Term::Goto(builder.target(
                    &layout.frames[layout.labels[pc][0]],
                    &locals,
                    &stack,
                )?))
            }
            (0x0d, _) => {
                let condition = pop(&mut stack)?.id;
                term = Some(Term::If {
                    condition,
                    yes: builder.target(&layout.frames[layout.labels[pc][0]], &locals, &stack)?,
                    no: builder.edge(pc + 1, &locals, &stack)?,
                });
            }
            (0x0e, _) => {
                let index = pop(&mut stack)?.id;
                let mut arms = layout.labels[pc]
                    .iter()
                    .map(|&j| builder.target(&layout.frames[j], &locals, &stack))
                    .collect::<Result<Vec<_>>>()?;
                let default = arms.pop().ok_or_else(|| bad("missing table default"))?;
                term = Some(Term::Table {
                    index,
                    arms,
                    default,
                });
            }
            (0x1a, _) => {
                pop(&mut stack)?;
            }
            (0x20..=0x22, Immediate::Index(id)) => {
                let local = locals
                    .get_mut(*id as usize)
                    .ok_or_else(|| bad("local index"))?;
                if ins.opcode == 0x20 {
                    stack.push(*local);
                } else {
                    *local = pop(&mut stack)?;
                    if ins.opcode == 0x22 {
                        stack.push(*local);
                    }
                }
            }
            _ => {
                let op = match (ins.opcode, &ins.immediate) {
                    (0x41, Immediate::Bits32(v)) => Opcode::Const(WasmVal::I32(*v)),
                    (0x42, Immediate::Bits64(v)) => Opcode::Const(WasmVal::I64(*v)),
                    (0x43, Immediate::Bits32(v)) => Opcode::Const(WasmVal::F32Bits(*v)),
                    (0x44, Immediate::Bits64(v)) => Opcode::Const(WasmVal::F64Bits(*v)),
                    (0x28, Immediate::Mem(m)) => Opcode::Load32(m.offset),
                    (0x36, Immediate::Mem(m)) => Opcode::Store32(m.offset),
                    (0x45, _) => Opcode::Eqz,
                    (0x46, _) => Opcode::Eq,
                    (0x48, _) => Opcode::LtS,
                    (0x6a, _) => Opcode::Add,
                    (0x6b, _) => Opcode::Sub,
                    (0x6c, _) => Opcode::Mul,
                    (0x6d, _) => Opcode::DivS,
                    _ => return Err(bad("unsupported expression")),
                };
                let from = stack
                    .len()
                    .checked_sub(op.input_count())
                    .ok_or_else(|| bad("operator input count"))?;
                let inputs = stack.drain(from..).map(|v| v.id).collect();
                let result = op.result().map(|t| builder.def(t)).transpose()?;
                if let Some(d) = result {
                    stack.push(d);
                }
                operations.push(Op {
                    opcode: op,
                    inputs,
                    result,
                });
            }
        }
        let term = match term {
            Some(t) => t,
            None => Term::Goto(builder.edge(pc + 1, &locals, &stack)?),
        };
        blocks[pc + 1] = Block {
            params,
            operations,
            term,
            fuel: 1,
        };
    }
    let func = Function {
        signature: sig.clone(),
        entry: 0,
        blocks,
    };
    func.validate()?;
    Ok(func)
}
/// Normal compiler entry point: validate, lower, split and compact.
pub fn compile_body(
    bytes: &[u8],
    ctx: &Context,
    sig: &FuncSig,
    locals: &[ValType],
) -> Result<Function> {
    lower_body(bytes, ctx, sig, locals)?.split_critical_edges()
}
