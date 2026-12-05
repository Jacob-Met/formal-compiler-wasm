//! Streaming WebAssembly 2.0 operand and control stack for compiler front ends.
//! Scalar decoding is shared with fcmp_instr_scalar. A module pass resolves
//! ordinary instructions to stack effects. The stack itself owns all polymorphic
//! and structured-control rules. Finished frames borrow their module signatures.
//! Fixed-arity instructions and label lookups take amortized O(1) time.
//! A signature costs its arity; br_table must inspect every encoded target.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, FuncSig, ValType};
mod module;
use fcmp_instr_scalar::{decode_one, BlockType, Immediate, Instruction};
use fcmp_module_sections::Module;
pub use module::{validate_module, FunctionTrace, StackPoint};
use ValType::*;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn one(t: ValType) -> &'static [ValType] {
    match t {
        I32 => &[I32],
        I64 => &[I64],
        F32 => &[F32],
        F64 => &[F64],
        V128 => &[V128],
        FuncRef => &[FuncRef],
        ExternRef => &[ExternRef],
    }
}
#[derive(Clone, Copy)]
struct Frame<'a> {
    op: u8,
    height: usize,
    unreachable: bool,
    params: &'a [ValType],
    results: &'a [ValType],
}
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct StackProfile {
    pub instruction_count: usize,
    pub max_operands: usize,
    pub max_control_depth: usize,
}
/// State after one instruction, valid for the duration of the observer callback.
/// A value of None is the unknown type. At an unreachable frame's floor,
/// additional pops yield unknown without accessing the enclosing frame.
#[derive(Debug)]
pub struct StackView<'a> {
    pub values: &'a [Option<ValType>],
    pub frame_height: usize,
    pub control_depth: usize,
    pub unreachable: bool,
}
struct Stack<'a> {
    vals: Vec<Option<ValType>>,
    frames: Vec<Frame<'a>>,
}
impl<'a> Stack<'a> {
    fn new(results: &'a [ValType]) -> Self {
        Stack {
            vals: Vec::new(),
            frames: vec![Frame {
                op: 0xff,
                height: 0,
                unreachable: false,
                params: &[],
                results,
            }],
        }
    }
    fn apply(&mut self, inputs: &[ValType], outputs: &[ValType]) -> Result<()> {
        self.consume(inputs)?;
        self.push(outputs);
        Ok(())
    }

    fn top(&self) -> Result<Frame<'a>> {
        self.frames
            .last()
            .copied()
            .ok_or_else(|| bad("instruction after function end"))
    }
    fn pop(&mut self, expected: Option<ValType>) -> Result<Option<ValType>> {
        let f = self.top()?;
        if self.vals.len() == f.height {
            return if f.unreachable {
                Ok(None)
            } else {
                Err(expected.map_or_else(
                    || bad("operand stack underflow"),
                    |t| CompileError::OperandStackTypeMismatch {
                        expected: t,
                        actual: None,
                    },
                ))
            };
        }
        let actual = self
            .vals
            .pop()
            .ok_or_else(|| bad("operand stack underflow"))?;
        if let (Some(t), Some(v)) = (expected, actual) {
            if t != v {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected: t,
                    actual,
                });
            }
        }
        Ok(actual)
    }
    fn check_suffix(&self, types: &[ValType]) -> Result<()> {
        let f = self.top()?;
        let suffix = &self.vals[f.height..];
        if !f.unreachable && suffix.len() < types.len() {
            return Err(bad("missing label operands"));
        }
        for (&expected, &actual) in types.iter().rev().zip(suffix.iter().rev()) {
            if actual.is_some_and(|a| a != expected) {
                return Err(CompileError::OperandStackTypeMismatch { expected, actual });
            }
        }
        Ok(())
    }
    fn consume(&mut self, types: &[ValType]) -> Result<()> {
        self.check_suffix(types)?;
        let floor = self.top()?.height;
        self.vals
            .truncate(floor.max(self.vals.len().saturating_sub(types.len())));
        Ok(())
    }
    fn push(&mut self, types: &[ValType]) {
        self.vals.extend(types.iter().copied().map(Some));
    }
    fn dead(&mut self) -> Result<()> {
        let f = self.frames.last_mut().ok_or_else(|| bad("missing frame"))?;
        self.vals.truncate(f.height);
        f.unreachable = true;
        Ok(())
    }
    fn label(&self, depth: u32) -> Result<&'a [ValType]> {
        let i = self
            .frames
            .len()
            .checked_sub(1)
            .and_then(|k| k.checked_sub(depth as usize));
        let f = i
            .and_then(|j| self.frames.get(j))
            .ok_or(CompileError::UnknownIndex {
                kind: "label",
                index: depth,
            })?;
        Ok(if f.op == 3 { f.params } else { f.results })
    }
    fn close(&mut self) -> Result<Frame<'a>> {
        let f = self.top()?;
        self.consume(f.results)?;
        if self.vals.len() != f.height {
            return Err(bad("extra operands at end of block"));
        }
        self.frames.pop();
        Ok(f)
    }
    fn ctrl(&mut self, i: &Instruction, types: &'a [FuncSig]) -> Result<bool> {
        match (i.opcode, &i.immediate) {
            (0, _) => self.dead()?,
            (1, _) => {}
            (op @ 2..=4, Immediate::Block(bt)) => {
                if op == 4 {
                    self.pop(Some(I32))?;
                }
                let (params, results): (&[ValType], &[ValType]) = match bt {
                    BlockType::Empty => (&[], &[]),
                    BlockType::Value(t) => (&[], one(*t)),
                    BlockType::TypeIndex(n) => {
                        let s = types.get(*n as usize).ok_or(CompileError::UnknownIndex {
                            kind: "type",
                            index: *n,
                        })?;
                        (&s.params, &s.results)
                    }
                };
                self.consume(params)?;
                self.frames.push(Frame {
                    op,
                    height: self.vals.len(),
                    unreachable: false,
                    params,
                    results,
                });
                self.push(params);
            }
            (5, _) => {
                if self.top()?.op != 4 {
                    return Err(bad("else without matching if"));
                }
                let f = self.close()?;
                self.frames.push(Frame {
                    op: 5,
                    unreachable: false,
                    ..f
                });
                self.push(f.params);
            }
            (0x0b, _) => {
                let f = self.close()?;
                if f.op == 4 && f.params != f.results {
                    return Err(bad("implicit else type mismatch"));
                }
                self.push(f.results);
            }
            (op @ (0x0c | 0x0d), Immediate::Index(d)) => {
                if op == 0x0d {
                    self.pop(Some(I32))?;
                }
                let ts = self.label(*d)?;
                self.consume(ts)?;
                if op == 0x0d {
                    self.push(ts);
                } else {
                    self.dead()?;
                }
            }
            (0x0e, Immediate::BrTable { targets, default }) => {
                self.pop(Some(I32))?;
                let last = self.label(*default)?;
                self.check_suffix(last)?;
                for d in targets {
                    let ts = self.label(*d)?;
                    if ts.len() != last.len() {
                        return Err(bad("branch table label arities differ"));
                    }
                    // Equal signatures need no repeated comparison. Otherwise check
                    // the actual values, including unknowns, for each target.
                    if !std::ptr::eq(ts, last) {
                        self.check_suffix(ts)?;
                    }
                }
                self.dead()?;
            }
            (0x0f, _) => {
                let ts = self
                    .frames
                    .first()
                    .ok_or_else(|| bad("return outside function"))?
                    .results;
                self.check_suffix(ts)?;
                self.dead()?;
            }
            (0x1a, _) => {
                self.pop(None)?;
            }
            (0x1b, _) => {
                self.pop(Some(I32))?;
                let b = self.pop(None)?;
                let a = self.pop(b)?;
                let v = a.or(b);
                if matches!(v, Some(FuncRef | ExternRef)) {
                    return Err(bad("untyped select requires numeric or vector operands"));
                }
                self.vals.push(v);
            }
            (0x1c, Immediate::Type(t)) => {
                self.pop(Some(I32))?;
                self.pop(Some(*t))?;
                self.pop(Some(*t))?;
                self.vals.push(Some(*t));
            }
            (0x41..=0x44, _) => self
                .vals
                .push(Some([I32, I64, F32, F64][(i.opcode - 0x41) as usize])),
            (0xd0, Immediate::Type(t)) => self.vals.push(Some(*t)),
            (0xd1, _) => {
                if !matches!(self.pop(None)?, None | Some(FuncRef | ExternRef)) {
                    return Err(bad("ref.is_null expects reference"));
                }
                self.vals.push(Some(I32));
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
}

/// Decode an expression including its final end. For ordinary scalar
/// instructions the compiler supplies declaration-checked operand/result types.
/// The observer can consume typed instructions immediately without allocating
/// or cloning an entire body trace. A view after the final end has depth zero.
pub fn analyze_expression<'a, 'e>(
    bytes: &[u8],
    types: &'a [FuncSig],
    results: &'a [ValType],
    mut resolve: impl FnMut(&Instruction) -> Result<(&'e [ValType], &'e [ValType])>,
    mut observe: impl FnMut(usize, &Instruction, StackView<'_>),
) -> Result<StackProfile> {
    let mut stack = Stack::new(results);
    let mut stats = StackProfile {
        max_control_depth: 1,
        ..Default::default()
    };
    let mut off = 0;
    while off < bytes.len() {
        stack.top()?;
        let (i, n) = decode_one(&bytes[off..])?;
        if !stack.ctrl(&i, types)? {
            let (ins, outs) = resolve(&i)?;
            stack.apply(ins, outs)?;
        }
        let f = stack.frames.last();
        stats.instruction_count += 1;
        stats.max_operands = stats.max_operands.max(stack.vals.len());
        stats.max_control_depth = stats.max_control_depth.max(stack.frames.len());
        observe(
            off,
            &i,
            StackView {
                values: &stack.vals,
                frame_height: f.map_or(0, |x| x.height),
                control_depth: stack.frames.len(),
                unreachable: f.is_some_and(|x| x.unreachable),
            },
        );
        off += n;
    }
    if !stack.frames.is_empty() {
        return Err(CompileError::ControlFrameUnbalanced {
            depth: stack.frames.len(),
        });
    }
    Ok(stats)
}

// The module parser validated these bytes already. Decode the local groups
// without expanding potentially enormous local declarations.
fn unsigned(bytes: &mut &[u8]) -> Result<u32> {
    let mut v = 0;
    for i in 0..5 {
        let (&b, rest) = bytes
            .split_first()
            .ok_or(CompileError::InvalidLeb128Encoding)?;
        *bytes = rest;
        if i == 4 && b > 15 {
            return Err(CompileError::InvalidLeb128Encoding);
        }
        v |= u32::from(b & 127) << (7 * i);
        if b < 128 {
            return Ok(v);
        }
    }
    Err(CompileError::InvalidLeb128Encoding)
}

/// Analyze a defined scalar function in an already validated Wasm module. A
/// function index includes imports; passing an import has no body to analyze.
/// SIMD bodies use the module parser's standard validation, while this typed
/// instruction observer uses the scalar decoder.
pub fn analyze_defined<'e>(
    module: &Module<'_>,
    function: u32,
    resolve: impl FnMut(&Instruction) -> Result<(&'e [ValType], &'e [ValType])>,
    observe: impl FnMut(usize, &Instruction, StackView<'_>),
) -> Result<StackProfile> {
    let functions = module.function_types();
    let unknown = || CompileError::UnknownIndex {
        kind: "defined function",
        index: function,
    };
    let n = function as usize;
    let sig = functions
        .get(n)
        .and_then(|t| module.types().get(*t as usize))
        .ok_or_else(unknown)?;
    let imports = functions
        .len()
        .checked_sub(module.bodies().len())
        .ok_or_else(unknown)?;
    let mut bytes = n
        .checked_sub(imports)
        .and_then(|b| module.bodies().get(b))
        .copied()
        .ok_or_else(unknown)?;
    let groups = unsigned(&mut bytes)?;
    for _ in 0..groups {
        unsigned(&mut bytes)?;
        let (&t, next) = bytes
            .split_first()
            .ok_or_else(|| bad("missing local type"))?;
        ValType::from_wasm_byte(t).ok_or(CompileError::InvalidValTypeByte(t))?;
        bytes = next;
    }
    analyze_expression(bytes, module.types(), &sig.results, resolve, observe)
}
