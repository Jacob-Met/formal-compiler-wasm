//! Reference execution of validated Wasm SIMD in straight-line function bodies.
//! Addresses and lanes use WebAssembly little-endian order. Fuel counts every
//! instruction, including the terminating end and any instruction that traps.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
use fcmp_instr_simd128::{decode, CompiledBlock, Immediate};
mod lanes;
type Result<T> = std::result::Result<T, CompileError>;
fn invalid(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
fn mismatch(expected: ValType, actual: Option<ValType>) -> CompileError {
    CompileError::OperandStackTypeMismatch { expected, actual }
}
fn check(args: &[WasmVal], expected: &[ValType]) -> Result<()> {
    if args.len() != expected.len() {
        return Err(invalid("wrong number of operands"));
    }
    for (v, &t) in args.iter().zip(expected) {
        if v.val_type() != t {
            return Err(mismatch(t, Some(v.val_type())));
        }
    }
    Ok(())
}
fn trap(reason: TrapReason, remaining_fuel: u64) -> ExecutionOutcome {
    ExecutionOutcome::Trapped {
        reason,
        remaining_fuel,
    }
}
enum Engine {
    Lanes(lanes::Kernel),
    Shared(CompiledBlock),
}
pub struct SimdInstruction {
    args: Vec<ValType>,
    result: Option<ValType>,
    engine: Engine,
}
impl SimdInstruction {
    /// Read one standard 0xfd instruction and return its exact byte length.
    pub fn decode(bytes: &[u8], has_memory: bool) -> Result<(Self, usize)> {
        let (d, n) = decode(bytes)?;
        let (args, result) = d.signature();
        if !has_memory && matches!(d.immediate(), Immediate::Memory { .. }) {
            return Err(CompileError::UnknownIndex {
                kind: "memory",
                index: 0,
            });
        }
        let engine = if let Some(k) = lanes::Kernel::lower(&d) {
            Engine::Lanes(k)
        } else {
            Engine::Shared(CompiledBlock::compile(
                &bytes[..n],
                FuncSig::new(args.clone(), result.into_iter().collect()),
                has_memory,
            )?)
        };
        Ok((
            Self {
                args,
                result,
                engine,
            },
            n,
        ))
    }
    pub fn signature(&self) -> (&[ValType], Option<ValType>) {
        (&self.args, self.result)
    }
    pub fn evaluate(
        &self,
        operands: &[WasmVal],
        memory: &mut [u8],
        fuel: u64,
    ) -> Result<ExecutionOutcome> {
        check(operands, &self.args)?;
        if fuel == 0 {
            return Ok(trap(TrapReason::FuelExhausted, 0));
        }
        match self.apply(operands, memory)? {
            Ok(value) => Ok(ExecutionOutcome::Values {
                results: value.into_iter().collect(),
                remaining_fuel: fuel - 1,
            }),
            Err(reason) => Ok(trap(reason, fuel - 1)),
        }
    }
    fn apply(
        &self,
        operands: &[WasmVal],
        memory: &mut [u8],
    ) -> Result<std::result::Result<Option<WasmVal>, TrapReason>> {
        match &self.engine {
            Engine::Lanes(k) => Ok(Ok(Some(k.evaluate(operands)))),
            Engine::Shared(op) => match op.execute(operands, memory, 1)? {
                ExecutionOutcome::Values { mut results, .. } => Ok(Ok(results.pop())),
                ExecutionOutcome::Trapped { reason, .. } => Ok(Err(reason)),
            },
        }
    }
}
fn leb(bytes: &mut &[u8], width: u32, signed: bool) -> Result<u64> {
    let mut value = 0_i128;
    for i in 0..width.div_ceil(7) {
        let (&b, rest) = bytes
            .split_first()
            .ok_or(CompileError::InvalidLeb128Encoding)?;
        *bytes = rest;
        let shift = 7 * i;
        value |= i128::from(b & 127) << shift;
        if b & 128 == 0 {
            if signed && b & 64 != 0 {
                value |= (-1_i128) << (shift + 7);
            }
            let top = 1_i128 << (width - u32::from(signed));
            if value >= top || value < if signed { -top } else { 0 } {
                return Err(CompileError::InvalidLeb128Encoding);
            }
            return Ok(value as u64);
        }
    }
    Err(CompileError::InvalidLeb128Encoding)
}
fn take<const N: usize>(bytes: &mut &[u8]) -> Result<[u8; N]> {
    let (a, b) = bytes
        .split_at_checked(N)
        .ok_or_else(|| invalid("truncated immediate"))?;
    *bytes = b;
    a.try_into().map_err(|_| invalid("wrong immediate length"))
}
fn zero(t: ValType) -> Result<WasmVal> {
    Ok(match t {
        ValType::I32 => WasmVal::I32(0),
        ValType::I64 => WasmVal::I64(0),
        ValType::F32 => WasmVal::F32Bits(0),
        ValType::F64 => WasmVal::F64Bits(0),
        ValType::V128 => WasmVal::V128([0; 16]),
        _ => return Err(invalid("unsupported reference local or result")),
    })
}
enum Step {
    Const(WasmVal),
    Get(usize),
    Set(usize, bool),
    Drop,
    Simd(usize, SimdInstruction),
    End,
}
pub struct SimdFunction {
    signature: FuncSig,
    locals: Vec<WasmVal>,
    steps: Vec<Step>,
    max_stack: usize,
}
impl SimdFunction {
    /// Body starts at the first instruction after Wasm local declarations.
    /// Locals exclude parameters. Structured control and scalar arithmetic
    /// belong to the enclosing interpreter and are rejected by this subset.
    pub fn compile(
        mut bytes: &[u8],
        signature: FuncSig,
        locals: &[ValType],
        has_memory: bool,
    ) -> Result<Self> {
        let mut types = signature.params.clone();
        types.extend_from_slice(locals);
        for &t in types.iter().chain(&signature.results) {
            zero(t)?;
        }
        let init = locals
            .iter()
            .map(|&t| zero(t))
            .collect::<Result<Vec<_>>>()?;
        let mut stack = Vec::new();
        let mut steps = Vec::new();
        let mut max_stack = 0;
        loop {
            let (&tag, tail) = bytes
                .split_first()
                .ok_or_else(|| invalid("missing final end"))?;
            let full = bytes;
            bytes = tail;
            let step = match tag {
                0x0b => {
                    if !bytes.is_empty() || stack != signature.results {
                        return Err(invalid("trailing bytes or wrong result stack"));
                    }
                    steps.push(Step::End);
                    break;
                }
                0x1a => {
                    stack.pop().ok_or_else(|| invalid("drop underflow"))?;
                    Step::Drop
                }
                0x20..=0x22 => {
                    let index = leb(&mut bytes, 32, false)? as u32;
                    let &t = types
                        .get(index as usize)
                        .ok_or(CompileError::UnknownIndex {
                            kind: "local",
                            index,
                        })?;
                    if tag == 0x20 {
                        stack.push(t);
                        Step::Get(index as usize)
                    } else {
                        let actual = stack.pop();
                        if actual != Some(t) {
                            return Err(mismatch(t, actual));
                        }
                        if tag == 0x22 {
                            stack.push(t)
                        }
                        Step::Set(index as usize, tag == 0x22)
                    }
                }
                0x41..=0x44 => {
                    let v = match tag {
                        0x41 => WasmVal::I32(leb(&mut bytes, 32, true)? as u32),
                        0x42 => WasmVal::I64(leb(&mut bytes, 64, true)?),
                        0x43 => WasmVal::F32Bits(u32::from_le_bytes(take(&mut bytes)?)),
                        _ => WasmVal::F64Bits(u64::from_le_bytes(take(&mut bytes)?)),
                    };
                    stack.push(v.val_type());
                    Step::Const(v)
                }
                0xfd => {
                    let (op, n) = SimdInstruction::decode(full, has_memory)?;
                    bytes = &full[n..];
                    for &expected in op.args.iter().rev() {
                        let actual = stack.pop();
                        if actual != Some(expected) {
                            return Err(mismatch(expected, actual));
                        }
                    }
                    let base = stack.len();
                    stack.extend(op.result);
                    Step::Simd(base, op)
                }
                _ => return Err(invalid("unsupported non-SIMD instruction")),
            };
            max_stack = max_stack.max(stack.len());
            steps.push(step);
        }
        Ok(Self {
            signature,
            locals: init,
            steps,
            max_stack,
        })
    }
    pub fn execute(
        &self,
        args: &[WasmVal],
        memory: &mut [u8],
        mut fuel: u64,
    ) -> Result<ExecutionOutcome> {
        check(args, &self.signature.params)?;
        let mut locals = args.to_vec();
        locals.extend_from_slice(&self.locals);
        let mut stack = Vec::with_capacity(self.max_stack);
        for step in &self.steps {
            if fuel == 0 {
                return Ok(trap(TrapReason::FuelExhausted, 0));
            }
            fuel -= 1;
            match step {
                Step::End => break,
                Step::Const(v) => stack.push(*v),
                Step::Get(i) => stack.push(locals[*i]),
                Step::Set(i, tee) => {
                    let v = *stack
                        .last()
                        .ok_or_else(|| invalid("local write underflow"))?;
                    locals[*i] = v;
                    if !tee {
                        stack.pop();
                    }
                }
                Step::Drop => {
                    stack.pop();
                }
                Step::Simd(base, op) => match op.apply(&stack[*base..], memory)? {
                    Ok(value) => {
                        stack.truncate(*base);
                        stack.extend(value);
                    }
                    Err(reason) => return Ok(trap(reason, fuel)),
                },
            }
        }
        Ok(ExecutionOutcome::Values {
            results: stack,
            remaining_fuel: fuel,
        })
    }
}
