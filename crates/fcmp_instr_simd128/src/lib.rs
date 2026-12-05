#![forbid(unsafe_code)]
//! Wasm 2.0 SIMD instruction decoding, validation and execution for a
//! straight-line block. Its parameters are the incoming operand stack.
//! Reserved and Relaxed SIMD subopcodes are outside this instruction set.
mod scalar;
mod table;
pub use fcmp_abi::{
    fnv1a64, CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal,
};
use table::{Op, Spec};

fn invalid(message: &str) -> CompileError {
    CompileError::TranslationValidationFailure(message.into())
}
fn byte(input: &mut &[u8]) -> Result<u8, CompileError> {
    let (&b, tail) = input
        .split_first()
        .ok_or_else(|| invalid("truncated SIMD instruction"))?;
    *input = tail;
    Ok(b)
}
fn uleb(input: &mut &[u8]) -> Result<u32, CompileError> {
    let mut val = 0u32;
    for shift in [0, 7, 14, 21, 28] {
        let b = byte(input).map_err(|_| CompileError::InvalidLeb128Encoding)?;
        if shift == 28 && b > 15 {
            return Err(CompileError::InvalidLeb128Encoding);
        }
        val |= u32::from(b & 127) << shift;
        if b < 128 {
            return Ok(val);
        }
    }
    Err(CompileError::InvalidLeb128Encoding)
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instruction {
    spec: Spec,
    code: u32,
    offset: u32,
    lane: u8,
    raw: [u8; 16],
    align: u32,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Immediate {
    None,
    Constant([u8; 16]),
    Shuffle([u8; 16]),
    Lane(u8),
    Memory {
        align_log2: u32,
        offset: u32,
        lane: Option<u8>,
    },
}
/// Input types of a single SIMD instruction, inline in Wasm stack order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperandTypes {
    Zero,
    One([ValType; 1]),
    Two([ValType; 2]),
    Three([ValType; 3]),
}
impl OperandTypes {
    pub fn as_slice(&self) -> &[ValType] {
        match self {
            Self::Zero => &[],
            Self::One(types) => types,
            Self::Two(types) => types,
            Self::Three(types) => types,
        }
    }
}
impl Instruction {
    pub fn immediate(&self) -> Immediate {
        use Op::*;
        if self.access_size().is_some() {
            return Immediate::Memory {
                align_log2: self.align,
                offset: self.offset,
                lane: matches!(self.spec.op, LoadLane | StoreLane).then_some(self.lane),
            };
        }
        match self.spec.op {
            Const => Immediate::Constant(self.raw),
            Shuffle => Immediate::Shuffle(self.raw),
            ExtractLane | ExtractLaneS | ExtractLaneU | ReplaceLane => Immediate::Lane(self.lane),
            _ => Immediate::None,
        }
    }
    pub fn opcode(&self) -> u32 {
        self.code
    }
    pub fn mnemonic(&self) -> &'static str {
        self.spec.name
    }
    pub fn stack_effect(&self) -> (OperandTypes, Option<ValType>) {
        use Op::*;
        use ValType::*;
        let op = self.spec.op;
        let w = self.spec.width;
        let elem = match (self.spec.float, w) {
            (true, 32) => F32,
            (true, 64) => F64,
            (false, 64) => I64,
            _ => I32,
        };
        let args = match op {
            Const => OperandTypes::Zero,
            Load | LoadWideS | LoadWideU | LoadSplat | LoadZero => OperandTypes::One([I32]),
            Store | StoreLane | LoadLane => OperandTypes::Two([I32, V128]),
            Splat => OperandTypes::One([elem]),
            ReplaceLane => OperandTypes::Two([V128, elem]),
            Shl | ShrS | ShrU => OperandTypes::Two([V128, I32]),
            Bitselect => OperandTypes::Three([V128, V128, V128]),
            ExtractLane | ExtractLaneS | ExtractLaneU | Not | AnyTrue | AllTrue | Bitmask | Abs
            | Neg | Popcnt | Ceil | Floor | Trunc | Nearest | ExtendHighS | ExtendHighU
            | ExtendLowS | ExtendLowU | PairwiseS | PairwiseU | Sqrt | Demote | Promote
            | TruncF32S | TruncF32U | TruncF64S | TruncF64U | ConvertS | ConvertU => {
                OperandTypes::One([V128])
            }
            _ => OperandTypes::Two([V128, V128]),
        };
        let result = match op {
            Store | StoreLane => None,
            ExtractLane | ExtractLaneS | ExtractLaneU => Some(elem),
            AnyTrue | AllTrue | Bitmask => Some(I32),
            _ => Some(V128),
        };
        (args, result)
    }
    pub fn signature(&self) -> (Vec<ValType>, Option<ValType>) {
        let (types, result) = self.stack_effect();
        (types.as_slice().to_vec(), result)
    }
    fn access_size(&self) -> Option<usize> {
        use Op::*;
        match self.spec.op {
            LoadWideS | LoadWideU => Some(8),
            Load | Store | LoadLane | StoreLane | LoadZero | LoadSplat => {
                Some((self.spec.width / 8) as usize)
            }
            _ => None,
        }
    }
}
pub fn decode(input: &[u8]) -> Result<(Instruction, usize), CompileError> {
    let mut rest = input;
    if byte(&mut rest)? != 0xfd {
        return Err(invalid("expected SIMD 0xfd prefix"));
    }
    let code = uleb(&mut rest)?;
    let spec = table::lookup(code).ok_or_else(|| invalid("reserved SIMD subopcode"))?;
    let mut d = Instruction {
        spec,
        code,
        offset: 0,
        lane: 0,
        raw: [0; 16],
        align: 0,
    };
    if let Some(n) = d.access_size() {
        d.align = uleb(&mut rest)?;
        d.offset = uleb(&mut rest)?;
        if d.align > n.ilog2() {
            return Err(invalid("SIMD alignment exceeds natural alignment"));
        }
    }
    use Op::*;
    match spec.op {
        Const | Shuffle => {
            let immediate = rest
                .get(..16)
                .ok_or_else(|| invalid("truncated 16-byte immediate"))?;
            d.raw.copy_from_slice(immediate);
            rest = &rest[16..];
            if spec.op == Shuffle && d.raw.iter().any(|&i| i >= 32) {
                return Err(invalid("shuffle index exceeds 31"));
            }
        }
        ExtractLane | ExtractLaneU | ExtractLaneS | ReplaceLane | StoreLane | LoadLane => {
            d.lane = byte(&mut rest)?;
            if u32::from(d.lane) >= 128 / spec.width {
                return Err(invalid("lane index out of range"));
            }
        }
        _ => {}
    }
    Ok((d, input.len() - rest.len()))
}
fn validate(bytes: &[u8], sig: &FuncSig, memory: bool) -> Result<Vec<Instruction>, CompileError> {
    let mut instructions = Vec::new();
    let mut stack = sig.params.clone();
    let mut rest = bytes;
    while !rest.is_empty() {
        let (d, n) = decode(rest)?;
        rest = &rest[n..];
        if d.access_size().is_some() && !memory {
            return Err(CompileError::UnknownIndex {
                kind: "memory",
                index: 0,
            });
        }
        let (types, result) = d.stack_effect();
        for &expected in types.as_slice().iter().rev() {
            let actual = stack.pop();
            if actual != Some(expected) {
                return Err(CompileError::OperandStackTypeMismatch { expected, actual });
            }
        }
        stack.extend(result);
        instructions.push(d);
    }
    if stack != sig.results {
        return Err(invalid("SIMD block result stack disagrees with signature"));
    }
    Ok(instructions)
}
fn check_args(sig: &FuncSig, args: &[WasmVal]) -> Result<(), CompileError> {
    if sig.params.len() != args.len() {
        return Err(invalid("wrong SIMD block argument count"));
    }
    for (&expected, v) in sig.params.iter().zip(args) {
        if expected != v.val_type() {
            return Err(CompileError::OperandStackTypeMismatch {
                expected,
                actual: Some(v.val_type()),
            });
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

/// Execute a validated operand stack, consuming one fuel unit per instruction.
pub fn interpret(
    bytes: &[u8],
    sig: &FuncSig,
    args: &[WasmVal],
    has_memory: bool,
    mem: &mut [u8],
    mut fuel: u64,
) -> Result<ExecutionOutcome, CompileError> {
    let instrs = validate(bytes, sig, has_memory)?;
    check_args(sig, args)?;
    let mut stack = args.to_vec();
    for d in instrs {
        if fuel == 0 {
            return Ok(trap(TrapReason::FuelExhausted, 0));
        }
        fuel -= 1;
        let (args, _) = d.stack_effect();
        let at = stack.len() - args.as_slice().len();
        let result = scalar::eval(&d, &stack[at..], mem);
        match result {
            Ok(v) => {
                stack.truncate(at);
                stack.extend(v);
            }
            Err(reason) => return Ok(trap(reason, fuel)),
        }
    }
    Ok(ExecutionOutcome::Values {
        results: stack,
        remaining_fuel: fuel,
    })
}
#[derive(Debug)]
struct Lowered {
    op: Instruction,
    inputs: [usize; 3],
    arity: usize,
}
/// Each instruction references explicit virtual slots. Input bindings and
/// result slot numbers are fixed by validation and lowering, once per block.
#[derive(Debug)]
pub struct CompiledBlock {
    sig: FuncSig,
    steps: Vec<Lowered>,
    outputs: Vec<usize>,
    slots: usize,
}
impl CompiledBlock {
    pub fn compile(bytes: &[u8], sig: FuncSig, has_memory: bool) -> Result<Self, CompileError> {
        let instrs = validate(bytes, &sig, has_memory)?;
        let mut stack: Vec<_> = (0..sig.params.len()).collect();
        let mut slots = stack.len();
        let mut steps = Vec::new();
        for op in instrs {
            let (types, result) = op.stack_effect();
            let arity = types.as_slice().len();
            let at = stack.len() - arity;
            let mut inputs = [0; 3];
            inputs[..arity].copy_from_slice(&stack[at..]);
            stack.truncate(at);
            if result.is_some() {
                stack.push(slots);
                slots += 1;
            }
            steps.push(Lowered { op, inputs, arity });
        }
        Ok(Self {
            sig,
            steps,
            outputs: stack,
            slots,
        })
    }
    pub fn execute(
        &self,
        args: &[WasmVal],
        mem: &mut [u8],
        mut fuel: u64,
    ) -> Result<ExecutionOutcome, CompileError> {
        check_args(&self.sig, args)?;
        let mut slots = Vec::with_capacity(self.slots);
        slots.extend_from_slice(args);
        for step in &self.steps {
            if fuel == 0 {
                return Ok(trap(TrapReason::FuelExhausted, 0));
            }
            fuel -= 1;
            let mut operands = [WasmVal::I32(0); 3];
            for (i, &slot) in step.inputs[..step.arity].iter().enumerate() {
                operands[i] = slots[slot];
            }
            match scalar::eval(&step.op, &operands[..step.arity], mem) {
                Ok(v) => slots.extend(v),
                Err(reason) => return Ok(trap(reason, fuel)),
            }
        }
        Ok(ExecutionOutcome::Values {
            results: self.outputs.iter().map(|&i| slots[i]).collect(),
            remaining_fuel: fuel,
        })
    }
}
