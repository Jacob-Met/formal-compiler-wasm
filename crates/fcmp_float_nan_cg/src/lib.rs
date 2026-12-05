//! Native conversion leaves extracted from validated, straight-line Wasm SSA.
//! AMD64 uses the integer selector's slots/status/fuel ABI. A64 accepts
//! the IEEE word in X0, returns bits in X0, status in W1 and fuel in X16.
//! Floating-point exceptions are masked as in a normal Wasm execution context.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, ValType};
use fcmp_ir_interp::{FuncIr, Opcode, Program, Terminator};
pub use fcmp_isel_x64_alu::decode_outcome as decode_x64_outcome;
mod arm64;
mod x64;

type Result<T> = std::result::Result<T, CompileError>;
fn invalid(s: &str) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct Conversion {
    f64_input: bool,
    wide: bool,
    signed: bool,
    saturate: bool,
}
impl Conversion {
    pub fn decode(op: u8, sub: Option<u32>) -> Result<Self> {
        let (code, saturate) = match (op, sub) {
            (0xa8..=0xab, None) => ((op - 0xa8) as u32, false),
            (0xae..=0xb1, None) => ((op - 0xae + 4) as u32, false),
            (0xfc, Some(i @ 0..=7)) => (i, true),
            _ => return Err(invalid("expected a Wasm trunc or trunc_sat instruction")),
        };
        Ok(Self {
            wide: code & 4 != 0,
            f64_input: code & 2 != 0,
            signed: code & 1 == 0,
            saturate,
        })
    }
    pub fn input(self) -> ValType {
        if self.f64_input {
            ValType::F64
        } else {
            ValType::F32
        }
    }
    pub fn output(self) -> ValType {
        if self.wide {
            ValType::I64
        } else {
            ValType::I32
        }
    }
    fn fraction(self) -> u32 {
        if self.f64_input {
            52
        } else {
            23
        }
    }
    fn bias(self) -> u32 {
        if self.f64_input {
            1023
        } else {
            127
        }
    }
    fn power(self, exponent: u32) -> u64 {
        u64::from(self.bias() + exponent) << self.fraction()
    }
    fn infinity(self) -> u64 {
        u64::from(2 * self.bias() + 1) << self.fraction()
    }
    fn sign(self) -> u32 {
        if self.f64_input {
            63
        } else {
            31
        }
    }
    fn width(self) -> u32 {
        if self.wide {
            64
        } else {
            32
        }
    }
    fn positive_limit(self) -> u64 {
        self.power(self.width() - u32::from(self.signed))
    }
    /// Magnitude of the first invalid negative encoding. Truncation permits
    /// (-1,0) for unsigned targets and (MIN-1,MIN] for signed targets.
    fn negative_limit(self) -> u64 {
        if !self.signed {
            return self.power(0);
        }
        let exponent = self.width() - 1;
        self.power(exponent) + (1u64 << self.fraction().saturating_sub(exponent))
    }
    fn maximum(self) -> u64 {
        if self.signed {
            (1u64 << (self.width() - 1)) - 1
        } else if self.wide {
            u64::MAX
        } else {
            u32::MAX.into()
        }
    }
}

#[derive(Debug, Clone)]
pub struct Leaf {
    pub function_index: u32,
    pub conversion: Conversion,
    through_conversion: u64,
    after_conversion: u64,
}

/// Reject unsupported graphs after whole-module validation. Each accepted leaf
/// returns the result of one conversion of its argument, with all original
/// source charges (including silent local copies and the final end) intact.
pub fn compile(bytes: &[u8]) -> Result<Vec<Leaf>> {
    Program::compile(bytes)?
        .functions
        .iter()
        .map(lower)
        .collect()
}
fn lower(f: &FuncIr) -> Result<Leaf> {
    let [argument] = f.arguments[..] else {
        return Err(invalid("expected one IEEE argument"));
    };
    let mut block = f.entry;
    let mut ticks = 0;
    let mut selected = None;
    for _ in 0..f.blocks.len() {
        let b = f
            .blocks
            .get(block)
            .ok_or_else(|| invalid("missing conversion block"))?;
        if !b.parameters.is_empty() {
            return Err(invalid("conversion leaf contains a phi"));
        }
        for st in &b.steps {
            ticks += 1;
            if let Some(node) = &st.op {
                let Opcode::Scalar(i) = &node.opcode else {
                    return Err(invalid("unsupported SIMD in conversion leaf"));
                };
                if matches!(i.opcode, 0x01 | 0x1a) {
                    continue;
                }
                let op = Conversion::decode(i.opcode, i.subopcode)?;
                let [result] = node.outputs[..] else {
                    return Err(invalid("conversion needs one result"));
                };
                if selected.is_some()
                    || node.inputs != [argument]
                    || f.signature.params != [op.input()]
                    || f.signature.results != [op.output()]
                {
                    return Err(invalid("unsupported conversion data flow"));
                }
                selected = Some((op, result, ticks));
            }
        }
        match &b.terminator {
            Terminator::Jump(e) if e.arguments.is_empty() => block = e.target,
            Terminator::Return(values) => {
                let (conversion, result, through_conversion) =
                    selected.ok_or_else(|| invalid("missing conversion"))?;
                if values != &[result] {
                    return Err(invalid("conversion is not returned"));
                }
                return Ok(Leaf {
                    function_index: f.function_index,
                    conversion,
                    through_conversion,
                    after_conversion: ticks - through_conversion,
                });
            }
            _ => return Err(invalid("unsupported conversion control flow")),
        }
    }
    Err(invalid("cyclic conversion leaf"))
}
