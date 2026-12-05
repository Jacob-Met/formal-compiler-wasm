use super::*;
use TrapReason::{IntegerConversionOverflow, IntegerDivideByZero};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AluError {
    Compile(CompileError),
    Trap(TrapReason),
}

// Values are borrowed until the operation succeeds, including on underflow.
struct Operands<'a> {
    rest: &'a [WasmVal],
}
macro_rules! accessor {
    ($name:ident,$ty:ty,$variant:ident,$kind:ident) => {
        fn $name(&mut self) -> Result<$ty, AluError> {
            if let Some((&WasmVal::$variant(v), rest)) = self.rest.split_last() {
                self.rest = rest;
                Ok(v)
            } else {
                Err(AluError::Compile(CompileError::OperandStackTypeMismatch {
                    expected: ValType::$kind,
                    actual: self.rest.last().map(WasmVal::val_type),
                }))
            }
        }
    };
}
impl Operands<'_> {
    accessor!(u32, u32, I32, I32);
    accessor!(u64, u64, I64, I64);
    accessor!(f32bits, u32, F32Bits, F32);
    accessor!(f64bits, u64, F64Bits, F64);
    fn f32(&mut self) -> Result<f32, AluError> {
        self.f32bits().map(f32::from_bits)
    }
    fn f64(&mut self) -> Result<f64, AluError> {
        self.f64bits().map(f64::from_bits)
    }
}

macro_rules! integer_ops {
    ($compare:ident,$op:ident,$u:ty,$s:ty) => {
        fn $compare(code: u8, a: $u, b: $u) -> bool {
            match code {
                0 => a == b,
                1 => a != b,
                2 => (a as $s) < (b as $s),
                3 => a < b,
                4 => (a as $s) > (b as $s),
                5 => a > b,
                6 => (a as $s) <= (b as $s),
                7 => a <= b,
                8 => (a as $s) >= (b as $s),
                _ => a >= b,
            }
        }
        fn $op(code: u8, a: $u, b: $u) -> Result<$u, AluError> {
            let x = a as $s;
            let y = b as $s;
            Ok(match code {
                0 => a.wrapping_add(b),
                1 => a.wrapping_sub(b),
                2 => a.wrapping_mul(b),
                3..=6 if b == 0 => return Err(AluError::Trap(IntegerDivideByZero)),
                3 => x
                    .checked_div(y)
                    .ok_or(AluError::Trap(IntegerConversionOverflow))? as $u,
                4 => a / b,
                5 => x.wrapping_rem(y) as $u,
                6 => a % b,
                7 => a & b,
                8 => a | b,
                9 => a ^ b,
                10 => a.wrapping_shl(b as u32),
                11 => x.wrapping_shr(b as u32) as $u,
                12 => a.wrapping_shr(b as u32),
                13 => a.rotate_left(b as u32),
                _ => a.rotate_right(b as u32),
            })
        }
    };
}
integer_ops!(cmp32, int32, u32, i32);
integer_ops!(cmp64, int64, u64, i64);

fn float_compare<T: PartialOrd>(code: u8, a: T, b: T) -> bool {
    match code {
        0 => a == b,
        1 => a != b,
        2 => a < b,
        3 => a > b,
        4 => a <= b,
        _ => a >= b,
    }
}

macro_rules! float_ops {
    ($op:ident,$read:ident,$float:ty,$variant:ident) => {
        fn $op(code: u8, input: &mut Operands) -> Result<WasmVal, AluError> {
            let b = input.$read()?;
            let result = match code {
                // Sign-only operations preserve the NaN payload and signaling bit.
                0 => return Ok(WasmVal::$variant(b.abs().to_bits())),
                1 => return Ok(WasmVal::$variant((-b).to_bits())),
                2 => b.ceil(),
                3 => b.floor(),
                4 => b.trunc(),
                5 => b.round_ties_even(),
                6 => b.sqrt(),
                _ => {
                    let a = input.$read()?;
                    match code {
                        7 => a + b,
                        8 => a - b,
                        9 => a * b,
                        10 => a / b,
                        11 | 12 if a.is_nan() || b.is_nan() => <$float>::NAN,
                        11 | 12 if a == 0.0 && b == 0.0 => {
                            let bits = if code == 11 {
                                a.to_bits() | b.to_bits()
                            } else {
                                a.to_bits() & b.to_bits()
                            };
                            <$float>::from_bits(bits)
                        }
                        11 => a.min(b),
                        12 => a.max(b),
                        _ => return Ok(WasmVal::$variant(a.copysign(b).to_bits())),
                    }
                }
            };
            Ok(WasmVal::$variant(result.to_bits()).canonicalize_nan())
        }
    };
}
float_ops!(float32, f32, f32, F32Bits);
float_ops!(float64, f64, f64, F64Bits);

fn convert_float(n: f64, wide: bool, signed: bool, saturate: bool) -> Result<WasmVal, AluError> {
    let t = n.trunc();
    // All powers of two are exactly representable. Test the truncated value:
    // (-1,0) maps to unsigned zero and the signed minimum is inclusive.
    let limit = match (wide, signed) {
        (false, true) => 2147483648.0,
        (false, false) => 4294967296.0,
        (true, true) => 9223372036854775808.0,
        (true, false) => 18446744073709551616.0,
    };
    let lower = if signed { -limit } else { 0.0 };
    if !saturate && !(t >= lower && t < limit) {
        return Err(AluError::Trap(IntegerConversionOverflow));
    }
    Ok(match (wide, signed) {
        (false, true) => WasmVal::I32((t as i32) as u32),
        (false, false) => WasmVal::I32(t as u32),
        (true, true) => WasmVal::I64((t as i64) as u64),
        (true, false) => WasmVal::I64(t as u64),
    })
}

/// Execute a decoded scalar numeric operation against its operand stack.
/// Compile errors and runtime traps leave the complete input stack intact.
pub fn evaluate(i: &Instruction, stack: &mut Vec<WasmVal>) -> Result<(), AluError> {
    use WasmVal::*;
    let op = i.opcode;
    if i.immediate != Immediate::None || (op != 0xfc && i.subopcode.is_some()) {
        return Err(AluError::Compile(invalid("unexpected numeric immediate")));
    }
    let mut input = Operands { rest: stack };
    let out = match op {
        0x45 => I32((input.u32()? == 0) as u32),
        0x46..=0x4f => {
            let b = input.u32()?;
            I32(cmp32(op - 0x46, input.u32()?, b) as u32)
        }
        0x50 => I32((input.u64()? == 0) as u32),
        0x51..=0x5a => {
            let b = input.u64()?;
            I32(cmp64(op - 0x51, input.u64()?, b) as u32)
        }
        0x5b..=0x60 => {
            let b = input.f32()?;
            I32(float_compare(op - 0x5b, input.f32()?, b) as u32)
        }
        0x61..=0x66 => {
            let b = input.f64()?;
            I32(float_compare(op - 0x61, input.f64()?, b) as u32)
        }
        0x67 => I32(input.u32()?.leading_zeros()),
        0x68 => I32(input.u32()?.trailing_zeros()),
        0x69 => I32(input.u32()?.count_ones()),
        0x6a..=0x78 => {
            let b = input.u32()?;
            I32(int32(op - 0x6a, input.u32()?, b)?)
        }
        0x79 => I64(input.u64()?.leading_zeros().into()),
        0x7a => I64(input.u64()?.trailing_zeros().into()),
        0x7b => I64(input.u64()?.count_ones().into()),
        0x7c..=0x8a => {
            let b = input.u64()?;
            I64(int64(op - 0x7c, input.u64()?, b)?)
        }
        0x8b..=0x98 => float32(op - 0x8b, &mut input)?,
        0x99..=0xa6 => float64(op - 0x99, &mut input)?,
        0xa7 => I32(input.u64()? as u32),
        0xa8..=0xab | 0xae..=0xb1 | 0xfc => {
            let n = match op {
                0xa8..=0xab => u32::from(op - 0xa8),
                0xae..=0xb1 => u32::from(op - 0xae) + 4,
                _ => i
                    .subopcode
                    .filter(|s| *s <= 7)
                    .ok_or_else(|| AluError::Compile(invalid("unknown saturating conversion")))?,
            };
            let v = if n & 2 == 0 {
                f64::from(input.f32()?)
            } else {
                input.f64()?
            };
            convert_float(v, n >= 4, n & 1 == 0, op == 0xfc)?
        }
        0xac => I64(input.u32()? as i32 as i64 as u64),
        0xad => I64(input.u32()?.into()),
        0xb2 => F32Bits((input.u32()? as i32 as f32).to_bits()),
        0xb3 => F32Bits((input.u32()? as f32).to_bits()),
        0xb4 => F32Bits((input.u64()? as i64 as f32).to_bits()),
        0xb5 => F32Bits((input.u64()? as f32).to_bits()),
        0xb6 => F32Bits((input.f64()? as f32).to_bits()).canonicalize_nan(),
        0xb7 => F64Bits((input.u32()? as i32 as f64).to_bits()),
        0xb8 => F64Bits((input.u32()? as f64).to_bits()),
        0xb9 => F64Bits((input.u64()? as i64 as f64).to_bits()),
        0xba => F64Bits((input.u64()? as f64).to_bits()),
        0xbb => F64Bits(f64::from(input.f32()?).to_bits()).canonicalize_nan(),
        0xbc => I32(input.f32bits()?),
        0xbd => I64(input.f64bits()?),
        0xbe => F32Bits(input.u32()?),
        0xbf => F64Bits(input.u64()?),
        0xc0 => I32(input.u32()? as i8 as i32 as u32),
        0xc1 => I32(input.u32()? as i16 as i32 as u32),
        0xc2 => I64(input.u64()? as i8 as i64 as u64),
        0xc3 => I64(input.u64()? as i16 as i64 as u64),
        0xc4 => I64(input.u64()? as i32 as i64 as u64),
        _ => return Err(AluError::Compile(invalid("not a scalar numeric operation"))),
    };
    let remaining = input.rest.len();
    stack.truncate(remaining);
    stack.push(out);
    Ok(())
}
