use fcmp_abi::WasmVal;
use fcmp_instr_simd128::{Immediate, Instruction};
type Bytes = [u8; 16];
#[derive(Debug, Clone, Copy)]
enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
#[derive(Debug, Clone, Copy)]
enum Operation {
    Shuffle(Bytes),
    Swizzle,
    Bitmask,
    Q15,
    Dot,
    MinMax { max: bool },
    Saturate { signed: bool, subtract: bool },
    Compare(Compare, bool),
    Shift { left: bool, signed: bool },
    Narrow(bool),
    Extend { signed: bool, high: bool, mul: bool },
    Pair(bool),
}
#[derive(Debug, Clone, Copy)]
pub(super) struct Kernel {
    bytes: usize,
    op: Operation,
}
fn word(v: &Bytes, n: usize, i: usize) -> u64 {
    let mut b = [0; 8];
    b[..n].copy_from_slice(&v[i * n..(i + 1) * n]);
    u64::from_le_bytes(b)
}
fn number(x: u64, n: usize, signed: bool) -> i128 {
    if signed {
        let shift = 64 - n * 8;
        i128::from(((x << shift) as i64) >> shift)
    } else {
        i128::from(x)
    }
}
fn pack(n: usize, mut f: impl FnMut(usize) -> u64) -> Bytes {
    let mut out = [0; 16];
    for (i, d) in out.chunks_exact_mut(n).enumerate() {
        d.copy_from_slice(&f(i).to_le_bytes()[..n]);
    }
    out
}
fn sat(x: i128, n: usize, signed: bool) -> u64 {
    let top = 1_i128 << (n * 8 - usize::from(signed));
    let low = if signed { -top } else { 0 };
    x.clamp(low, top - 1) as u64
}
impl Kernel {
    /// Dispatch once when translating the validated wire instruction.
    pub(super) fn lower(d: &Instruction) -> Option<Self> {
        let (shape, name) = d.mnemonic().split_once('.')?;
        let bytes = match shape {
            "i8x16" => 1,
            "i16x8" => 2,
            "i32x4" | "f32x4" => 4,
            "i64x2" | "f64x2" => 8,
            _ => return None,
        };
        let signed = name.ends_with("_s");
        let op = match name {
            "swizzle" => Operation::Swizzle,
            "shuffle" => {
                if let Immediate::Shuffle(mask) = d.immediate() {
                    Operation::Shuffle(mask)
                } else {
                    return None;
                }
            }
            "q15mulr_sat_s" => Operation::Q15,
            "dot_i16x8_s" => Operation::Dot,
            "bitmask" => Operation::Bitmask,
            "pmin" | "pmax" => Operation::MinMax {
                max: name == "pmax",
            },
            "add_sat_s" | "add_sat_u" | "sub_sat_s" | "sub_sat_u" => Operation::Saturate {
                signed,
                subtract: name.starts_with("sub"),
            },
            "shl" | "shr_s" | "shr_u" => Operation::Shift {
                left: name == "shl",
                signed,
            },
            _ if name.starts_with("narrow_") => Operation::Narrow(signed),
            _ if name.starts_with("extadd_pairwise_") => Operation::Pair(signed),
            _ if name.starts_with("extmul_") || name.starts_with("extend_") => Operation::Extend {
                signed,
                high: name.contains("_high_"),
                mul: name.starts_with("extmul"),
            },
            _ if shape.starts_with('i') => {
                let base = name
                    .strip_suffix("_s")
                    .or_else(|| name.strip_suffix("_u"))
                    .unwrap_or(name);
                Operation::Compare(
                    match base {
                        "eq" => Compare::Eq,
                        "ne" => Compare::Ne,
                        "lt" => Compare::Lt,
                        "le" => Compare::Le,
                        "gt" => Compare::Gt,
                        "ge" => Compare::Ge,
                        _ => return None,
                    },
                    signed,
                )
            }
            _ => return None,
        };
        Some(Self { bytes, op })
    }
    /// Operands have been checked against the decoded SIMD signature.
    pub(super) fn evaluate(self, args: &[WasmVal]) -> WasmVal {
        let WasmVal::V128(a) = args[0] else {
            unreachable!("validated vector input")
        };
        let b = match args.get(1) {
            Some(WasmVal::V128(v)) => *v,
            _ => [0; 16],
        };
        let n = self.bytes;
        let lanes = 16 / n;
        if matches!(self.op, Operation::Bitmask) {
            let bits = (0..lanes).fold(0, |bits, i| {
                bits | ((u32::from(a[(i + 1) * n - 1]) >> 7) << i)
            });
            return WasmVal::I32(bits);
        }
        let data = match self.op {
            Operation::Shuffle(m) => m.map(|j| {
                if j < 16 {
                    a[j as usize]
                } else {
                    b[j as usize - 16]
                }
            }),
            Operation::Swizzle => b.map(|j| a.get(j as usize).copied().unwrap_or(0)),
            Operation::Shift { left, signed } => {
                let WasmVal::I32(shift) = args[1] else {
                    unreachable!("validated shift count")
                };
                let shift = shift % (n as u32 * 8);
                pack(n, |i| {
                    let x = word(&a, n, i);
                    if left {
                        x << shift
                    } else {
                        (number(x, n, signed) >> shift) as u64
                    }
                })
            }
            Operation::Extend { signed, high, mul } => pack(n, |i| {
                let j = i + if high { lanes } else { 0 };
                let x = number(word(&a, n / 2, j), n / 2, signed);
                if mul {
                    (x * number(word(&b, n / 2, j), n / 2, signed)) as u64
                } else {
                    x as u64
                }
            }),
            Operation::Pair(signed) => pack(n, |i| {
                let j = 2 * i;
                let half = n / 2;
                (number(word(&a, half, j), half, signed)
                    + number(word(&a, half, j + 1), half, signed)) as u64
            }),
            Operation::Narrow(signed) => pack(n, |i| {
                let count = lanes / 2;
                let input = if i < count { &a } else { &b };
                sat(
                    number(word(input, 2 * n, i % count), 2 * n, true),
                    n,
                    signed,
                )
            }),
            Operation::Dot => pack(4, |i| {
                let j = 2 * i;
                let prod = |k| number(word(&a, 2, k), 2, true) * number(word(&b, 2, k), 2, true);
                (prod(j) + prod(j + 1)) as u64
            }),
            Operation::Q15 => pack(2, |i| {
                let product = number(word(&a, 2, i), 2, true) * number(word(&b, 2, i), 2, true);
                sat((product + (1 << 14)) >> 15, 2, true)
            }),
            Operation::Saturate { signed, subtract } => pack(n, |i| {
                let x = number(word(&a, n, i), n, signed);
                let y = number(word(&b, n, i), n, signed);
                sat(if subtract { x - y } else { x + y }, n, signed)
            }),
            Operation::Compare(op, signed) => pack(n, |i| {
                let x = number(word(&a, n, i), n, signed);
                let y = number(word(&b, n, i), n, signed);
                let yes = match op {
                    Compare::Eq => x == y,
                    Compare::Ne => x != y,
                    Compare::Lt => x < y,
                    Compare::Le => x <= y,
                    Compare::Gt => x > y,
                    Compare::Ge => x >= y,
                };
                if yes {
                    u64::MAX
                } else {
                    0
                }
            }),
            Operation::MinMax { max } => pack(n, |i| {
                let x = word(&a, n, i);
                let y = word(&b, n, i);
                let lt = |first, second| {
                    if n == 4 {
                        f32::from_bits(first as u32) < f32::from_bits(second as u32)
                    } else {
                        f64::from_bits(first) < f64::from_bits(second)
                    }
                };
                if (max && lt(x, y)) || (!max && lt(y, x)) {
                    y
                } else {
                    x
                }
            }),
            Operation::Bitmask => unreachable!("scalar result handled above"),
        };
        WasmVal::V128(data)
    }
}
