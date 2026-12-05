//! Bounded symbolic counterexample search. Integer arithmetic/bitwise/shift
//! and comparison predicates are reduced ordered Boolean decision diagrams
//! built from bit-vector circuits. Floating classes and integer division use
//! exact finite decision tables. A model is only a witness candidate: audit
//! must replay it on the native compiler and independent bytecode interpreter.
//! Absence of a model is never an equivalence proof over unrestricted inputs.
use crate::catalog::{Kind, Mutant};
use fcmp_abi::{ValType, WasmVal};
use std::collections::HashMap;
type Bit = usize;
#[derive(Clone, Copy)]
struct Node {
    var: u16,
    lo: Bit,
    hi: Bit,
}
struct Bdd {
    nodes: Vec<Node>,
    unique: HashMap<(u16, Bit, Bit), Bit>,
    cache: HashMap<(u8, Bit, Bit), Bit>,
}
impl Bdd {
    fn new() -> Self {
        Self {
            nodes: vec![
                Node {
                    var: u16::MAX,
                    lo: 0,
                    hi: 0
                };
                2
            ],
            unique: HashMap::new(),
            cache: HashMap::new(),
        }
    }
    fn node(&mut self, var: u16, lo: Bit, hi: Bit) -> Bit {
        if lo == hi {
            return lo;
        }
        if let Some(&n) = self.unique.get(&(var, lo, hi)) {
            return n;
        }
        let n = self.nodes.len();
        self.nodes.push(Node { var, lo, hi });
        self.unique.insert((var, lo, hi), n);
        n
    }
    fn var(&mut self, v: u16) -> Bit {
        self.node(v, 0, 1)
    }
    fn apply(&mut self, op: u8, mut a: Bit, mut b: Bit) -> Bit {
        if a > b {
            std::mem::swap(&mut a, &mut b)
        }
        if a < 2 && b < 2 {
            return match op {
                0 => a & b,
                1 => a | b,
                _ => a ^ b,
            };
        }
        if let Some(&v) = self.cache.get(&(op, a, b)) {
            return v;
        }
        let x = self.nodes[a];
        let y = self.nodes[b];
        let v = x.var.min(y.var);
        let (al, ah) = if x.var == v { (x.lo, x.hi) } else { (a, a) };
        let (bl, bh) = if y.var == v { (y.lo, y.hi) } else { (b, b) };
        let low = self.apply(op, al, bl);
        let high = self.apply(op, ah, bh);
        let out = self.node(v, low, high);
        self.cache.insert((op, a, b), out);
        out
    }
    fn and(&mut self, a: Bit, b: Bit) -> Bit {
        self.apply(0, a, b)
    }
    fn or(&mut self, a: Bit, b: Bit) -> Bit {
        self.apply(1, a, b)
    }
    fn xor(&mut self, a: Bit, b: Bit) -> Bit {
        self.apply(2, a, b)
    }
    fn not(&mut self, a: Bit) -> Bit {
        self.xor(a, 1)
    }
    fn select(&mut self, c: Bit, t: Bit, f: Bit) -> Bit {
        let a = self.and(c, t);
        let nc = self.not(c);
        let b = self.and(nc, f);
        self.or(a, b)
    }
    fn pick(&self, mut root: Bit, count: usize) -> Option<Vec<bool>> {
        if root == 0 {
            return None;
        }
        let mut assignment = vec![false; count];
        while root > 1 {
            let n = self.nodes[root];
            if n.lo != 0 {
                root = n.lo
            } else {
                assignment[n.var as usize] = true;
                root = n.hi
            }
        }
        Some(assignment)
    }
    fn equal(&mut self, a: &[Bit], b: &[Bit]) -> Bit {
        let mut different = 0;
        for (&x, &y) in a.iter().zip(b) {
            let t = self.xor(x, y);
            different = self.or(different, t)
        }
        self.not(different)
    }
    fn add(&mut self, a: &[Bit], b: &[Bit]) -> Vec<Bit> {
        let mut carry = 0;
        let mut out = Vec::new();
        for (&x, &y) in a.iter().zip(b) {
            let t = self.xor(x, y);
            out.push(self.xor(t, carry));
            let xy = self.and(x, y);
            let tc = self.and(t, carry);
            carry = self.or(xy, tc);
        }
        out
    }
    fn neg(&mut self, a: &[Bit]) -> Vec<Bit> {
        let flipped: Vec<_> = a.iter().map(|x| self.not(*x)).collect();
        self.add(&flipped, &constant(1, a.len()))
    }
    fn sub(&mut self, a: &[Bit], b: &[Bit]) -> Vec<Bit> {
        let n = self.neg(b);
        self.add(a, &n)
    }
    fn less(&mut self, a: &[Bit], b: &[Bit], signed: bool) -> Bit {
        let mut lt = 0;
        for (&x, &y) in a.iter().zip(b) {
            let nx = self.not(x);
            let xy = self.and(nx, y);
            let diff = self.xor(x, y);
            let equal = self.not(diff);
            let tail = self.and(equal, lt);
            lt = self.or(xy, tail);
        }
        if signed {
            let sa = a[a.len() - 1];
            let sb = b[b.len() - 1];
            let sign_diff = self.xor(sa, sb);
            self.select(sign_diff, sa, lt)
        } else {
            lt
        }
    }
    fn multiply(&mut self, a: &[Bit], b: &[Bit]) -> Vec<Bit> {
        let n = a.len();
        let mut out = vec![0; n];
        for i in 0..n {
            let mut row = vec![0; n];
            for j in i..n {
                row[j] = self.and(a[j - i], b[i])
            }
            out = self.add(&out, &row);
        }
        out
    }
    fn shift(&mut self, a: &[Bit], b: &[Bit], op: u8) -> Vec<Bit> {
        let n = a.len();
        let mut out = a.to_vec();
        for (stage, &condition) in b.iter().take(n.trailing_zeros() as usize).enumerate() {
            let distance = 1usize << stage;
            let mut shifted = vec![0; n];
            for i in 0..n {
                shifted[i] = match op {
                    0x74 => {
                        if i >= distance {
                            out[i - distance]
                        } else {
                            0
                        }
                    }
                    0x75 => {
                        if i + distance < n {
                            out[i + distance]
                        } else {
                            out[n - 1]
                        }
                    }
                    0x76 => {
                        if i + distance < n {
                            out[i + distance]
                        } else {
                            0
                        }
                    }
                    0x77 => out[(i + n - distance) % n],
                    _ => out[(i + distance) % n],
                };
            }
            out = (0..n)
                .map(|i| self.select(condition, shifted[i], out[i]))
                .collect();
        }
        out
    }
    fn operation(&mut self, mut op: u8, a: &[Bit], b: &[Bit]) -> Option<Vec<Bit>> {
        if a.len() == 64 {
            op = if op < 0x60 { op - 0x0b } else { op - 0x12 }
        }
        Some(match op {
            0x6a => self.add(a, b),
            0x6b => self.sub(a, b),
            0x6c => self.multiply(a, b),
            0x71..=0x73 => a
                .iter()
                .zip(b)
                .map(|(&x, &y)| match op {
                    0x71 => self.and(x, y),
                    0x72 => self.or(x, y),
                    _ => self.xor(x, y),
                })
                .collect(),
            0x74..=0x78 => self.shift(a, b, op),
            0x48..=0x4f => {
                let signed = op % 2 == 0;
                let value = match op {
                    0x48 | 0x49 => self.less(a, b, signed),
                    0x4a | 0x4b => self.less(b, a, signed),
                    0x4c | 0x4d => {
                        let v = self.less(b, a, signed);
                        self.not(v)
                    }
                    _ => {
                        let v = self.less(a, b, signed);
                        self.not(v)
                    }
                };
                let mut v = vec![0; 32];
                v[0] = value;
                v
            }
            _ => return None,
        })
    }
}
fn constant(v: u64, width: usize) -> Vec<Bit> {
    (0..width).map(|i| ((v >> i) & 1) as Bit).collect()
}
fn integer(bits: &[bool], slot: usize, width: usize) -> u64 {
    let low = (0..4).fold(0u64, |x, k| x | ((bits[slot * 4 + k] as u64) << k));
    let sign = low & 8 != 0;
    let value = if sign { low | !15 } else { low };
    if width == 32 {
        value as u32 as u64
    } else {
        value
    }
}
const FP32: [u32; 16] = [
    0, 0x80000000, 0x3f800000, 0xbf800000, 0x40000000, 0xc0000000, 0x3f000000, 0xbf000000,
    0x7f800000, 0xff800000, 0x7fc00000, 1, 0x80000001, 0x7f7fffff, 0x00800000, 0xff7fffff,
];
const FP64: [u64; 16] = [
    0,
    0x8000000000000000,
    0x3ff0000000000000,
    0xbff0000000000000,
    0x4000000000000000,
    0xc000000000000000,
    0x3fe0000000000000,
    0xbfe0000000000000,
    0x7ff0000000000000,
    0xfff0000000000000,
    0x7ff8000000000000,
    1,
    0x8000000000000001,
    0x7fefffffffffffff,
    0x0010000000000000,
    0xffefffffffffffff,
];
fn arguments(spec: &Mutant, bits: &[bool]) -> Vec<WasmVal> {
    (0..spec.signature().params.len())
        .map(|slot| {
            let k = (0..4).fold(0usize, |x, j| x | ((bits[slot * 4 + j] as usize) << j));
            match spec.ty {
                ValType::I32 => WasmVal::I32(integer(bits, slot, 32) as u32),
                ValType::I64 => WasmVal::I64(integer(bits, slot, 64)),
                ValType::F32 => WasmVal::F32Bits(FP32[k]),
                ValType::F64 => WasmVal::F64Bits(FP64[k]),
                _ => unreachable!(),
            }
        })
        .collect()
}
#[derive(Clone, Debug)]
pub struct Model {
    pub arguments: Vec<WasmVal>,
    pub decision_nodes: usize,
    pub variables: usize,
    pub circuit: bool,
}
fn float_bits(op: u8, a: WasmVal, b: WasmVal) -> WasmVal {
    match (a, b) {
        (WasmVal::F32Bits(x), WasmVal::F32Bits(y)) => {
            let (a, b) = (f32::from_bits(x), f32::from_bits(y));
            let bits = match op {
                0x92 => (a + b).to_bits(),
                0x93 => (a - b).to_bits(),
                0x94 => (a * b).to_bits(),
                0x95 => (a / b).to_bits(),
                0x96 | 0x97 => {
                    if a.is_nan() || b.is_nan() {
                        0x7fc00000
                    } else if a == b {
                        if op == 0x96 {
                            x | y
                        } else {
                            x & y
                        }
                    } else if op == 0x96 {
                        a.min(b).to_bits()
                    } else {
                        a.max(b).to_bits()
                    }
                }
                _ => unreachable!(),
            };
            WasmVal::F32Bits(bits)
        }
        (WasmVal::F64Bits(x), WasmVal::F64Bits(y)) => {
            let (a, b) = (f64::from_bits(x), f64::from_bits(y));
            let bits = match op {
                0xa0 => (a + b).to_bits(),
                0xa1 => (a - b).to_bits(),
                0xa2 => (a * b).to_bits(),
                0xa3 => (a / b).to_bits(),
                0xa4 | 0xa5 => {
                    if a.is_nan() || b.is_nan() {
                        0x7ff8000000000000
                    } else if a == b {
                        if op == 0xa4 {
                            x | y
                        } else {
                            x & y
                        }
                    } else if op == 0xa4 {
                        a.min(b).to_bits()
                    } else {
                        a.max(b).to_bits()
                    }
                }
                _ => unreachable!(),
            };
            WasmVal::F64Bits(bits)
        }
        _ => unreachable!(),
    }
}
fn same_float(a: WasmVal, b: WasmVal) -> bool {
    match (a, b) {
        (WasmVal::F32Bits(x), WasmVal::F32Bits(y)) => {
            (f32::from_bits(x).is_nan() && f32::from_bits(y).is_nan()) || x == y
        }
        (WasmVal::F64Bits(x), WasmVal::F64Bits(y)) => {
            (f64::from_bits(x).is_nan() && f64::from_bits(y).is_nan()) || x == y
        }
        _ => false,
    }
}
fn division(op: u8, a: WasmVal, b: WasmVal) -> Option<u64> {
    let (x, y, width) = match (a, b) {
        (WasmVal::I32(x), WasmVal::I32(y)) => (x as u64, y as u64, 32),
        (WasmVal::I64(x), WasmVal::I64(y)) => (x, y, 64),
        _ => unreachable!(),
    };
    if y == 0 {
        return None;
    }
    let op = if width == 64 { op - 0x12 } else { op };
    let (sx, sy) = if width == 32 {
        (x as u32 as i32 as i64, y as u32 as i32 as i64)
    } else {
        (x as i64, y as i64)
    };
    let v = match op {
        0x6d => sx.checked_div(sy)? as u64,
        0x6e => x / y,
        0x6f => (if sy == -1 { 0 } else { sx % sy }) as u64,
        0x70 => x % y,
        _ => unreachable!(),
    };
    Some(if width == 32 { v as u32 as u64 } else { v })
}
fn finite_diff(spec: &Mutant, bits: &[bool]) -> bool {
    let args = arguments(spec, bits);
    match spec.kind {
        Kind::Binary { from, to } => match spec.ty {
            ValType::F32 | ValType::F64 => !same_float(
                float_bits(from, args[0], args[1]),
                float_bits(to, args[0], args[1]),
            ),
            _ => division(from, args[0], args[1]) != division(to, args[0], args[1]),
        },
        Kind::SelfConstant { from, bits } => {
            let value = if spec.ty == ValType::F32 {
                WasmVal::F32Bits(bits as u32)
            } else {
                WasmVal::F64Bits(bits)
            };
            !same_float(float_bits(from, args[0], args[0]), value)
        }
        _ => unreachable!(),
    }
}
fn table(bdd: &mut Bdd, spec: &Mutant, at: usize, bits: &mut [bool]) -> Bit {
    if at == bits.len() {
        return finite_diff(spec, bits) as Bit;
    }
    bits[at] = false;
    let low = table(bdd, spec, at + 1, bits);
    bits[at] = true;
    let high = table(bdd, spec, at + 1, bits);
    bdd.node(at as u16, low, high)
}
pub fn search(spec: &Mutant) -> Option<Model> {
    let count = spec.signature().params.len() * 4;
    let width = if spec.ty == ValType::I64 { 64 } else { 32 };
    let mut b = Bdd::new();
    let vectors: Vec<Vec<Bit>> = (0..spec.signature().params.len())
        .map(|slot| {
            let nibble: Vec<_> = (0..4).map(|k| b.var((slot * 4 + k) as u16)).collect();
            (0..width)
                .map(|k| if k < 4 { nibble[k] } else { nibble[3] })
                .collect()
        })
        .collect();
    let x = &vectors[0];
    let mut circuit = true;
    let root = match spec.kind {
        Kind::Binary { from, to } if matches!(spec.ty, ValType::I32 | ValType::I64) => {
            if let (Some(a), Some(z)) = (
                b.operation(from, x, &vectors[1]),
                b.operation(to, x, &vectors[1]),
            ) {
                let equal = b.equal(&a, &z);
                b.not(equal)
            } else {
                circuit = false;
                table(&mut b, spec, 0, &mut vec![false; count])
            }
        }
        Kind::Binary { .. } | Kind::SelfConstant { .. } => {
            circuit = false;
            table(&mut b, spec, 0, &mut vec![false; count])
        }
        Kind::UnmaskedShift => {
            let op = if width == 64 { 0x86 } else { 0x74 };
            let original = b.operation(op, x, &vectors[1])?;
            let valid = b.less(&vectors[1], &constant(width as u64, width), false);
            let changed: Vec<_> = original.iter().map(|&v| b.apply(0, valid, v)).collect();
            let equal = b.equal(&original, &changed);
            b.not(equal)
        }
        Kind::PowerTwoDivisionAsShift => {
            let op = if width == 64 { 0x87 } else { 0x75 };
            let mut bias = vec![0; width];
            bias[0] = x[width - 1];
            let rounded = b.add(x, &bias);
            let original = b.operation(op, &rounded, &constant(1, width))?;
            let changed = b.operation(op, x, &constant(1, width))?;
            let equal = b.equal(&original, &changed);
            b.not(equal)
        }
        Kind::SelectSwap => {
            let eq = b.equal(x, &vectors[1]);
            b.not(eq)
        }
        Kind::DropDivisionTrap => b.equal(x, &constant(0, width)),
        Kind::StaleForward => {
            let original = b.add(x, &constant(1, width));
            let equal = b.equal(x, &original);
            b.not(equal)
        }
        Kind::DropFinalStore => {
            let eq = b.equal(x, &constant(0, width));
            b.not(eq)
        }
        Kind::WrongLoadExtension => x[7],
        Kind::WrappedBoundsClaim => {
            let mut wide = x.clone();
            wide.resize(64, 0);
            let correct = b.add(&wide, &constant(12, 64));
            let wrapped = b.add(x, &constant(12, 32));
            let over_correct = b.less(&constant(65536, 64), &correct, false);
            let over_wrapped = b.less(&constant(65536, 32), &wrapped, false);
            b.xor(over_correct, over_wrapped)
        }
    };
    let bits = b.pick(root, count)?;
    Some(Model {
        arguments: arguments(spec, &bits),
        decision_nodes: b.nodes.len(),
        variables: count,
        circuit,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn circuits_agree_with_exhaustive_nibble_add_multiply_and_order() {
        let mut b = Bdd::new();
        let x: Vec<_> = (0..4).map(|i| b.var(i)).collect();
        let y: Vec<_> = (4..8).map(|i| b.var(i)).collect();
        let add = b.add(&x, &y);
        let mul = b.multiply(&x, &y);
        let lt = b.less(&x, &y, false);
        let eval = |mut n: Bit, a: usize, c: usize| {
            while n > 1 {
                let v = b.nodes[n];
                let k = v.var as usize;
                let yes = if k < 4 {
                    (a >> k) & 1
                } else {
                    (c >> (k - 4)) & 1
                };
                n = if yes == 0 { v.lo } else { v.hi };
            }
            n
        };
        for a in 0..16 {
            for c in 0..16 {
                let value = |v: &[Bit]| {
                    v.iter()
                        .enumerate()
                        .fold(0usize, |s, (k, n)| s | (eval(*n, a, c) << k))
                };
                assert_eq!(value(&add), (a + c) & 15);
                assert_eq!(value(&mul), (a * c) & 15);
                assert_eq!(eval(lt, a, c), (a < c) as usize);
            }
        }
    }
    #[test]
    fn every_catalog_predicate_has_a_model() {
        let list = crate::catalog::catalog();
        assert_eq!(list.len(), 50);
        for spec in &list {
            assert!(search(spec).is_some(), "{}", spec.name)
        }
    }
}
