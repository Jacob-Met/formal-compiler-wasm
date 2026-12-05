use crate::bdd::{Bdd, Bit};
use crate::{Binary, SResult, Unary};
pub(crate) type Word = Vec<Bit>;
pub(crate) fn constant(n: usize, x: u64) -> Word {
    (0..n)
        .map(|i| if i < 64 { ((x >> i) & 1) as Bit } else { 0 })
        .collect()
}
pub(crate) fn number(a: &Word) -> Option<u64> {
    if a.iter().any(|&x| x > 1) || a.iter().skip(64).any(|&x| x != 0) {
        return None;
    }
    Some(
        a.iter()
            .take(64)
            .enumerate()
            .fold(0, |v, (i, &b)| v | ((b as u64) << i)),
    )
}
pub(crate) fn value(m: &Bdd, a: &Word, model: &[bool]) -> u64 {
    a.iter()
        .take(64)
        .enumerate()
        .fold(0, |v, (i, &b)| v | ((m.evaluate(b, model) as u64) << i))
}
pub(crate) fn select(m: &mut Bdd, c: Bit, a: &Word, b: &Word) -> SResult<Word> {
    a.iter().zip(b).map(|(&a, &b)| m.ite(c, a, b)).collect()
}
pub(crate) fn bitwise(m: &mut Bdd, op: u8, a: &Word, b: &Word) -> SResult<Word> {
    a.iter().zip(b).map(|(&a, &b)| m.apply(op, a, b)).collect()
}
pub(crate) fn not(m: &mut Bdd, a: &Word) -> SResult<Word> {
    a.iter().map(|&b| m.not(b)).collect()
}
pub(crate) fn eq(m: &mut Bdd, a: &Word, b: &Word) -> SResult<Bit> {
    if a == b {
        return Ok(1);
    }
    let mut out = 1;
    for (&a, &b) in a.iter().zip(b) {
        let d = m.xor(a, b)?;
        let e = m.not(d)?;
        out = m.and(out, e)?;
    }
    Ok(out)
}
pub(crate) fn ult(m: &mut Bdd, a: &Word, b: &Word) -> SResult<Bit> {
    if a == b {
        return Ok(0);
    }
    let mut less = 0;
    for (&a, &b) in a.iter().zip(b) {
        let d = m.xor(a, b)?;
        less = m.ite(d, b, less)?;
    }
    Ok(less)
}
pub(crate) fn add(m: &mut Bdd, a: &Word, b: &Word, mut carry: Bit) -> SResult<Word> {
    if let (Some(a0), Some(b0)) = (number(a), number(b)) {
        if carry <= 1 && a.len() <= 64 {
            return Ok(constant(
                a.len(),
                a0.wrapping_add(b0).wrapping_add(carry as u64),
            ));
        }
    }
    let mut out = vec![];
    for (&a, &b) in a.iter().zip(b) {
        let x = m.xor(a, b)?;
        out.push(m.xor(x, carry)?);
        let y = m.and(a, b)?;
        let z = m.and(x, carry)?;
        carry = m.or(y, z)?;
    }
    Ok(out)
}
pub(crate) fn sub(m: &mut Bdd, a: &Word, b: &Word) -> SResult<Word> {
    if a == b {
        return Ok(constant(a.len(), 0));
    }
    let nb = not(m, b)?;
    add(m, a, &nb, 1)
}
pub(crate) fn negate(m: &mut Bdd, a: &Word) -> SResult<Word> {
    sub(m, &constant(a.len(), 0), a)
}
fn shift(m: &mut Bdd, a: &Word, b: &Word, kind: Binary) -> SResult<Word> {
    let n = a.len();
    let mut result = a.clone();
    for (i, &selector) in b.iter().take(n.trailing_zeros() as usize).enumerate() {
        let d = 1usize << i;
        let sign = *result.last().unwrap();
        let shifted = (0..n)
            .map(|k| match kind {
                Binary::Shl => {
                    if k >= d {
                        result[k - d]
                    } else {
                        0
                    }
                }
                Binary::ShrU => {
                    if k + d < n {
                        result[k + d]
                    } else {
                        0
                    }
                }
                Binary::ShrS => {
                    if k + d < n {
                        result[k + d]
                    } else {
                        sign
                    }
                }
                Binary::Rotl => result[(k + n - d) % n],
                Binary::Rotr => result[(k + d) % n],
                _ => 0,
            })
            .collect();
        result = select(m, selector, &shifted, &result)?;
    }
    Ok(result)
}
fn multiply(m: &mut Bdd, a: &Word, b: &Word) -> SResult<Word> {
    if let (Some(x), Some(y)) = (number(a), number(b)) {
        return Ok(constant(a.len(), x.wrapping_mul(y)));
    }
    if number(b) == Some(0) || number(a) == Some(0) {
        return Ok(constant(a.len(), 0));
    }
    if number(b) == Some(1) {
        return Ok(a.clone());
    }
    if number(a) == Some(1) {
        return Ok(b.clone());
    }
    let mut out = constant(a.len(), 0);
    for (i, &selector) in b.iter().enumerate() {
        if selector == 0 {
            continue;
        }
        let mut row = constant(a.len(), 0);
        for k in i..a.len() {
            row[k] = m.and(a[k - i], selector)?;
        }
        out = add(m, &out, &row, 0)?;
    }
    Ok(out)
}
// The total circuit gives all-ones quotient at zero; engine traps before observing it.
fn udiv(m: &mut Bdd, a: &Word, b: &Word) -> SResult<(Word, Word)> {
    let n = a.len();
    if number(b) == Some(0) {
        return Ok((constant(n, u64::MAX), a.clone()));
    }
    if a == b {
        let zero = eq(m, a, &constant(n, 0))?;
        let q = select(m, zero, &constant(n, u64::MAX), &constant(n, 1))?;
        return Ok((q, constant(n, 0)));
    }
    if let (Some(x), Some(y)) = (number(a), number(b)) {
        return Ok((constant(n, x / y), constant(n, x % y)));
    }
    if let Some(d) = number(b) {
        if d.is_power_of_two() {
            let q = shift(m, a, &constant(n, d.trailing_zeros() as u64), Binary::ShrU)?;
            let r = bitwise(m, 0, a, &constant(n, d - 1))?;
            return Ok((q, r));
        }
    }
    let mut divisor = b.clone();
    divisor.push(0);
    let mut remainder = constant(n + 1, 0);
    let mut quotient = constant(n, 0);
    for i in (0..n).rev() {
        remainder.insert(0, a[i]);
        remainder.pop();
        let lt = ult(m, &remainder, &divisor)?;
        let ge = m.not(lt)?;
        let diff = sub(m, &remainder, &divisor)?;
        remainder = select(m, ge, &diff, &remainder)?;
        quotient[i] = ge;
    }
    remainder.truncate(n);
    Ok((quotient, remainder))
}
pub(crate) fn binary(m: &mut Bdd, op: Binary, a: &Word, b: &Word) -> SResult<Word> {
    use Binary::*;
    match op {
        Add => add(m, a, b, 0),
        Sub => sub(m, a, b),
        Mul => multiply(m, a, b),
        And => bitwise(m, 0, a, b),
        Or => bitwise(m, 1, a, b),
        Xor => bitwise(m, 2, a, b),
        Shl | ShrU | ShrS | Rotl | Rotr => shift(m, a, b, op),
        DivU | RemU => {
            let (q, r) = udiv(m, a, b)?;
            Ok(if op == DivU { q } else { r })
        }
        DivS | RemS => {
            let sa = *a.last().unwrap();
            let sb = *b.last().unwrap();
            let na = negate(m, a)?;
            let nb = negate(m, b)?;
            let aa = select(m, sa, &na, a)?;
            let bb = select(m, sb, &nb, b)?;
            let (q, r) = udiv(m, &aa, &bb)?;
            if op == DivS {
                let sign = m.xor(sa, sb)?;
                let negative = negate(m, &q)?;
                select(m, sign, &negative, &q)
            } else {
                let negative = negate(m, &r)?;
                select(m, sa, &negative, &r)
            }
        }
        _ => {
            let mut bit = match op {
                Eq | Ne => eq(m, a, b)?,
                LtU | GeU => ult(m, a, b)?,
                GtU | LeU => ult(m, b, a)?,
                LtS | GeS | GtS | LeS => {
                    let (x, y) = if matches!(op, GtS | LeS) {
                        (b, a)
                    } else {
                        (a, b)
                    };
                    let sx = *x.last().unwrap();
                    let sy = *y.last().unwrap();
                    let different = m.xor(sx, sy)?;
                    let unsigned = ult(m, x, y)?;
                    m.ite(different, sx, unsigned)?
                }
                _ => return Err(crate::SolveError::Unsupported("unknown comparison".into())),
            };
            if matches!(op, Ne | GeU | LeU | GeS | LeS) {
                bit = m.not(bit)?;
            }
            let mut result = constant(32, 0);
            result[0] = bit;
            Ok(result)
        }
    }
}
pub(crate) fn unary(m: &mut Bdd, op: Unary, a: &Word) -> SResult<Word> {
    use Unary::*;
    match op {
        Not => not(m, a),
        Eqz => {
            let bit = eq(m, a, &constant(a.len(), 0))?;
            let mut out = constant(32, 0);
            out[0] = bit;
            Ok(out)
        }
        Wrap32 => Ok(a[..32].to_vec()),
        ExtendU64 | ExtendS64 => {
            let mut out = a.clone();
            out.resize(64, if op == ExtendS64 { a[31] } else { 0 });
            Ok(out)
        }
        Sign8 | Sign16 | Sign32 => {
            let n = match op {
                Sign8 => 8,
                Sign16 => 16,
                _ => 32,
            };
            let mut out = a[..n].to_vec();
            out.resize(a.len(), a[n - 1]);
            Ok(out)
        }
        Popcnt => {
            let mut out = constant(a.len(), 0);
            for &bit in a {
                let mut v = constant(a.len(), 0);
                v[0] = bit;
                out = add(m, &out, &v, 0)?;
            }
            Ok(out)
        }
        Clz | Ctz => {
            let mut out = constant(a.len(), a.len() as u64);
            let order: Vec<_> = if op == Clz {
                (0..a.len()).collect()
            } else {
                (0..a.len()).rev().collect()
            };
            for i in order {
                let n = if op == Clz { a.len() - 1 - i } else { i };
                out = select(m, a[i], &constant(a.len(), n as u64), &out)?;
            }
            Ok(out)
        }
    }
}
