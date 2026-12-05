use super::*;
#[derive(Debug)]
pub(super) enum Node {
    Atom(String),
    Bytes(Vec<u8>),
    List(Vec<Node>),
}
impl Node {
    pub(super) fn atom(&self) -> Result<&str> {
        if let Self::Atom(a) = self {
            Ok(a)
        } else {
            Err(err("expected atom"))
        }
    }
    pub(super) fn bytes(&self) -> Result<&[u8]> {
        if let Self::Bytes(s) = self {
            Ok(s)
        } else {
            Err(err("expected string"))
        }
    }
    pub(super) fn list(&self) -> Result<(&str, &[Node])> {
        if let Self::List(v) = self {
            if let Some((head, rest)) = v.split_first() {
                return Ok((head.atom()?, rest));
            }
        }
        Err(err("expected nonempty expression"))
    }
}
fn digit(x: u8) -> Option<u8> {
    (x as char).to_digit(16).map(|v| v as u8)
}
fn string(s: &[u8], i: &mut usize) -> Result<Node> {
    *i += 1;
    let mut out = Vec::new();
    while let Some(&c) = s.get(*i) {
        *i += 1;
        match c {
            b'"' => return Ok(Node::Bytes(out)),
            b'\\' => {
                let &b = s.get(*i).ok_or_else(|| err("unfinished escape"))?;
                *i += 1;
                if let Some(d) = digit(b) {
                    let v = s
                        .get(*i)
                        .copied()
                        .and_then(digit)
                        .ok_or_else(|| err("bad byte escape"))?;
                    *i += 1;
                    out.push(d * 16 + v);
                    continue;
                }
                if b == b'u' && s.get(*i) == Some(&b'{') {
                    *i += 1;
                    let begin = *i;
                    while s
                        .get(*i)
                        .is_some_and(|x| x.is_ascii_hexdigit() || *x == b'_')
                    {
                        *i += 1;
                    }
                    if s.get(*i) != Some(&b'}') {
                        return Err(err("unterminated Unicode escape"));
                    }
                    let hex = std::str::from_utf8(&s[begin..*i]).map_err(|_| err("bad scalar"))?;
                    *i += 1;
                    let scalar = u32::from_str_radix(&digits(hex, 16)?, 16)
                        .ok()
                        .and_then(char::from_u32)
                        .ok_or_else(|| err("invalid Unicode scalar"))?;
                    out.extend_from_slice(scalar.encode_utf8(&mut [0; 4]).as_bytes());
                    continue;
                }
                out.push(match b {
                    b'n' => 10,
                    b'r' => 13,
                    b't' => 9,
                    b'"' => 34,
                    b'\'' => 39,
                    b'\\' => 92,
                    _ => return Err(err("unknown string escape")),
                });
            }
            0..=31 | 127 => return Err(err("control character in string")),
            _ => out.push(c),
        }
    }
    Err(err("unterminated string"))
}

pub(super) fn parse(source: &str) -> Result<Node> {
    let s = source.as_bytes();
    let mut i = 0;
    let mut stack = vec![Vec::new()];
    while i < s.len() {
        if s[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if s[i..].starts_with(b";;") {
            while i < s.len() && s[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if s[i..].starts_with(b"(;") {
            i += 2;
            let mut depth = 1usize;
            while i < s.len() && depth > 0 {
                if s[i..].starts_with(b"(;") {
                    depth += 1;
                    i += 2;
                } else if s[i..].starts_with(b";)") {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if depth != 0 {
                return Err(err("unterminated block comment"));
            }
            continue;
        }
        let node = match s[i] {
            b'(' => {
                if stack.len() > 256 {
                    return Err(err("fixture nesting exceeds 256"));
                }
                stack.push(Vec::new());
                i += 1;
                continue;
            }
            b')' => {
                if stack.len() == 1 {
                    return Err(err("unmatched closing parenthesis"));
                }
                i += 1;
                Node::List(stack.pop().ok_or_else(|| err("unbalanced list"))?)
            }
            b'"' => string(s, &mut i)?,
            _ => {
                let start = i;
                while i < s.len() && !s[i].is_ascii_whitespace() && !b"()\";".contains(&s[i]) {
                    i += 1;
                }
                if i == start {
                    return Err(err("invalid atom"));
                }
                Node::Atom(
                    source
                        .get(start..i)
                        .ok_or_else(|| err("invalid atom bounds"))?
                        .into(),
                )
            }
        };
        stack
            .last_mut()
            .ok_or_else(|| err("missing parse frame"))?
            .push(node);
    }
    if stack.len() != 1 || stack[0].len() != 1 {
        return Err(err("expected exactly one module"));
    }
    stack
        .pop()
        .and_then(|mut v| v.pop())
        .ok_or_else(|| err("empty input"))
}

fn digits(s: &str, base: u32) -> Result<String> {
    if s.is_empty()
        || s.starts_with('_')
        || s.ends_with('_')
        || s.contains("__")
        || !s.chars().all(|c| c == '_' || c.is_digit(base))
    {
        return Err(err("invalid digits"));
    }
    Ok(s.replace('_', ""))
}
pub(super) fn integer(s: &str, bits: u32, signed: bool) -> Result<u64> {
    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else {
        (false, s.strip_prefix('+').unwrap_or(s))
    };
    if !signed && (neg || s.starts_with('+')) {
        return Err(err("unsigned integer expected"));
    }
    let (radix, d) = rest
        .strip_prefix("0x")
        .map(|v| (16, v))
        .unwrap_or((10, rest));
    let mag =
        u128::from_str_radix(&digits(d, radix)?, radix).map_err(|_| err("integer overflow"))?;
    if mag >= (1u128 << bits) || neg && mag > (1u128 << (bits - 1)) {
        return Err(err("integer out of range"));
    }
    Ok(if neg {
        0u64.wrapping_sub(mag as u64)
    } else {
        mag as u64
    })
}

pub(super) fn float(s: &str, bits: u32) -> Result<u64> {
    let (sign, raw) = if let Some(v) = s.strip_prefix('-') {
        (1u64 << (bits - 1), v)
    } else {
        (0, s.strip_prefix('+').unwrap_or(s))
    };
    let (mant, exponent) = if bits == 32 {
        (23, 0x7f800000)
    } else {
        (52, 0x7ff0000000000000)
    };
    if raw == "inf" {
        return Ok(sign | exponent);
    }
    if raw == "nan" {
        return Ok(sign | exponent | 1 << (mant - 1));
    }
    if let Some(d) = raw.strip_prefix("nan:0x") {
        let payload =
            u64::from_str_radix(&digits(d, 16)?, 16).map_err(|_| err("invalid NaN payload"))?;
        if payload == 0 || payload >= 1 << mant {
            return Err(err("invalid NaN payload"));
        }
        return Ok(sign | exponent | payload);
    }
    if let Some(hex) = raw.strip_prefix("0x") {
        return Ok(sign | hex_float(hex, bits)?);
    }
    // Rust decimal parsing rounds directly to the requested IEEE width.
    let bytes = raw.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'_'
            && (i == 0
                || i + 1 == bytes.len()
                || !bytes[i - 1].is_ascii_digit()
                || !bytes[i + 1].is_ascii_digit())
        {
            return Err(err("invalid float separator"));
        }
    }
    let normalized = raw.replace('_', "");
    if bits == 32 {
        let v: f32 = normalized
            .parse()
            .map_err(|_| err("unsupported float literal"))?;
        if !v.is_finite() || v.is_sign_negative() {
            return Err(err("invalid float literal"));
        }
        Ok(sign | u64::from(v.to_bits()))
    } else {
        let v: f64 = normalized
            .parse()
            .map_err(|_| err("unsupported float literal"))?;
        if !v.is_finite() || v.is_sign_negative() {
            return Err(err("invalid float literal"));
        }
        Ok(sign | v.to_bits())
    }
}

// Round once directly to the requested width. Hex subnormals and halfway
// values must not pass through a decimal or f64 intermediate for f32.
fn hex_float(raw: &str, bits: u32) -> Result<u64> {
    let (mantissa, exponent) = raw.split_once(['p', 'P']).unwrap_or((raw, "0"));
    let (negative, d) = if let Some(s) = exponent.strip_prefix('-') {
        (true, s)
    } else {
        (false, exponent.strip_prefix('+').unwrap_or(exponent))
    };
    let exp = digits(d, 10)?.bytes().fold(0i64, |a, b| {
        a.saturating_mul(10).saturating_add(i64::from(b - b'0'))
    });
    let exp = if negative { -exp } else { exp };
    let (whole, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let mut digits16 = digits(whole, 16)?;
    let fraction = if frac.is_empty() {
        String::new()
    } else {
        digits(frac, 16)?
    };
    let e2 = exp.saturating_sub(4 * (fraction.len() as i64));
    digits16.push_str(&fraction);
    let nonzero = digits16.trim_start_matches('0');
    if nonzero.is_empty() {
        return Ok(0);
    }
    let first = digit(nonzero.as_bytes()[0]).ok_or_else(|| err("invalid hex float"))?;
    let bitlen = 4 * (nonzero.len() as i64 - 1) + i64::from(8 - first.leading_zeros());
    let (p, bias) = if bits == 32 {
        (24u32, 127i64)
    } else {
        (53u32, 1023i64)
    };
    let mut top = e2.saturating_add(bitlen - 1);
    if top > bias {
        return Err(err("float overflow"));
    }
    let emin = 1 - bias;
    if top < emin - i64::from(p) {
        return Ok(0);
    }
    top = top.max(emin);
    let quantum = top - i64::from(p - 1);
    let (mut kept, mut guard, mut sticky) = (0u64, false, false);
    for (i, b) in nonzero.bytes().rev().enumerate() {
        let nibble = digit(b).ok_or_else(|| err("invalid hex digit"))?;
        for j in 0..4 {
            if nibble & (1 << j) == 0 {
                continue;
            }
            let at = e2 + 4 * i as i64 + j;
            if at >= quantum {
                kept |= 1u64 << (at - quantum);
            } else if at == quantum - 1 {
                guard = true;
            } else {
                sticky = true;
            }
        }
    }
    if guard && (sticky || kept & 1 == 1) {
        kept += 1;
    }
    if kept == 1u64 << p {
        kept >>= 1;
        top += 1;
    }
    if top > bias {
        return Err(err("float overflow"));
    }
    let hidden = 1u64 << (p - 1);
    Ok(if kept < hidden {
        kept
    } else {
        (((top + bias) as u64) << (p - 1)) | (kept - hidden)
    })
}
