//! Parser for the assembly vocabulary emitted by fcmp_isel_arm64_neon.
//! Unknown instructions and directives terminate translation with CompileError.
use super::*;
pub(super) fn number(s: &str) -> Result<u64> {
    let s = s.strip_prefix('#').unwrap_or(s);
    if let Some(h) = s.strip_prefix("0x") {
        u64::from_str_radix(h, 16)
    } else {
        s.parse()
    }
    .map_err(|_| bad("invalid immediate"))
}
pub(super) fn gp(s: &str) -> Result<(Width, u8)> {
    let (width, num) = if let Some(v) = s.strip_prefix('x') {
        (Width::X64, v)
    } else if let Some(v) = s.strip_prefix('w') {
        (Width::W32, v)
    } else {
        return Err(bad("expected integer register"));
    };
    if num == "zr" {
        return Ok((width, 31));
    }
    let n = num.parse::<u8>().map_err(|_| bad("invalid register"))?;
    if n > 30 {
        return Err(bad("integer register must be 0..30"));
    }
    Ok((width, n))
}
fn parts(line: &str) -> Result<Vec<&str>> {
    let mut fields = vec![];
    let mut start = 0;
    let mut ends = vec![];
    for (i, c) in line.char_indices() {
        match c {
            '[' => ends.push(']'),
            '{' => ends.push('}'),
            ']' | '}' => {
                if ends.pop() != Some(c) {
                    return Err(bad("unmatched operand delimiter"));
                }
            }
            ',' if ends.is_empty() => {
                fields.push(line[start..i].trim());
                start = i + 1
            }
            _ => {}
        }
    }
    if !ends.is_empty() {
        return Err(bad("unmatched operand delimiter"));
    }
    if !line.trim().is_empty() {
        fields.push(line[start..].trim());
    }
    Ok(fields)
}
fn mem(op: &str, dst: &str, address: &str) -> Result<u32> {
    let (access, d) = if let Some(n) = dst.strip_prefix('q') {
        (
            Access::Quad,
            n.parse::<u8>().map_err(|_| bad("vector register"))?,
        )
    } else {
        let (w, d) = gp(dst)?;
        (
            if w == Width::X64 {
                Access::Double
            } else {
                Access::Word
            },
            d,
        )
    };
    let interior = address
        .strip_prefix('[')
        .and_then(|a| a.strip_suffix(']'))
        .ok_or_else(|| bad("memory operand requires brackets"))?;
    let fields = parts(interior)?;
    let [base, rest @ ..] = &fields[..] else {
        return Err(bad("missing memory base"));
    };
    let (w, n) = gp(base)?;
    if w != Width::X64 || n == 31 {
        return Err(bad("invalid memory base"));
    }
    match rest {
        [] => load_store(op == "ldr", access, d, n, 0),
        [v] if v.starts_with('#') => {
            let offset = v[1..]
                .parse::<i64>()
                .map_err(|_| bad("invalid memory displacement"))?;
            load_store(op == "ldr", access, d, n, offset)
        }
        [index] => {
            let (w, m) = gp(index)?;
            if w != Width::X64 {
                return Err(bad("index width"));
            }
            let bare = load_store(op == "ldr", access, d, n, 0)?;
            Ok((bare & !0x01000000) | 0x206800 | (register(m)? << 16))
        }
        _ => Err(bad("invalid address operands")),
    }
}
fn scalar(op: &str, args: &[&str]) -> Result<Option<Vec<u32>>> {
    let word = match (op, args) {
        ("mrs", [d, sys]) | ("msr", [sys, d]) => {
            let (w, d) = gp(d)?;
            if w != Width::X64 {
                return Err(bad("system register access width"));
            }
            let base = match *sys {
                "fpcr" => 0xd51b4400,
                "fpsr" => 0xd51b4420,
                _ => return Err(bad("unsupported system register")),
            };
            base | if op == "mrs" { 1 << 21 } else { 0 } | u32::from(d)
        }
        ("isb", []) => 0xd5033fdf,
        ("ret", []) => 0xd65f03c0,
        ("nop", []) => 0xd503201f,
        ("ldr" | "str", [d, a]) => mem(op, d, a)?,
        ("mov", [d, v]) if v.starts_with('#') => {
            let (w, d) = gp(d)?;
            return Ok(Some(mov_wide(w, d, number(v)?)?));
        }
        ("movz" | "movk", [d, v, rest @ ..]) => {
            let (w, d) = gp(d)?;
            let imm = number(v)?;
            let shift = match rest {
                [] => 0,
                [text] => number(
                    text.strip_prefix("lsl ")
                        .ok_or_else(|| bad("expected LSL"))?,
                )?,
                _ => return Err(bad("wide immediate operands")),
            };
            if imm > 65535 || shift % 16 != 0 || shift >= u64::from(w.bits()) {
                return Err(bad("wide immediate range"));
            }
            w.sf()
                | if op == "movk" { 0x72800000 } else { 0x52800000 }
                | ((shift as u32 / 16) << 21)
                | ((imm as u32) << 5)
                | u32::from(d)
        }
        ("add" | "sub", [d, n, value]) if !d.starts_with('v') => {
            let (w, d) = gp(d)?;
            let (wn, n) = gp(n)?;
            if wn != w {
                return Err(bad("integer width mismatch"));
            }
            if value.starts_with('#') {
                let imm = number(value)?;
                if imm > 4095 || n == 31 || d == 31 {
                    return Err(bad("bad add/sub immediate"));
                }
                w.sf()
                    | if op == "add" { 0x11000000 } else { 0x51000000 }
                    | ((imm as u32) << 10)
                    | (u32::from(n) << 5)
                    | u32::from(d)
            } else {
                let (wm, m) = gp(value)?;
                if wm != w {
                    return Err(bad("integer width mismatch"));
                }
                w.sf()
                    | if op == "add" { 0x0b000000 } else { 0x4b000000 }
                    | (u32::from(m) << 16)
                    | (u32::from(n) << 5)
                    | u32::from(d)
            }
        }
        ("cmp", [n, value]) => {
            let (w, n) = gp(n)?;
            if value.starts_with('#') {
                let imm = number(value)?;
                if imm > 4095 || n == 31 {
                    return Err(bad("bad compare immediate"));
                }
                w.sf() | 0x7100001f | ((imm as u32) << 10) | (u32::from(n) << 5)
            } else {
                let (wm, m) = gp(value)?;
                if w != wm {
                    return Err(bad("integer width mismatch"));
                }
                w.sf() | 0x6b00001f | (u32::from(m) << 16) | (u32::from(n) << 5)
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(vec![word]))
}
pub(super) fn parse(source: &str) -> Result<Vec<Node>> {
    let mut nodes = vec![];
    for line in source.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(key) = line.strip_suffix(':') {
            nodes.push(Node::Label(key.to_owned()));
            continue;
        }
        let (op, operands) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        if matches!(op, ".text" | ".global" | ".type" | ".size")
            || op == ".p2align" && operands == "2"
        {
            continue;
        }
        let args = parts(operands)?;
        let kind = match (op, args.as_slice()) {
            ("b", [_]) => Some(Reference::Jump),
            ("bl", [_]) => Some(Reference::Call),
            ("cbz" | "cbnz", [r, _]) => {
                let (width, register) = gp(r)?;
                Some(Reference::CompareZero {
                    width,
                    register,
                    nonzero: op == "cbnz",
                })
            }
            (cc, [_]) if cc.starts_with("b.") => {
                let n = [
                    "eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt",
                    "le", "al", "nv",
                ]
                .iter()
                .position(|s| Some(*s) == cc.strip_prefix("b."))
                .ok_or_else(|| bad("unknown condition"))?;
                Some(Reference::Condition(n as u8))
            }
            _ => None,
        };
        if let Some(kind) = kind {
            let target = args.last().ok_or_else(|| bad("missing branch target"))?;
            nodes.push(Node::Ref(kind, Symbol::from(*target)));
            continue;
        }
        if let Some(words) = scalar(op, &args)? {
            nodes.extend(words.into_iter().map(Node::Word));
        } else {
            nodes.push(Node::Word(super::simd::encode(op, &args)?));
        }
    }
    Ok(nodes)
}
