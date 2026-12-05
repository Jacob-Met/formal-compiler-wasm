use super::selected::gp;
use super::*;
#[derive(Clone, Copy, PartialEq, Eq)]
struct Vector {
    r: u32,
    log: u32,
    q: u32,
}
fn vector(s: &str) -> Result<Vector> {
    let (r, arr) = s
        .strip_prefix('v')
        .and_then(|x| x.split_once('.'))
        .ok_or_else(|| bad("expected arranged vector"))?;
    let r = register(r.parse().map_err(|_| bad("invalid vector register"))?)?;
    let (log, count) = match arr {
        "8b" => (0, 8),
        "16b" => (0, 16),
        "4h" => (1, 4),
        "8h" => (1, 8),
        "2s" => (2, 2),
        "4s" => (2, 4),
        "1d" => (3, 1),
        "2d" => (3, 2),
        _ => return Err(bad("unsupported vector arrangement")),
    };
    Ok(Vector {
        r,
        log,
        q: u32::from((count << log) == 16),
    })
}
fn shape(a: Vector, b: Vector) -> bool {
    a.log == b.log && a.q == b.q
}
fn lane(s: &str) -> Result<(u32, u32, u32)> {
    let (r, l) = s
        .strip_prefix('v')
        .and_then(|x| x.split_once('.'))
        .ok_or_else(|| bad("expected lane"))?;
    let (e, num) = l.split_once('[').ok_or_else(|| bad("missing lane index"))?;
    let log = match e {
        "b" => 0,
        "h" => 1,
        "s" => 2,
        "d" => 3,
        _ => return Err(bad("invalid lane width")),
    };
    let n: u32 = num
        .strip_suffix(']')
        .and_then(|x| x.parse().ok())
        .ok_or_else(|| bad("bad lane index"))?;
    if n >= 16 >> log {
        return Err(bad("lane exceeds vector"));
    }
    Ok((
        register(r.parse().map_err(|_| bad("invalid lane register"))?)?,
        log,
        ((2 * n + 1) << log),
    ))
}
pub(super) fn encode(op: &str, args: &[&str]) -> Result<u32> {
    match (op, args) {
        ("fmov", [d, s]) => {
            let r = d
                .strip_prefix('d')
                .and_then(|n| n.parse::<u8>().ok())
                .ok_or_else(|| bad("expected D register"))?;
            let (w, g) = gp(s)?;
            if w != Width::X64 {
                return Err(bad("FMOV requires X register"));
            }
            return Ok(0x9e670000 | (u32::from(g) << 5) | register(r)?);
        }
        ("mov", [d, s]) if d.contains('[') => {
            let (r, log, imm) = lane(d)?;
            let (w, g) = gp(s)?;
            if (log == 3) != (w == Width::X64) {
                return Err(bad("lane register width"));
            }
            return Ok(0x4e001c00 | (imm << 16) | (u32::from(g) << 5) | r);
        }
        ("umov", [d, s]) => {
            let (w, g) = gp(d)?;
            let (r, log, imm) = lane(s)?;
            if (log == 3) != (w == Width::X64) {
                return Err(bad("lane register width"));
            }
            return Ok(0x0e003c00
                | (u32::from(w == Width::X64) << 30)
                | (imm << 16)
                | (r << 5)
                | u32::from(g));
        }
        ("dup", [d, s]) => {
            let d = vector(d)?;
            let (w, g) = gp(s)?;
            if (d.log == 3) != (w == Width::X64) || d.log == 3 && d.q == 0 {
                return Err(bad("DUP shape mismatch"));
            }
            return Ok(0x0e000c00 | (d.q << 30) | ((1 << d.log) << 16) | (u32::from(g) << 5) | d.r);
        }
        ("tbl", [d, table, m]) => {
            let d = vector(d)?;
            let m = vector(m)?;
            let table = table
                .strip_prefix('{')
                .and_then(|s| s.strip_suffix('}'))
                .ok_or_else(|| bad("table list"))?;
            let tables: Vec<_> = table
                .split(',')
                .map(|r| vector(r.trim()))
                .collect::<Result<_>>()?;
            if tables.is_empty()
                || tables.len() > 4
                || d.log != 0
                || !shape(d, m)
                || tables
                    .iter()
                    .enumerate()
                    .any(|(i, t)| t.log != 0 || t.q != 1 || t.r != (tables[0].r + i as u32) % 32)
            {
                return Err(bad("bad table arrangement"));
            }
            return Ok(0x0e000000
                | (d.q << 30)
                | (m.r << 16)
                | (((tables.len() - 1) as u32) << 13)
                | (tables[0].r << 5)
                | d.r);
        }
        _ => {}
    }
    let (d, n, m) = match args {
        [d, n] => (vector(d)?, vector(n)?, None),
        [d, n, m] => (vector(d)?, vector(n)?, Some(vector(m)?)),
        _ => return Err(bad("unsupported vector operand count")),
    };
    let q = d.q << 30;
    let size = d.log << 22;
    let rn = n.r << 5;
    let rd = d.r;
    if let Some(m) = m {
        let regs = rd | rn | (m.r << 16);
        if !shape(n, m) {
            return Err(bad("vector source widths differ"));
        }
        if matches!(op, "smull" | "smull2" | "umull" | "umull2") {
            if d.q != 1 || n.log + 1 != d.log || n.q != u32::from(op.ends_with('2')) {
                return Err(bad("widening multiply shapes"));
            }
            return Ok(0x0e20c000
                | (u32::from(op.starts_with('u')) << 29)
                | (n.q << 30)
                | (n.log << 22)
                | regs);
        }
        if !shape(d, n) {
            return Err(bad("three-register vector shape mismatch"));
        }
        let base = match op {
            "and" | "bic" | "orr" | "eor" | "bsl" if d.log == 0 => match op {
                "and" => 0x0e201c00,
                "bic" => 0x0e601c00,
                "orr" => 0x0ea01c00,
                "eor" => 0x2e201c00,
                _ => 0x2e601c00,
            },
            "add" | "sub" | "sqadd" | "uqadd" | "sqsub" | "uqsub" => {
                size | match op {
                    "add" => 0x0e208400,
                    "sub" => 0x2e208400,
                    "sqadd" => 0x0e200c00,
                    "uqadd" => 0x2e200c00,
                    "sqsub" => 0x0e202c00,
                    _ => 0x2e202c00,
                }
            }
            "sqrdmulh" if matches!(d.log, 1 | 2) => 0x2e20b400 | size,
            "fcmeq" | "fmax" | "fmin" if matches!(d.log, 2 | 3) && !(d.q == 0 && d.log == 3) => {
                ((d.log - 2) << 22)
                    | match op {
                        "fcmeq" => 0x0e20e400,
                        "fmax" => 0x0e20f400,
                        _ => 0x0ea0f400,
                    }
            }
            _ => return Err(bad("unsupported vector opcode or arrangement")),
        };
        return Ok(q | base | regs);
    }
    match op {
        "mov" if shape(d, n) && d.log == 0 => Ok(0x0ea01c00 | q | (n.r << 16) | rn | rd),
        "not" if shape(d, n) && d.log == 0 => Ok(0x2e205800 | q | rn | rd),
        "saddlp" | "uaddlp" if d.q == n.q && d.log == n.log + 1 => {
            Ok(0x0e202800 | (u32::from(op == "uaddlp") << 29) | q | (n.log << 22) | rn | rd)
        }
        _ => Err(bad("unsupported two-register vector opcode or arrangement")),
    }
}
