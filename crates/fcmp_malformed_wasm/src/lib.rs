//! Bounded, zero-copy WebAssembly 2.0 binary framing. The instruction stream
//! and its typing are the semantic validator's responsibility. The validation
//! entry calls that validator before returning its typed result. Framing
//! alone only returns counts for diagnostics.
mod reader;
pub use fcmp_abi::CompileError;
use reader::{invalid, Checked, Reader};

#[derive(Clone, Copy, Debug)]
/// Maximum sizes accepted by this front end. Vector entries share a module-wide
/// budget. Body locals are counted after expanding local-declaration groups.
pub struct Limits {
    pub module_bytes: usize,
    pub section_bytes: usize,
    pub sections: usize,
    pub name_bytes: usize,
    pub vector_entries: usize,
    pub locals_per_function: u32,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            module_bytes: 16 << 20,
            section_bytes: 8 << 20,
            sections: 4096,
            name_bytes: 64 << 10,
            vector_entries: 1 << 20,
            locals_per_function: 1 << 16,
        }
    }
}
#[derive(Default, Debug, Clone, Copy, PartialEq, Eq)]
pub struct Framing {
    pub section_count: usize,
    pub function_count: u32,
    pub code_count: u32,
    pub data_segments: u32,
}
struct Budget {
    entries: usize,
}
impl Budget {
    fn count(&mut self, r: &mut Reader) -> Checked<u32> {
        let n = r.u32()?;
        // Every element of the vectors passed here occupies at least one byte.
        if n as usize > r.bytes.len() {
            return Err(CompileError::SectionBoundsMismatch {
                section_id: r.section,
                remaining: r.bytes.len(),
            });
        }
        self.entries = self
            .entries
            .checked_sub(n as usize)
            .ok_or_else(|| invalid("vector entry budget exceeded"))?;
        Ok(n)
    }
}
fn rank(id: u8) -> Checked<u8> {
    match id {
        1..=9 => Ok(id),
        12 => Ok(10),
        10 => Ok(11),
        11 => Ok(12),
        _ => Err(invalid("unknown Wasm 2.0 section")),
    }
}
fn element(r: &mut Reader, b: &mut Budget) -> Checked<()> {
    let flags = r.u32()?;
    if flags > 7 {
        return Err(invalid("unknown element mode"));
    }
    if flags == 2 || flags == 6 {
        r.u32()?;
    }
    if flags & 1 == 0 {
        r.expression()?;
    }
    if (1..=3).contains(&flags) && r.byte()? != 0 {
        return Err(invalid("invalid element kind"));
    }
    if flags > 4 {
        r.reftype()?;
    }
    for _ in 0..b.count(r)? {
        if flags < 4 {
            r.u32()?;
        } else {
            r.expression()?;
        }
    }
    Ok(())
}
fn entry(r: &mut Reader, limits: Limits, budget: &mut Budget) -> Checked<()> {
    match r.section {
        1 => {
            if r.byte()? != 0x60 {
                return Err(invalid("invalid function type"));
            }
            for _ in 0..2 {
                for _ in 0..budget.count(r)? {
                    r.valtype()?;
                }
            }
        }
        2 => {
            r.name(limits.name_bytes)?;
            r.name(limits.name_bytes)?;
            match r.byte()? {
                0 => {
                    r.u32()?;
                }
                1 => {
                    r.reftype()?;
                    r.limits()?;
                }
                2 => r.limits()?,
                3 => r.globaltype()?,
                _ => return Err(invalid("unknown import kind")),
            }
        }
        3 => {
            r.u32()?;
        }
        4 => {
            r.reftype()?;
            r.limits()?;
        }
        5 => r.limits()?,
        6 => {
            r.globaltype()?;
            r.expression()?;
        }
        7 => {
            r.name(limits.name_bytes)?;
            if r.byte()? > 3 {
                return Err(invalid("unknown export kind"));
            }
            r.u32()?;
        }
        9 => element(r, budget)?,
        10 => {
            let size = r.u32()? as usize;
            let mut body = Reader {
                bytes: r.take(size)?,
                section: r.section,
            };
            let mut locals = 0u32;
            for _ in 0..budget.count(&mut body)? {
                locals = locals
                    .checked_add(body.u32()?)
                    .filter(|&x| x <= limits.locals_per_function)
                    .ok_or_else(|| invalid("function local limit exceeded"))?;
                body.valtype()?;
            }
            if body.bytes.last() != Some(&0x0b) {
                return Err(CompileError::ControlFrameUnbalanced { depth: 1 });
            }
        }
        11 => {
            match r.u32()? {
                0 => r.expression()?,
                1 => {}
                2 => {
                    r.u32()?;
                    r.expression()?;
                }
                _ => return Err(invalid("unknown data mode")),
            }
            let n = r.u32()? as usize;
            r.take(n)?;
        }
        _ => return Err(invalid("unknown section")),
    }
    Ok(())
}

/// Check binary envelopes and vector shapes within the host limits.
/// Function body instructions and index/operand types require semantic validation.
pub fn preflight(bytes: &[u8], limits: Limits) -> Checked<Framing> {
    if bytes.len() > limits.module_bytes {
        return Err(invalid("module byte limit exceeded"));
    }
    let rest = bytes
        .strip_prefix(b"\0asm\x01\0\0\0")
        .ok_or(CompileError::MalformedModuleHeader)?;
    let mut module = Reader {
        bytes: rest,
        section: 0,
    };
    let mut info = Framing::default();
    let mut budget = Budget {
        entries: limits.vector_entries,
    };
    let mut prev = 0;
    let mut data_count = None;
    while !module.bytes.is_empty() {
        info.section_count += 1;
        if info.section_count > limits.sections {
            return Err(invalid("section count limit exceeded"));
        }
        let id = module.byte()?;
        module.section = id;
        let len = module.u32()? as usize;
        if len > limits.section_bytes {
            return Err(invalid("section byte limit exceeded"));
        }
        let mut r = Reader {
            bytes: module.take(len)?,
            section: id,
        };
        if id == 0 {
            r.name(limits.name_bytes)?;
            continue;
        }
        let current = rank(id)?;
        if current <= prev {
            return Err(invalid("duplicate or out-of-order section"));
        }
        prev = current;
        if id == 8 {
            r.u32()?;
            r.end()?;
            continue;
        }
        if id == 12 {
            data_count = Some(r.u32()?);
            r.end()?;
            continue;
        }
        let n = budget.count(&mut r)?;
        match id {
            3 => info.function_count = n,
            10 => info.code_count = n,
            11 => info.data_segments = n,
            _ => {}
        }
        for _ in 0..n {
            entry(&mut r, limits, &mut budget)?;
        }
        r.end()?;
    }
    if info.function_count != info.code_count {
        return Err(invalid("function and code counts differ"));
    }
    if data_count.is_some_and(|n| n != info.data_segments) {
        return Err(invalid("data count differs from segments"));
    }
    Ok(info)
}

/// Enforce framing limits and pass the same immutable input to the compiler's
/// type validator. Only its successful typed output is returned.
pub fn validate_with<T>(
    bytes: &[u8],
    limits: Limits,
    validate_types: impl FnOnce(&[u8], Limits, Framing) -> Checked<T>,
) -> Checked<T> {
    let info = preflight(bytes, limits)?;
    validate_types(bytes, limits, info)
}
