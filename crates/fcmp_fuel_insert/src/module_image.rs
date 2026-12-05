//! Reserve private globals and two accessor functions without renumbering any source index.
use super::*;
use fcmp_global_init_valid::ExternalType;
use fcmp_module_sections::Module;

pub(super) struct Image {
    pub bytes: Vec<u8>,
    pub remaining: u32,
    pub reset: u32,
    pub start: Option<u32>,
}
fn word(n: usize) -> Result<u32> {
    u32::try_from(n).map_err(|_| bad("Wasm index exceeds u32"))
}
fn uleb(mut n: u32, out: &mut Vec<u8>) {
    loop {
        let low = (n & 127) as u8;
        n >>= 7;
        out.push(if n == 0 { low } else { low | 128 });
        if n == 0 {
            break;
        }
    }
}
fn indexed(op: u8, n: u32, out: &mut Vec<u8>) {
    out.push(op);
    uleb(n, out)
}
fn entry(bytes: &[u8], out: &mut Vec<u8>) -> Result<()> {
    uleb(word(bytes.len())?, out);
    out.extend_from_slice(bytes);
    Ok(())
}
fn section(id: u8, payload: &[u8], out: &mut Vec<u8>) -> Result<()> {
    out.push(id);
    entry(payload, out)
}
fn group<'a>(module: &Module<'a>, id: u8) -> Result<(u32, &'a [u8])> {
    if let Some(s) = module.sections().iter().find(|s| s.id == id) {
        let mut i = 0;
        let n = leb(s.payload, &mut i)?;
        Ok((n, &s.payload[i..]))
    } else {
        Ok((0, &[]))
    }
}
impl Image {
    pub fn make(bytes: &[u8]) -> Result<Self> {
        let plan = fcmp_global_init_valid::validate_module(bytes)?;
        let m = plan.module();
        let reset = word(m.function_types().len())?;
        reset
            .checked_add(1)
            .ok_or_else(|| bad("fuel function indices overflow"))?;
        let imported = word(
            plan.imports()
                .iter()
                .filter(|i| matches!(i.ty, ExternalType::Global(_)))
                .count(),
        )?;
        let remaining = imported
            .checked_add(group(m, 6)?.0)
            .ok_or_else(|| bad("fuel global index overflow"))?;
        let exhausted = remaining
            .checked_add(1)
            .ok_or_else(|| bad("fuel flag index overflow"))?;
        let first_type = word(m.types().len())?;
        let second_type = first_type
            .checked_add(1)
            .ok_or_else(|| bad("fuel type index overflow"))?;
        let mut bindings = Vec::new();
        uleb(first_type, &mut bindings);
        uleb(second_type, &mut bindings);
        // (i64)->(), ()->(i64,i32); neither helper runs in the guest's metered control flow.
        let types = vec![0x60, 1, 0x7e, 0, 0x60, 0, 2, 0x7e, 0x7f];
        let globals = vec![0x7e, 1, 0x42, 0, 0x0b, 0x7f, 1, 0x41, 0, 0x0b];
        let mut reset_body = vec![0, 0x20, 0];
        indexed(0x24, remaining, &mut reset_body);
        reset_body.extend([0x41, 0]);
        indexed(0x24, exhausted, &mut reset_body);
        reset_body.push(0x0b);
        let mut inspect_body = vec![0];
        indexed(0x23, remaining, &mut inspect_body);
        indexed(0x23, exhausted, &mut inspect_body);
        inspect_body.push(0x0b);
        let mut bodies = Vec::new();
        entry(&reset_body, &mut bodies)?;
        entry(&inspect_body, &mut bodies)?;
        let mut out = b"\0asm\x01\0\0\0".to_vec();
        // This private image is used to instantiate SSA. Preserve custom sections; their positions
        // are irrelevant to the validated module's execution. The original start runs after reset.
        for s in m.sections().iter().filter(|s| s.id == 0) {
            section(0, s.payload, &mut out)?
        }
        for id in [1, 2, 3, 4, 5, 6, 7, 9, 12, 10, 11] {
            let addition = match id {
                1 => Some(&types),
                3 => Some(&bindings),
                6 => Some(&globals),
                10 => Some(&bodies),
                _ => None,
            };
            if let Some(new) = addition {
                let (count, old) = group(m, id)?;
                let mut payload = Vec::new();
                uleb(
                    count
                        .checked_add(2)
                        .ok_or_else(|| bad("fuel section count overflow"))?,
                    &mut payload,
                );
                payload.extend(old);
                payload.extend(new);
                section(id, &payload, &mut out)?;
            } else if let Some(s) = m.sections().iter().find(|s| s.id == id) {
                section(id, s.payload, &mut out)?
            }
        }
        Ok(Self {
            bytes: out,
            remaining,
            reset,
            start: m.start(),
        })
    }
}
