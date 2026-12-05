use super::*;
use execute::{bits, i32val, pop, u32v, Run};
use fcmp_instr_scalar::{Immediate as I, Instruction};
use fcmp_interp_simd::SimdInstruction;
use TrapReason::{OutOfBoundsMemoryAccess as MemoryTrap, UndefinedTableElement as TableTrap};

fn range(base: u32, count: u32, end: u64, reason: TrapReason) -> Run<()> {
    if u64::from(base) + u64::from(count) > end {
        Err(reason.into())
    } else {
        Ok(())
    }
}
fn memory_range(s: &Store, a: Address, base: u32, count: u32) -> Run<()> {
    range(
        base,
        count,
        u64::from(s.memory_pages(a)?) * 65536,
        MemoryTrap,
    )
}
fn table_range(s: &Store, a: Address, base: u32, count: u32) -> Run<()> {
    range(base, count, u64::from(s.table_size(a)?), TableTrap)
}
fn read(s: &Store, a: Address, base: u32, out: &mut [u8]) -> Run<()> {
    memory_range(s, a, base, out.len() as u32)?;
    for (j, b) in out.iter_mut().enumerate() {
        *b = s.memory_byte(a, base + j as u32)?;
    }
    Ok(())
}
pub(crate) fn scalar(
    s: &mut Store,
    l: &Linked,
    limits: Limits,
    i: &Instruction,
    st: &mut Vec<Value>,
) -> Run<()> {
    let a = l.instance.memory(0)?;
    if i.opcode == 0x3f {
        st.push(u32v(s.memory_pages(a)?));
        return Ok(());
    }
    if i.opcode == 0x40 {
        let delta = i32val(pop(st)?)?;
        st.push(u32v(
            s.grow_memory(a, delta, limits.memory_pages)?
                .unwrap_or(u32::MAX),
        ));
        return Ok(());
    }
    let I::Mem(mem) = i.immediate else {
        return Err(bad("missing memory immediate").into());
    };
    let width = match i.opcode {
        0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4,
        0x29 | 0x2b | 0x37 | 0x39 => 8,
        0x2c | 0x2d | 0x30 | 0x31 | 0x3a | 0x3c => 1,
        _ => 2,
    };
    let value = if i.opcode >= 0x36 {
        Some(bits(pop(st)?)?)
    } else {
        None
    };
    let addr = i32val(pop(st)?)?
        .checked_add(mem.offset)
        .ok_or(MemoryTrap)?;
    if let Some(v) = value {
        let raw = match v {
            WasmVal::I32(n) | WasmVal::F32Bits(n) => u64::from(n),
            WasmVal::I64(n) | WasmVal::F64Bits(n) => n,
            _ => return Err(bad("invalid scalar store").into()),
        };
        s.write_memory(a, addr, &raw.to_le_bytes()[..width])
            .map_err(|_| MemoryTrap)?;
    } else {
        let mut raw = [0; 8];
        read(s, a, addr, &mut raw[..width])?;
        if matches!(i.opcode, 0x2c | 0x2e | 0x30 | 0x32 | 0x34) && raw[width - 1] & 128 != 0 {
            raw[width..].fill(255)
        }
        let n = u64::from_le_bytes(raw);
        st.push(Value::Bits(match i.opcode {
            0x28 | 0x2c..=0x2f => WasmVal::I32(n as u32),
            0x2a => WasmVal::F32Bits(n as u32),
            0x2b => WasmVal::F64Bits(n),
            _ => WasmVal::I64(n),
        }));
    }
    Ok(())
}
pub(crate) fn vector(
    s: &mut Store,
    l: &Linked,
    stack: &mut Vec<Value>,
    kernel: &SimdInstruction,
    access: Option<&compile::VectorAccess>,
) -> Run<()> {
    let n = kernel.signature().0.len();
    let start = stack
        .len()
        .checked_sub(n)
        .ok_or_else(|| bad("SIMD underflow"))?;
    let mut args = stack.drain(start..).map(bits).collect::<Run<Vec<_>>>()?;
    let mut window = [0; 16];
    let address = if let Some(w) = access {
        let a = l.instance.memory(0)?;
        let Some(WasmVal::I32(base)) = args.first_mut() else {
            return Err(bad("missing SIMD memory address").into());
        };
        let ea = base.checked_add(w.offset).ok_or(MemoryTrap)?;
        read(s, a, ea, &mut window[..w.width])?;
        *base = 0;
        Some((a, ea, w))
    } else {
        None
    };
    match kernel.evaluate(&args, &mut window, 1)? {
        ExecutionOutcome::Values { results, .. } => {
            stack.extend(results.into_iter().map(Value::Bits))
        }
        ExecutionOutcome::Trapped { reason, .. } => return Err(reason.into()),
    }
    if let Some((a, ea, w)) = address {
        if w.write {
            s.write_memory(a, ea, &window[..w.width])?;
        }
    }
    Ok(())
}
pub(crate) fn bulk(
    s: &mut Store,
    l: &mut Linked,
    limits: Limits,
    i: &Instruction,
    st: &mut Vec<Value>,
) -> Run<()> {
    let op = i.subopcode.ok_or_else(|| bad("missing bulk opcode"))?;
    let (a, b) = match i.immediate {
        I::Index(a) => (a, 0),
        I::Pair(a, b) => (a, b),
        _ => return Err(bad("invalid bulk immediate").into()),
    };
    match op {
        9 => {
            l.dropped_data.insert(a);
            return Ok(());
        }
        13 => {
            l.dropped_elements.insert(a);
            return Ok(());
        }
        16 => {
            st.push(u32v(s.table_size(l.instance.table(a)?)?));
            return Ok(());
        }
        _ => (),
    }
    let n = i32val(pop(st)?)?;
    if op == 15 {
        let val = pop(st)?;
        let old = s.grow_table(l.instance.table(a)?, n, val, limits.table_elements)?;
        st.push(u32v(old.unwrap_or(u32::MAX)));
        return Ok(());
    }
    let middle = pop(st)?;
    let dst = i32val(pop(st)?)?;
    match op {
        8 => {
            let m = l.instance.memory(b)?;
            let src = i32val(middle)?;
            let data = if l.dropped_data.contains(&a) {
                &[]
            } else {
                l.instance.passive_data(a)?
            };
            range(src, n, data.len() as u64, MemoryTrap)?;
            memory_range(s, m, dst, n)?;
            s.write_memory(m, dst, &data[src as usize..src as usize + n as usize])?;
        }
        10 => {
            let m = l.instance.memory(a)?;
            let source = l.instance.memory(b)?;
            let src = i32val(middle)?;
            memory_range(s, m, dst, n)?;
            memory_range(s, source, src, n)?;
            for j in 0..n {
                let k = if source == m && src < dst {
                    n - 1 - j
                } else {
                    j
                };
                let byte = s.memory_byte(source, src + k)?;
                s.write_memory(m, dst + k, &[byte])?;
            }
        }
        11 => {
            let m = l.instance.memory(a)?;
            memory_range(s, m, dst, n)?;
            let fill = [i32val(middle)? as u8; 256];
            let mut j = 0;
            while j < n {
                let count = (n - j).min(256);
                s.write_memory(m, dst + j, &fill[..count as usize])?;
                j += count;
            }
        }
        12 => {
            let table = l.instance.table(b)?;
            let src = i32val(middle)?;
            let elements = if l.dropped_elements.contains(&a) {
                &[]
            } else {
                l.instance.passive_elements(a)?
            };
            range(src, n, elements.len() as u64, TableTrap)?;
            table_range(s, table, dst, n)?;
            for j in 0..n {
                s.set_table(table, dst + j, elements[(src + j) as usize])?;
            }
        }
        14 => {
            let table = l.instance.table(a)?;
            let source = l.instance.table(b)?;
            let src = i32val(middle)?;
            table_range(s, table, dst, n)?;
            table_range(s, source, src, n)?;
            for j in 0..n {
                let k = if source == table && src < dst {
                    n - 1 - j
                } else {
                    j
                };
                let val = s.table_value(source, src + k)?;
                s.set_table(table, dst + k, val)?;
            }
        }
        17 => {
            let table = l.instance.table(a)?;
            table_range(s, table, dst, n)?;
            for j in 0..n {
                s.set_table(table, dst + j, middle)?;
            }
        }
        _ => return Err(bad("unknown bulk instruction").into()),
    }
    Ok(())
}
