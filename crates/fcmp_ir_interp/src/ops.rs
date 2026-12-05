use super::*;
use fcmp_cfg_lifter::{Scalar, Simd};
use fcmp_instr_simd128::Immediate as VectorImm;
use fcmp_interp_alu::AluError;

fn one<const N: usize>(v: &[Value]) -> Result<[Value; N]> {
    v.try_into().map_err(|_| bad("bad operation arity"))
}
fn memory<'a>(s: &'a mut State<'_>) -> Eval<&'a mut LinearMemory> {
    Ok(s.memory
        .as_mut()
        .ok_or_else(|| bad("missing linear memory"))?)
}
fn scalar_memory(i: &Scalar, x: &[Value], s: &mut State<'_>) -> Eval<Vec<Value>> {
    let m = memory(s)?;
    let op = i.opcode;
    if op == 0x3f {
        one::<0>(x)?;
        return Ok(vec![int(m.size())]);
    }
    if op == 0x40 {
        let [d] = one(x)?;
        return Ok(vec![int(m.grow(i32val(d)?))]);
    }
    let I::Mem(arg) = i.immediate else {
        return Err(bad("missing scalar memarg").into());
    };
    if arg.mem_idx != 0 {
        return Err(bad("unknown memory index").into());
    }
    let w = match op {
        0x29 | 0x2b | 0x37 | 0x39 => 8,
        0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4,
        0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2,
        _ => 1,
    };
    if op >= 0x36 {
        let [addr, val] = one(x)?;
        let raw = match (op, bits(val)?) {
            (0x36 | 0x3a | 0x3b, WasmVal::I32(n)) | (0x38, WasmVal::F32Bits(n)) => u64::from(n),
            (0x37 | 0x3c..=0x3e, WasmVal::I64(n)) | (0x39, WasmVal::F64Bits(n)) => n,
            _ => return Err(bad("incorrect store operand type").into()),
        };
        m.write(i32val(addr)?, arg.offset, &raw.to_le_bytes()[..w])?;
        return Ok(vec![]);
    }
    let [addr] = one(x)?;
    let mut raw = [0; 8];
    m.read(i32val(addr)?, arg.offset, &mut raw[..w])?;
    if matches!(op, 0x2c | 0x2e | 0x30 | 0x32 | 0x34) && raw[w - 1] & 128 != 0 {
        raw[w..].fill(255)
    }
    let n = u64::from_le_bytes(raw);
    Ok(vec![Value::Bits(match op {
        0x2a => WasmVal::F32Bits(n as u32),
        0x2b => WasmVal::F64Bits(n),
        0x28 | 0x2c..=0x2f => WasmVal::I32(n as u32),
        _ => WasmVal::I64(n),
    })])
}
fn leb(mut n: u32, b: &mut Vec<u8>) {
    loop {
        let low = (n & 127) as u8;
        n >>= 7;
        b.push(if n == 0 { low } else { low | 128 });
        if n == 0 {
            break;
        }
    }
}
fn vector(i: &Simd, x: &[Value], s: &mut State<'_>) -> Eval<Vec<Value>> {
    let mut raw = vec![0xfd];
    let code = i.opcode();
    leb(code, &mut raw);
    let mut window = [0; 16];
    let mut local = x.iter().copied().map(bits).collect::<Result<Vec<_>>>()?;
    let mut write = None;
    match i.immediate() {
        VectorImm::None => {}
        VectorImm::Constant(v) | VectorImm::Shuffle(v) => raw.extend(v),
        VectorImm::Lane(n) => raw.push(n),
        VectorImm::Memory { offset, lane, .. } => {
            raw.extend([0, 0]);
            raw.extend(lane);
            let width = match code {
                0 | 11 => 16,
                1..=6 | 10 | 87 | 91 | 93 => 8,
                7 | 84 | 88 => 1,
                8 | 85 | 89 => 2,
                9 | 86 | 90 | 92 => 4,
                _ => return Err(bad("unknown SIMD memory width").into()),
            };
            let addr = i32val(*x.first().ok_or_else(|| bad("missing SIMD address"))?)?;
            memory(s)?.read(addr, offset, &mut window[..width])?;
            if matches!(code, 11 | 88..=91) {
                write = Some((addr, offset, width))
            }
            local[0] = WasmVal::I32(0);
        }
    }
    let (kernel, _) = fcmp_interp_simd::SimdInstruction::decode(&raw, s.memory.is_some())?;
    match kernel.evaluate(&local, &mut window, 1)? {
        ExecutionOutcome::Values { results, .. } => {
            if let Some((a, o, w)) = write {
                memory(s)?.write(a, o, &window[..w])?
            };
            Ok(results.into_iter().map(Value::Bits).collect())
        }
        ExecutionOutcome::Trapped { reason, .. } => Err(reason.into()),
    }
}
pub(super) fn apply(op: &Opcode, x: &[Value], s: &mut State<'_>) -> Eval<Vec<Value>> {
    let i = match op {
        Opcode::Simd(i) => return vector(i, x, s),
        Opcode::Scalar(i) => i,
    };
    let v = match (i.opcode, &i.immediate) {
        (0x1a, _) => {
            one::<1>(x)?;
            return Ok(vec![]);
        }
        (0x1b | 0x1c, _) => {
            let [a, b, c] = one(x)?;
            if a.ty() != b.ty() {
                return Err(bad("select operand types differ").into());
            }
            if i32val(c)? != 0 {
                a
            } else {
                b
            }
        }
        (0x23, I::Index(n)) => {
            one::<0>(x)?;
            s.store.global(s.instance.global(*n)?)?
        }
        (0x24, I::Index(n)) => {
            let [v] = one(x)?;
            s.store.set_global(s.instance.global(*n)?, v)?;
            return Ok(vec![]);
        }
        (0x25, I::Index(n)) => {
            let [k] = one(x)?;
            s.store
                .table_value(s.instance.table(*n)?, i32val(k)?)
                .map_err(|_| TrapReason::UndefinedTableElement)?
        }
        (0x26, I::Index(n)) => {
            let [k, v] = one(x)?;
            let t = s.instance.table(*n)?;
            let k = i32val(k)?;
            if k >= s.store.table_size(t)? {
                return Err(TrapReason::UndefinedTableElement.into());
            }
            s.store.set_table(t, k, v)?;
            return Ok(vec![]);
        }
        (0x28..=0x40, _) => return scalar_memory(i, x, s),
        (0x41, I::Bits32(n)) => int(*n),
        (0x42, I::Bits64(n)) => Value::Bits(WasmVal::I64(*n)),
        (0x43, I::Bits32(n)) => Value::Bits(WasmVal::F32Bits(*n)),
        (0x44, I::Bits64(n)) => Value::Bits(WasmVal::F64Bits(*n)),
        (0xd0, I::Type(t)) if matches!(t, ValType::FuncRef | ValType::ExternRef) => zero(*t),
        (0xd1, _) => {
            let [v] = one(x)?;
            match v {
                Value::Func(r) => int(r.is_none() as u32),
                Value::Extern(r) => int(r.is_none() as u32),
                _ => return Err(bad("is_null requires a reference").into()),
            }
        }
        (0xd2, I::Index(n)) => {
            let Address::Func(a) = s.instance.function(*n)? else {
                return Err(bad("function reference expected").into());
            };
            Value::Func(Some(a))
        }
        (0xfc, _) if !matches!(i.subopcode, Some(0..=7)) => return bulk(i, x, s),
        (0x45..=0xc4 | 0xfc, _) => {
            let mut st = x.iter().copied().map(bits).collect::<Result<Vec<_>>>()?;
            fcmp_interp_alu::evaluate(i, &mut st).map_err(|e| match e {
                AluError::Compile(e) => Fault::Compile(e),
                AluError::Trap(t) => Fault::Trap(t),
            })?;
            return Ok(st.into_iter().map(Value::Bits).collect());
        }
        _ => return Err(bad("non-executable SSA opcode").into()),
    };
    Ok(vec![v])
}
fn range(base: u32, len: u32, end: u64, t: TrapReason) -> Eval<()> {
    if u64::from(base) + u64::from(len) > end {
        Err(t.into())
    } else {
        Ok(())
    }
}
fn bulk(i: &Scalar, x: &[Value], s: &mut State<'_>) -> Eval<Vec<Value>> {
    use TrapReason::{OutOfBoundsMemoryAccess as M, UndefinedTableElement as T};
    let (a, b) = match i.immediate {
        I::Index(a) => (a, 0),
        I::Pair(a, b) => (a, b),
        _ => return Err(bad("invalid bulk immediate").into()),
    };
    let op = i.subopcode.ok_or_else(|| bad("missing bulk subopcode"))?;
    match op {
        9 => {
            one::<0>(x)?;
            s.instance.passive_data(a)?;
            s.dropped_data.insert(a);
        }
        13 => {
            one::<0>(x)?;
            s.instance.passive_elements(a)?;
            s.dropped_elements.insert(a);
        }
        15 => {
            let [v, n] = one(x)?;
            let t = s.instance.table(a)?;
            return Ok(vec![int(s
                .store
                .grow_table(t, i32val(n)?, v, u32::MAX)?
                .unwrap_or(u32::MAX))]);
        }
        16 => {
            one::<0>(x)?;
            return Ok(vec![int(s.store.table_size(s.instance.table(a)?)?)]);
        }
        _ => {
            let [dst, mid, n] = one(x)?;
            let dst = i32val(dst)?;
            let n = i32val(n)?;
            match op {
                8 => {
                    let from = i32val(mid)?;
                    let data = if s.dropped_data.contains(&a) {
                        &[]
                    } else {
                        s.instance.passive_data(a)?
                    };
                    range(from, n, data.len() as u64, M)?;
                    memory(s)?.write(dst, 0, &data[from as usize..from as usize + n as usize])?
                }
                10 => memory(s)?.copy(dst, i32val(mid)?, n)?,
                11 => memory(s)?.fill(dst, i32val(mid)? as u8, n)?,
                12 => {
                    let from = i32val(mid)?;
                    let src = if s.dropped_elements.contains(&a) {
                        &[]
                    } else {
                        s.instance.passive_elements(a)?
                    };
                    let t = s.instance.table(b)?;
                    range(from, n, src.len() as u64, T)?;
                    range(dst, n, u64::from(s.store.table_size(t)?), T)?;
                    for j in 0..n {
                        s.store.set_table(t, dst + j, src[(from + j) as usize])?
                    }
                }
                14 => {
                    let from = i32val(mid)?;
                    let st = s.instance.table(b)?;
                    let dt = s.instance.table(a)?;
                    range(from, n, u64::from(s.store.table_size(st)?), T)?;
                    range(dst, n, u64::from(s.store.table_size(dt)?), T)?;
                    for j in 0..n {
                        let k = if st == dt && dst > from { n - 1 - j } else { j };
                        s.store
                            .set_table(dt, dst + k, s.store.table_value(st, from + k)?)?
                    }
                }
                17 => {
                    let t = s.instance.table(a)?;
                    range(dst, n, u64::from(s.store.table_size(t)?), T)?;
                    for j in 0..n {
                        s.store.set_table(t, dst + j, mid)?
                    }
                }
                _ => return Err(bad("unknown bulk operation").into()),
            }
        }
    }
    Ok(vec![])
}
