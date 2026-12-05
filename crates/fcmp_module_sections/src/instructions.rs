use super::{bad, fixed::fixed, index, reader::Reader, CompileError, FuncSig, Module, ValType};
use ValType::*;
type Result<T> = std::result::Result<T, CompileError>;
fn one(t: ValType) -> &'static [ValType] {
    match t {
        I32 => &[I32],
        I64 => &[I64],
        F32 => &[F32],
        F64 => &[F64],
        V128 => &[V128],
        FuncRef => &[FuncRef],
        ExternRef => &[ExternRef],
    }
}
#[derive(Clone, Copy)]
struct Frame<'a> {
    op: u8,
    params: &'a [ValType],
    results: &'a [ValType],
    height: usize,
    dead: bool,
}
struct Stack<'a> {
    vals: Vec<Option<ValType>>,
    frames: Vec<Frame<'a>>,
}
impl<'a> Stack<'a> {
    fn frame(&self) -> Result<Frame<'a>> {
        self.frames
            .last()
            .copied()
            .ok_or(CompileError::ControlFrameUnbalanced { depth: 0 })
    }
    fn any(&mut self) -> Result<Option<ValType>> {
        let f = self.frame()?;
        if self.vals.len() == f.height {
            if f.dead {
                return Ok(None);
            }
            return Err(bad("operand stack underflow"));
        }
        self.vals
            .pop()
            .ok_or_else(|| bad("operand stack underflow"))
    }
    fn pop(&mut self, t: ValType) -> Result<()> {
        let f = self.frame()?;
        if self.vals.len() == f.height && !f.dead {
            return Err(CompileError::OperandStackTypeMismatch {
                expected: t,
                actual: None,
            });
        }
        let a = self.any()?;
        if a.is_some_and(|s| s != t) {
            return Err(CompileError::OperandStackTypeMismatch {
                expected: t,
                actual: a,
            });
        }
        Ok(())
    }
    fn pops(&mut self, ts: &[ValType]) -> Result<()> {
        for &t in ts.iter().rev() {
            self.pop(t)?;
        }
        Ok(())
    }
    fn pushes(&mut self, ts: &[ValType]) {
        self.vals.extend(ts.iter().copied().map(Some));
    }
    fn push(&mut self, t: ValType) {
        self.vals.push(Some(t));
    }
    fn enter(&mut self, op: u8, params: &'a [ValType], results: &'a [ValType]) {
        self.frames.push(Frame {
            op,
            params,
            results,
            height: self.vals.len(),
            dead: false,
        });
        self.pushes(params);
    }
    fn close(&mut self) -> Result<Frame<'a>> {
        let f = self.frame()?;
        self.pops(f.results)?;
        if self.vals.len() != f.height {
            return Err(bad("extra operands at control boundary"));
        }
        self.frames.pop();
        Ok(f)
    }
    fn stop(&mut self) -> Result<()> {
        let h = self.frame()?.height;
        self.vals.truncate(h);
        if let Some(f) = self.frames.last_mut() {
            f.dead = true;
        }
        Ok(())
    }
    fn label(&self, depth: u32) -> Result<&'a [ValType]> {
        let f = self
            .frames
            .iter()
            .rev()
            .nth(depth as usize)
            .ok_or(CompileError::UnknownIndex {
                kind: "label",
                index: depth,
            })?;
        Ok(if f.op == 3 { f.params } else { f.results })
    }
    // Check a label target against the current operands without replacing polymorphic Unknowns.
    fn check_label(&self, types: &[ValType]) -> Result<()> {
        let f = self.frame()?;
        let available = &self.vals[f.height..];
        if !f.dead && available.len() < types.len() {
            return Err(bad("branch operands missing"));
        }
        for (&t, &v) in types.iter().rev().zip(available.iter().rev()) {
            if v.is_some_and(|a| a != t) {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected: t,
                    actual: v,
                });
            }
        }
        Ok(())
    }
}
fn block<'a>(r: &mut Reader<'_>, m: &'a Module<'_>) -> Result<(&'a [ValType], &'a [ValType])> {
    let b = *r.rest.first().ok_or_else(|| r.bounds())?;
    if b == 0x40 {
        r.byte()?;
        return Ok((&[], &[]));
    }
    if let Some(t) = ValType::from_wasm_byte(b) {
        r.byte()?;
        return Ok((&[], one(t)));
    }
    let n = r.signed(33)?;
    let i = u32::try_from(n).map_err(|_| bad("invalid block type"))?;
    let s = index(&m.types, i, "type")?;
    Ok((&s.params, &s.results))
}
fn memzero(r: &mut Reader<'_>, m: &Module<'_>) -> Result<()> {
    if r.byte()? != 0 {
        return Err(bad("reserved memory byte must be zero"));
    }
    m.memory(0)
}
fn data(r: &mut Reader<'_>, m: &Module<'_>) -> Result<()> {
    let i = r.unsigned()?;
    if i >= m
        .data_count
        .ok_or_else(|| bad("data index requires data count section"))?
    {
        return Err(CompileError::UnknownIndex {
            kind: "data",
            index: i,
        });
    }
    Ok(())
}
fn bulk(r: &mut Reader<'_>, m: &Module<'_>, st: &mut Stack<'_>, op: u32) -> Result<()> {
    match op {
        8 => {
            data(r, m)?;
            memzero(r, m)?;
            st.pops(&[I32, I32, I32])?;
        }
        9 => data(r, m)?,
        10 => {
            memzero(r, m)?;
            memzero(r, m)?;
            st.pops(&[I32, I32, I32])?;
        }
        11 => {
            memzero(r, m)?;
            st.pops(&[I32, I32, I32])?;
        }
        12 => {
            let e = *index(&m.elements, r.unsigned()?, "element")?;
            let t = *index(&m.tables, r.unsigned()?, "table")?;
            if e != t {
                return Err(bad("table.init type mismatch"));
            }
            st.pops(&[I32, I32, I32])?;
        }
        13 => {
            index(&m.elements, r.unsigned()?, "element")?;
        }
        14 => {
            let a = index(&m.tables, r.unsigned()?, "table")?;
            let b = index(&m.tables, r.unsigned()?, "table")?;
            if a != b {
                return Err(bad("table.copy type mismatch"));
            }
            st.pops(&[I32, I32, I32])?;
        }
        15..=17 => {
            let t = *index(&m.tables, r.unsigned()?, "table")?;
            match op {
                15 => {
                    st.pops(&[t, I32])?;
                    st.push(I32);
                }
                16 => st.push(I32),
                _ => st.pops(&[I32, t, I32])?,
            }
        }
        _ => return Err(bad("unknown bulk operation")),
    }
    Ok(())
}
fn numeric(
    r: &mut Reader<'_>,
    m: &Module<'_>,
    st: &mut Stack<'_>,
    prefix: u8,
    op: u32,
) -> Result<()> {
    let (args, result, bytes) =
        fixed(prefix, op).ok_or_else(|| bad("unknown numeric instruction"))?;
    if bytes != 0 {
        m.memory(0)?;
        let align = r.unsigned()?;
        r.unsigned()?;
        if align > bytes.trailing_zeros() {
            return Err(bad("alignment exceeds natural width"));
        }
    }
    st.pops(args)?;
    if let Some(t) = result {
        st.push(t);
    }
    Ok(())
}
pub(super) fn validate(m: &Module<'_>, sig: &FuncSig, body: &[u8]) -> Result<()> {
    let mut r = Reader { rest: body, id: 10 };
    // Keep run lengths compressed; local.get on a large run needs no expansion.
    let mut locals = Vec::new();
    let mut end = u32::try_from(sig.params.len()).map_err(|_| bad("parameter count overflow"))?;
    for _ in 0..r.count()? {
        let n = r.unsigned()?;
        let t = r.val()?;
        end = end
            .checked_add(n)
            .ok_or_else(|| bad("local index space overflow"))?;
        if n != 0 {
            locals.push((end, t));
        }
    }
    let mut st = Stack {
        vals: Vec::new(),
        frames: Vec::new(),
    };
    st.enter(0xff, &[], &sig.results);
    loop {
        if r.rest.first() == Some(&0xfd) {
            let frame = st.frame()?;
            let (_, consumed) = fcmp_simd_validator::validate_one(
                r.rest,
                m.memories != 0,
                fcmp_simd_validator::Frame {
                    height: frame.height,
                    unreachable: frame.dead,
                },
                &mut st.vals,
            )?;
            r.take(consumed)?;
            continue;
        }
        let op = r.byte()?;
        match op {
            0 => st.stop()?,
            1 => {}
            2..=4 => {
                let (params, results) = block(&mut r, m)?;
                if op == 4 {
                    st.pop(I32)?;
                }
                st.pops(params)?;
                st.enter(op, params, results);
            }
            5 => {
                let f = st.close()?;
                if f.op != 4 {
                    return Err(bad("else without matching if"));
                }
                st.enter(5, f.params, f.results);
            }
            11 => {
                let f = st.close()?;
                if f.op == 4 && f.params != f.results {
                    return Err(bad("implicit else type mismatch"));
                }
                if st.frames.is_empty() {
                    return r.finish();
                }
                st.pushes(f.results);
            }
            12 | 13 => {
                let label = st.label(r.unsigned()?)?;
                if op == 13 {
                    st.pop(I32)?;
                }
                st.pops(label)?;
                if op == 13 {
                    st.pushes(label);
                } else {
                    st.stop()?;
                }
            }
            14 => {
                let n = r.count()?;
                st.pop(I32)?;
                let mut arity = None;
                for _ in 0..=n {
                    let types = st.label(r.unsigned()?)?;
                    if arity.replace(types.len()).is_some_and(|a| a != types.len()) {
                        return Err(bad("br_table target arity mismatch"));
                    }
                    st.check_label(types)?;
                }
                st.stop()?;
            }
            15 => {
                st.pops(&sig.results)?;
                st.stop()?;
            }
            16 | 17 => {
                let f = if op == 16 {
                    m.signature(r.unsigned()?)?
                } else {
                    let ty = index(&m.types, r.unsigned()?, "type")?;
                    if *index(&m.tables, r.unsigned()?, "table")? != FuncRef {
                        return Err(bad("call_indirect requires funcref table"));
                    }
                    st.pop(I32)?;
                    ty
                };
                st.pops(&f.params)?;
                st.pushes(&f.results);
            }
            0x1a => {
                st.any()?;
            }
            0x1b => {
                st.pop(I32)?;
                let b = st.any()?;
                let a = st.any()?;
                let ty = a.or(b);
                if a.is_some() && b.is_some() && a != b || matches!(ty, Some(FuncRef | ExternRef)) {
                    return Err(bad(
                        "untyped select requires matching numeric/vector operands",
                    ));
                }
                st.vals.push(ty);
            }
            0x1c => {
                if r.unsigned()? != 1 {
                    return Err(bad("typed select requires one result type"));
                }
                let t = r.val()?;
                st.pops(&[t, t, I32])?;
                st.push(t);
            }
            0x20..=0x22 => {
                let i = r.unsigned()?;
                let t = if let Some(&p) = sig.params.get(i as usize) {
                    p
                } else {
                    locals
                        .get(locals.partition_point(|&(end, _)| end <= i))
                        .map(|v| v.1)
                        .ok_or(CompileError::UnknownIndex {
                            kind: "local",
                            index: i,
                        })?
                };
                if op != 0x20 {
                    st.pop(t)?;
                }
                if op != 0x21 {
                    st.push(t);
                }
            }
            0x23 | 0x24 => {
                let &(t, mutable) = index(&m.globals, r.unsigned()?, "global")?;
                if op == 0x24 {
                    if !mutable {
                        return Err(bad("immutable global.set"));
                    }
                    st.pop(t)?;
                } else {
                    st.push(t);
                }
            }
            0x25 | 0x26 => {
                let t = *index(&m.tables, r.unsigned()?, "table")?;
                if op == 0x25 {
                    st.pop(I32)?;
                    st.push(t);
                } else {
                    st.pops(&[I32, t])?;
                }
            }
            0x3f | 0x40 => {
                memzero(&mut r, m)?;
                if op == 0x40 {
                    st.pop(I32)?;
                }
                st.push(I32);
            }
            0x41 => {
                r.signed(32)?;
                st.push(I32);
            }
            0x42 => {
                r.signed(64)?;
                st.push(I64);
            }
            0x43 => {
                r.take(4)?;
                st.push(F32);
            }
            0x44 => {
                r.take(8)?;
                st.push(F64);
            }
            0xd0 => st.push(r.reference()?),
            0xd1 => {
                if !matches!(st.any()?, None | Some(FuncRef | ExternRef)) {
                    return Err(bad("ref.is_null requires reference"));
                }
                st.push(I32);
            }
            0xd2 => {
                let i = r.unsigned()?;
                m.signature(i)?;
                if !m.refs.contains(&i) {
                    return Err(bad("undeclared function reference"));
                }
                st.push(FuncRef);
            }
            0xfc => {
                let sub = r.unsigned()?;
                if sub >= 8 {
                    bulk(&mut r, m, &mut st, sub)?;
                } else {
                    numeric(&mut r, m, &mut st, op, sub)?;
                }
            }
            x => numeric(&mut r, m, &mut st, 0, u32::from(x))?,
        }
    }
}
