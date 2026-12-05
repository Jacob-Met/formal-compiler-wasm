use super::*;

fn u(mut n: u32, out: &mut Vec<u8>) {
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        if n == 0 {
            out.push(b);
            break;
        }
        out.push(b | 128);
    }
}
fn s(mut n: i64, out: &mut Vec<u8>) {
    loop {
        let b = (n & 127) as u8;
        n >>= 7;
        if n == 0 && b & 64 == 0 || n == -1 && b & 64 != 0 {
            out.push(b);
            break;
        }
        out.push(b | 128);
    }
}
fn ty(t: ValType) -> u8 {
    match t {
        I32 => 0x7f,
        I64 => 0x7e,
        F32 => 0x7d,
        F64 => 0x7c,
        V128 => 0x7b,
        FuncRef => 0x70,
        ExternRef => 0x6f,
    }
}
fn vec_bytes(data: &[u8], out: &mut Vec<u8>) -> Result<()> {
    u(count(data.len())?, out);
    out.extend_from_slice(data);
    Ok(())
}
fn vec_types(ts: &[ValType], out: &mut Vec<u8>) -> Result<()> {
    u(count(ts.len())?, out);
    out.extend(ts.iter().copied().map(ty));
    Ok(())
}
fn section(id: u8, body: &[u8], out: &mut Vec<u8>) -> Result<()> {
    out.push(id);
    vec_bytes(body, out)
}
fn block(b: BlockType, out: &mut Vec<u8>) {
    match b {
        BlockType::Empty => out.push(0x40),
        BlockType::Value(t) => out.push(ty(t)),
        BlockType::Type(i) => s(i64::from(i), out),
    }
}

fn op(instruction: &Op, out: &mut Vec<u8>) {
    use Op::*;
    match instruction {
        Unreachable => out.push(0),
        Nop => out.push(1),
        Block(b) | Loop(b) | If(b) => {
            out.push(match instruction {
                Block(_) => 2,
                Loop(_) => 3,
                _ => 4,
            });
            block(*b, out);
        }
        Else => out.push(5),
        End => out.push(11),
        Br(i) | BrIf(i) | Call(i) | LocalGet(i) | LocalSet(i) | LocalTee(i) => {
            out.push(match instruction {
                Br(_) => 12,
                BrIf(_) => 13,
                Call(_) => 16,
                LocalGet(_) => 32,
                LocalSet(_) => 33,
                _ => 34,
            });
            u(*i, out);
        }
        Return => out.push(15),
        Drop => out.push(26),
        I32Const(v) => {
            out.push(65);
            s(i64::from(*v), out);
        }
        I64Const(v) => {
            out.push(66);
            s(*v, out);
        }
        F32Const(v) => {
            out.push(67);
            out.extend(v.to_le_bytes());
        }
        F64Const(v) => {
            out.push(68);
            out.extend(v.to_le_bytes());
        }
        Numeric(n) => out.push(n.code()),
        I32Load { align, offset } | I32Store { align, offset } => {
            out.push(if matches!(instruction, I32Load { .. }) {
                40
            } else {
                54
            });
            u(*align, out);
            u(*offset, out);
        }
        V128Const(v) => {
            out.extend([0xfd, 12]);
            out.extend(v);
        }
        I32x4Extract(lane) => out.extend([0xfd, 27, *lane]),
        I32x4Add => {
            out.push(0xfd);
            u(174, out);
        }
    }
}

pub(super) fn encode(m: &WasmModuleBuilder) -> Result<Vec<u8>> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    let mut sec = Vec::new();
    if !m.types.is_empty() {
        u(count(m.types.len())?, &mut sec);
        for t in &m.types {
            sec.push(0x60);
            vec_types(&t.params, &mut sec)?;
            vec_types(&t.results, &mut sec)?;
        }
        section(1, &sec, &mut out)?;
        sec.clear();
    }
    if !m.funcs.is_empty() {
        u(count(m.funcs.len())?, &mut sec);
        for f in &m.funcs {
            u(f.type_index, &mut sec);
        }
        section(3, &sec, &mut out)?;
        sec.clear();
    }
    if let Some((min, max)) = m.memory {
        sec.extend([1, max.is_some() as u8]);
        u(min, &mut sec);
        if let Some(n) = max {
            u(n, &mut sec);
        }
        section(5, &sec, &mut out)?;
        sec.clear();
    }
    if !m.exports.is_empty() {
        u(count(m.exports.len())?, &mut sec);
        for (name, e) in &m.exports {
            vec_bytes(name.as_bytes(), &mut sec)?;
            let (k, i) = match e {
                Export::Function(i) => (0, i),
                Export::Memory(i) => (2, i),
            };
            sec.push(k);
            u(*i, &mut sec);
        }
        section(7, &sec, &mut out)?;
        sec.clear();
    }
    if !m.funcs.is_empty() {
        u(count(m.funcs.len())?, &mut sec);
        let mut body = Vec::new();
        for f in &m.funcs {
            body.clear();
            u(count(f.locals.len())?, &mut body);
            for &(n, t) in &f.locals {
                u(n, &mut body);
                body.push(ty(t));
            }
            for i in &f.body {
                op(i, &mut body);
            }
            body.push(11);
            vec_bytes(&body, &mut sec)?;
        }
        section(10, &sec, &mut out)?;
        sec.clear();
    }
    if !m.data.is_empty() {
        u(count(m.data.len())?, &mut sec);
        for (offset, data) in &m.data {
            sec.extend([0, 65]);
            s(i64::from(*offset), &mut sec);
            sec.push(11);
            vec_bytes(data, &mut sec)?;
        }
        section(11, &sec, &mut out)?;
    }
    Ok(out)
}

struct Reader<'a> {
    bytes: &'a [u8],
    section: u8,
}
impl<'a> Reader<'a> {
    fn bounds(&self) -> CompileError {
        CompileError::SectionBoundsMismatch {
            section_id: self.section,
            remaining: self.bytes.len(),
        }
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        if n > self.bytes.len() {
            return Err(self.bounds());
        }
        let (a, b) = self.bytes.split_at(n);
        self.bytes = b;
        Ok(a)
    }
    fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }
    fn leb(&mut self, bits: u32, signed: bool) -> Result<i128> {
        let mut value = 0i128;
        for i in 0..bits.div_ceil(7) {
            let b = self
                .byte()
                .map_err(|_| CompileError::InvalidLeb128Encoding)?;
            value |= i128::from(b & 127) << (7 * i);
            if b & 128 == 0 {
                if signed && b & 64 != 0 {
                    value -= 1i128 << (7 * (i + 1));
                }
                let range = if signed {
                    -(1i128 << (bits - 1))..(1i128 << (bits - 1))
                } else {
                    0..(1i128 << bits)
                };
                return if range.contains(&value) {
                    Ok(value)
                } else {
                    Err(CompileError::InvalidLeb128Encoding)
                };
            }
        }
        Err(CompileError::InvalidLeb128Encoding)
    }
    fn uint(&mut self) -> Result<u32> {
        Ok(self.leb(32, false)? as u32)
    }
    fn blob(&mut self) -> Result<&'a [u8]> {
        let n = self.uint()? as usize;
        self.take(n)
    }
    fn len(&mut self) -> Result<usize> {
        let n = self.uint()? as usize;
        if n > self.bytes.len() {
            Err(self.bounds())
        } else {
            Ok(n)
        }
    }
    fn val(&mut self) -> Result<ValType> {
        let b = self.byte()?;
        ValType::from_wasm_byte(b).ok_or(CompileError::InvalidValTypeByte(b))
    }
    fn types(&mut self) -> Result<Vec<ValType>> {
        let n = self.len()?;
        (0..n).map(|_| self.val()).collect()
    }
    fn block(&mut self) -> Result<BlockType> {
        let b = *self.bytes.first().ok_or_else(|| self.bounds())?;
        if b == 0x40 {
            self.byte()?;
            return Ok(BlockType::Empty);
        }
        if let Some(t) = ValType::from_wasm_byte(b) {
            self.byte()?;
            return Ok(BlockType::Value(t));
        }
        let v = self.leb(33, true)?;
        u32::try_from(v)
            .map(BlockType::Type)
            .map_err(|_| err("invalid block type"))
    }
    fn op(&mut self) -> Result<Op> {
        let b = self.byte()?;
        Ok(match b {
            0 => Op::Unreachable,
            1 => Op::Nop,
            2 => Op::Block(self.block()?),
            3 => Op::Loop(self.block()?),
            4 => Op::If(self.block()?),
            5 => Op::Else,
            11 => Op::End,
            12 => Op::Br(self.uint()?),
            13 => Op::BrIf(self.uint()?),
            15 => Op::Return,
            16 => Op::Call(self.uint()?),
            26 => Op::Drop,
            32 => Op::LocalGet(self.uint()?),
            33 => Op::LocalSet(self.uint()?),
            34 => Op::LocalTee(self.uint()?),
            40 | 54 => {
                let align = self.uint()?;
                let offset = self.uint()?;
                if b == 40 {
                    Op::I32Load { align, offset }
                } else {
                    Op::I32Store { align, offset }
                }
            }
            65 => Op::I32Const(self.leb(32, true)? as i32),
            66 => Op::I64Const(self.leb(64, true)? as i64),
            67 => Op::F32Const(u32::from_le_bytes(
                self.take(4)?.try_into().map_err(|_| self.bounds())?,
            )),
            68 => Op::F64Const(u64::from_le_bytes(
                self.take(8)?.try_into().map_err(|_| self.bounds())?,
            )),
            0xfd => match self.uint()? {
                12 => Op::V128Const(self.take(16)?.try_into().map_err(|_| self.bounds())?),
                27 => Op::I32x4Extract(self.byte()?),
                174 => Op::I32x4Add,
                _ => return Err(err("unsupported SIMD instruction")),
            },
            _ => Op::Numeric(Numeric::parse_code(b).ok_or_else(|| err("unsupported opcode"))?),
        })
    }
    fn done(&self) -> Result<()> {
        if self.bytes.is_empty() {
            Ok(())
        } else {
            Err(self.bounds())
        }
    }
}

pub(super) fn decode(bytes: &[u8]) -> Result<WasmModuleBuilder> {
    let bytes = bytes
        .strip_prefix(b"\0asm\x01\0\0\0")
        .ok_or(CompileError::MalformedModuleHeader)?;
    let mut outer = Reader { bytes, section: 0 };
    let mut m = WasmModuleBuilder::new();
    let mut prev = 0;
    let mut signatures = Vec::new();
    while !outer.bytes.is_empty() {
        let id = outer.byte()?;
        outer.section = id;
        let mut r = Reader {
            bytes: outer.blob()?,
            section: id,
        };
        if id == 0 {
            std::str::from_utf8(r.blob()?).map_err(|_| err("invalid custom section name"))?;
            continue;
        }
        if id <= prev {
            return Err(err("duplicate or out-of-order section"));
        }
        prev = id;
        match id {
            1 => {
                let n = r.len()?;
                for _ in 0..n {
                    if r.byte()? != 0x60 {
                        return Err(err("not a function type"));
                    }
                    m.types.push(FuncSig::new(r.types()?, r.types()?));
                }
            }
            3 => {
                let n = r.len()?;
                for _ in 0..n {
                    signatures.push(r.uint()?);
                }
            }
            5 => {
                let n = r.len()?;
                for _ in 0..n {
                    let flag = r.byte()?;
                    if flag > 1 {
                        return Err(err("bad memory limits"));
                    }
                    let min = r.uint()?;
                    let max = if flag == 1 { Some(r.uint()?) } else { None };
                    m.memory(min, max)?;
                }
            }
            7 => {
                let n = r.len()?;
                for _ in 0..n {
                    let name =
                        std::str::from_utf8(r.blob()?).map_err(|_| err("invalid export UTF-8"))?;
                    let k = r.byte()?;
                    let i = r.uint()?;
                    m.export(
                        name,
                        match k {
                            0 => Export::Function(i),
                            2 => Export::Memory(i),
                            _ => return Err(err("unsupported export kind")),
                        },
                    );
                }
            }
            10 => {
                let n = r.len()?;
                if n != signatures.len() {
                    return Err(err("function/code section count mismatch"));
                }
                for &type_index in &signatures {
                    let mut b = Reader {
                        bytes: r.blob()?,
                        section: 10,
                    };
                    let mut locals = Vec::new();
                    for _ in 0..b.len()? {
                        locals.push((b.uint()?, b.val()?));
                    }
                    let mut body = Vec::new();
                    let mut depth = 0usize;
                    loop {
                        let inst = b.op()?;
                        match &inst {
                            Op::Block(_) | Op::Loop(_) | Op::If(_) => depth += 1,
                            Op::End if depth == 0 => break,
                            Op::End => depth -= 1,
                            _ => {}
                        }
                        body.push(inst);
                    }
                    b.done()?;
                    m.funcs.push(Function {
                        type_index,
                        locals,
                        body,
                    });
                }
            }
            11 => {
                let n = r.len()?;
                for _ in 0..n {
                    let flag = r.uint()?;
                    if flag == 2 {
                        let i = r.uint()?;
                        if i != 0 {
                            return Err(index_error("memory", i));
                        }
                    } else if flag != 0 {
                        return Err(err("unsupported data segment mode"));
                    }
                    if r.byte()? != 65 {
                        return Err(err("expected i32 offset"));
                    }
                    let offset = r.leb(32, true)? as i32;
                    if r.byte()? != 11 {
                        return Err(err("unterminated offset"));
                    }
                    m.data(offset, r.blob()?.to_vec());
                }
            }
            _ => return Err(err(format!("unsupported fixture section {id}"))),
        }
        r.done()?;
    }
    if m.funcs.len() != signatures.len() {
        return Err(err("missing code section"));
    }
    Ok(m)
}
