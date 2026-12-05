use super::*;
use fcmp_leb128::Cursor;
use fcmp_module_sections::Module;

fn take<'a>(r: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (head, tail) = r
        .split_at_checked(n)
        .ok_or_else(|| bad("truncated payload"))?;
    *r = tail;
    Ok(head)
}
fn byte(r: &mut &[u8]) -> Result<u8> {
    Ok(take(r, 1)?[0])
}
fn count(r: &mut &[u8]) -> Result<u32> {
    let mut c = Cursor::new(r);
    let n = c.read_u32()?;
    *r = c.remaining();
    Ok(n)
}
fn val(r: &mut &[u8]) -> Result<ValType> {
    let b = byte(r)?;
    ValType::from_wasm_byte(b).ok_or(CompileError::InvalidValTypeByte(b))
}
fn limits(r: &mut &[u8]) -> Result<()> {
    let form = byte(r)?;
    count(r)?;
    if form == 1 {
        count(r)?;
    }
    Ok(())
}
fn name(r: &mut &[u8]) -> Result<()> {
    let n = count(r)?;
    take(r, n as usize)?;
    Ok(())
}
fn constant(r: &mut &[u8]) -> Result<()> {
    let consumed = if r.first() == Some(&0xfd) {
        fcmp_instr_simd128::decode(r)?.1
    } else {
        fcmp_instr_scalar::decode_one(r)?.1
    };
    take(r, consumed)?;
    if byte(r)? != 11 {
        return Err(bad("missing initializer end"));
    }
    Ok(())
}
// The section loader owns index validity, mutability, declarations, memories
// and feature rules. Recover only the imported/defined types a compiler needs
// to reproduce byte-indexed operand states; function type indices are public.
fn declarations<'a>(m: &'a Module<'_>) -> Result<Declarations<'a>> {
    let mut d = Declarations {
        types: m.types(),
        functions: m.function_types(),
        globals: Vec::new(),
        tables: Vec::new(),
    };
    for s in m.sections().iter().filter(|s| matches!(s.id, 2 | 4 | 6)) {
        let mut r = s.payload;
        for _ in 0..count(&mut r)? {
            let kind = match s.id {
                2 => {
                    name(&mut r)?;
                    name(&mut r)?;
                    byte(&mut r)?
                }
                4 => 1,
                _ => 3,
            };
            match kind {
                0 => {
                    count(&mut r)?;
                }
                1 => {
                    d.tables.push(val(&mut r)?);
                    limits(&mut r)?;
                }
                2 => limits(&mut r)?,
                3 => {
                    d.globals.push(val(&mut r)?);
                    byte(&mut r)?;
                    if s.id == 6 {
                        constant(&mut r)?;
                    }
                }
                _ => return Err(bad("unknown import kind")),
            }
        }
        if !r.is_empty() {
            return Err(bad("trailing declaration bytes"));
        }
    }
    Ok(d)
}
fn trace_body<'a>(
    i: u32,
    d: &Declarations<'a>,
    sig: &'a FuncSig,
    mut body: &[u8],
) -> Result<FunctionTrace> {
    let mut locals = Vec::new();
    let mut end = u32::try_from(sig.params.len()).map_err(|_| bad("parameter count overflow"))?;
    for _ in 0..count(&mut body)? {
        let n = count(&mut body)?;
        let t = val(&mut body)?;
        end = end
            .checked_add(n)
            .ok_or_else(|| bad("local index space overflow"))?;
        if n != 0 {
            locals.push((end, t));
        }
    }
    let len = body.len();
    let mut st = Stack::new(&sig.results);
    let mut points = Vec::new();
    while !body.is_empty() {
        let frame = st.top()?;
        points.push(StackPoint {
            offset: len - body.len(),
            operand_height: st.vals.len(),
            frame_height: frame.height,
            control_depth: st.frames.len(),
            unreachable: frame.unreachable,
            top: if st.vals.len() > frame.height {
                st.vals.last().copied().flatten()
            } else {
                None
            },
        });
        if body[0] == 0xfd {
            let (instr, n) = fcmp_instr_simd128::decode(body)?;
            let (input, output) = instr.signature();
            st.apply(&input, output.as_slice())?;
            take(&mut body, n)?;
        } else {
            let (instr, n) = fcmp_instr_scalar::decode_one(body)?;
            if !st.ctrl(&instr, d.types)? {
                scalar(&mut st, d, sig, &locals, instr)?;
            }
            take(&mut body, n)?;
        }
    }
    if !st.frames.is_empty() {
        return Err(CompileError::ControlFrameUnbalanced {
            depth: st.frames.len(),
        });
    }
    Ok(FunctionTrace {
        function_index: i,
        points,
    })
}

/// Validate all declarations and bodies and emit compiler stack maps for each
/// defined function. Function indices include imports. Work is proportional to
/// decoded bytes and operand types inspected, including br_table entries and
/// multi-value signatures. Each fixed-arity stack action has amortized O(1) cost.
pub fn validate_module(bytes: &[u8]) -> Result<Vec<FunctionTrace>> {
    let m = fcmp_module_sections::parse_module(bytes)?;
    let d = declarations(&m)?;
    let imported = d
        .functions
        .len()
        .checked_sub(m.bodies().len())
        .ok_or_else(|| bad("inconsistent code section"))?;
    m.bodies()
        .iter()
        .enumerate()
        .map(|(n, &b)| {
            let i = u32::try_from(imported + n).map_err(|_| bad("function index overflow"))?;
            trace_body(i, &d, d.signature(i)?, b)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn trace(body: &[u8]) -> Result<FunctionTrace> {
        let sig = FuncSig::new(vec![], vec![]);
        let d = Declarations {
            types: &[],
            functions: &[],
            globals: vec![],
            tables: vec![],
        };
        trace_body(0, &d, &sig, body)
    }

    #[test]
    fn raw_stack_rejects_escaping_floor_and_preserves_unknown() {
        // Tests below call the stack-map pass directly, independently of the
        // section validator which normally rejects invalid function bodies first.
        assert!(trace(&[0, 0x41, 1, 2, 0x40, 26, 11, 26, 11]).is_err());
        let report = trace(&[0, 0x41, 1, 2, 0x40, 0, 27, 26, 11, 26, 11]).unwrap();
        let drop = report.points.iter().find(|p| p.offset == 6).unwrap();
        assert_eq!(
            (
                drop.frame_height,
                drop.operand_height,
                drop.top,
                drop.unreachable
            ),
            (1, 2, None, true)
        );
        assert!(trace(&[0, 0, 0x42, 1, 0x45, 26, 11]).is_err());
        assert!(trace(&[0, 2, 0x7f, 2, 0x40, 0, 14, 1, 0, 1, 11, 0x41, 0, 11, 26, 11]).is_err());
        assert!(trace(&[0, 0, 0x41, 1, 0xfd, 0x4d, 26, 11]).is_err());
    }
    #[test]
    fn deep_branch_depth_and_compact_locals() {
        let depth = 4096;
        let mut body = vec![0];
        for _ in 0..depth {
            body.extend([2, 0x40]);
        }
        body.push(12);
        body.extend(fcmp_leb128::encode_u32(depth as u32).as_bytes());
        body.extend(std::iter::repeat_n(11, depth + 1));
        let f = trace(&body).unwrap();
        assert_eq!(f.points[depth].control_depth, depth + 1);
        assert_eq!(f.points.len(), depth * 2 + 2);
        // Four billion equally typed locals occupy one declaration run.
        let mut locals = vec![1];
        locals.extend(fcmp_leb128::encode_u32(u32::MAX).as_bytes());
        locals.extend([0x7e, 0x20]);
        locals.extend(fcmp_leb128::encode_u32(u32::MAX - 1).as_bytes());
        locals.extend([26, 11]);
        assert_eq!(trace(&locals).unwrap().points[1].top, Some(I64));
    }
}

fn get<'a, T>(v: &'a [T], i: u32, kind: &'static str) -> Result<&'a T> {
    v.get(i as usize)
        .ok_or(CompileError::UnknownIndex { kind, index: i })
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackPoint {
    /// Byte offset in the expression, after its local declaration vector.
    pub offset: usize,
    pub operand_height: usize,
    pub frame_height: usize,
    pub control_depth: usize,
    pub unreachable: bool,
    pub top: Option<ValType>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionTrace {
    pub function_index: u32,
    /// State immediately before each instruction, including the final end.
    pub points: Vec<StackPoint>,
}
struct Declarations<'a> {
    types: &'a [FuncSig],
    functions: &'a [u32],
    globals: Vec<ValType>,
    tables: Vec<ValType>,
}
impl<'a> Declarations<'a> {
    fn signature(&self, idx: u32) -> Result<&'a FuncSig> {
        get(self.types, *get(self.functions, idx, "function")?, "type")
    }
}
fn scalar<'a>(
    st: &mut Stack<'a>,
    d: &Declarations<'a>,
    sig: &'a FuncSig,
    locals: &[(u32, ValType)],
    i: Instruction,
) -> Result<()> {
    let op = i.opcode;
    match (op, i.immediate) {
        (16, Immediate::Index(n)) => {
            let f = d.signature(n)?;
            st.apply(&f.params, &f.results)
        }
        (17, Immediate::Pair(n, _)) => {
            st.pop(Some(I32))?;
            let f = get(d.types, n, "type")?;
            st.apply(&f.params, &f.results)
        }
        (0x20..=0x22, Immediate::Index(n)) => {
            let t = match sig.params.get(n as usize) {
                Some(&t) => t,
                None => locals
                    .get(locals.partition_point(|&(end, _)| end <= n))
                    .map(|v| v.1)
                    .ok_or(CompileError::UnknownIndex {
                        kind: "local",
                        index: n,
                    })?,
            };
            match op {
                0x20 => st.apply(&[], &[t]),
                0x21 => st.apply(&[t], &[]),
                _ => st.apply(&[t], &[t]),
            }
        }
        (0x23 | 0x24, Immediate::Index(n)) => {
            let t = *get(&d.globals, n, "global")?;
            if op == 0x23 {
                st.apply(&[], &[t])
            } else {
                st.apply(&[t], &[])
            }
        }
        (0x25 | 0x26, Immediate::Index(n)) => {
            let t = *get(&d.tables, n, "table")?;
            if op == 0x25 {
                st.apply(&[I32], &[t])
            } else {
                st.apply(&[I32, t], &[])
            }
        }
        (0x28..=0x3e, Immediate::Mem(_)) => {
            let t = match op {
                0x28 | 0x2c..=0x2f | 0x36 | 0x3a | 0x3b => I32,
                0x2a | 0x38 => F32,
                0x2b | 0x39 => F64,
                _ => I64,
            };
            if op < 0x36 {
                st.apply(&[I32], &[t])
            } else {
                st.apply(&[I32, t], &[])
            }
        }
        (0x3f, _) => st.apply(&[], &[I32]),
        (0x40, _) => st.apply(&[I32], &[I32]),
        (0x45..=0xc4, _) => {
            let (a, binary, b) = numeric(op);
            if binary {
                st.apply(&[a, a], &[b])
            } else {
                st.apply(&[a], &[b])
            }
        }
        (0xd2, _) => st.apply(&[], &[FuncRef]),
        (0xfc, imm) => match (i.subopcode, imm) {
            (Some(v @ 0..=7), _) => st.apply(
                &[if v % 4 < 2 { F32 } else { F64 }],
                &[if v < 4 { I32 } else { I64 }],
            ),
            (Some(8 | 10..=12 | 14), _) => st.apply(&[I32; 3], &[]),
            (Some(9 | 13), _) => Ok(()),
            (Some(v @ 15..=17), Immediate::Index(n)) => {
                let t = *get(&d.tables, n, "table")?;
                match v {
                    15 => st.apply(&[t, I32], &[I32]),
                    16 => st.apply(&[], &[I32]),
                    _ => st.apply(&[I32, t, I32], &[]),
                }
            }
            _ => Err(bad("invalid bulk instruction")),
        },
        _ => Err(bad("unsupported instruction")),
    }
}
fn numeric(op: u8) -> (ValType, bool, ValType) {
    match op {
        0x45 => (I32, false, I32),
        0x46..=0x4f => (I32, true, I32),
        0x50 => (I64, false, I32),
        0x51..=0x5a => (I64, true, I32),
        0x5b..=0x60 => (F32, true, I32),
        0x61..=0x66 => (F64, true, I32),
        0x67..=0x69 => (I32, false, I32),
        0x6a..=0x78 => (I32, true, I32),
        0x79..=0x7b => (I64, false, I64),
        0x7c..=0x8a => (I64, true, I64),
        0x8b..=0x91 => (F32, false, F32),
        0x92..=0x98 => (F32, true, F32),
        0x99..=0x9f => (F64, false, F64),
        0xa0..=0xa6 => (F64, true, F64),
        0xa7 => (I64, false, I32),
        0xa8 | 0xa9 => (F32, false, I32),
        0xaa | 0xab => (F64, false, I32),
        0xac | 0xad => (I32, false, I64),
        0xae | 0xaf => (F32, false, I64),
        0xb0 | 0xb1 => (F64, false, I64),
        0xb2 | 0xb3 => (I32, false, F32),
        0xb4 | 0xb5 => (I64, false, F32),
        0xb6 => (F64, false, F32),
        0xb7 | 0xb8 => (I32, false, F64),
        0xb9 | 0xba => (I64, false, F64),
        0xbb => (F32, false, F64),
        0xbc => (F32, false, I32),
        0xbd => (F64, false, I64),
        0xbe => (I32, false, F32),
        0xbf => (I64, false, F64),
        0xc0 | 0xc1 => (I32, false, I32),
        _ => (I64, false, I64),
    }
}
