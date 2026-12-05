use super::*;
use fcmp_instr_scalar::{decode_one, Instruction};
use fcmp_interp_simd::SimdInstruction;
use fcmp_leb128::Cursor;

pub(crate) enum Op {
    Scalar(Instruction),
    Vector {
        kernel: SimdInstruction,
        access: Option<VectorAccess>,
    },
}
pub(crate) struct VectorAccess {
    pub offset: u32,
    pub width: usize,
    pub write: bool,
}
pub(crate) struct Body {
    pub ops: Vec<Op>,
    pub locals: Vec<(u32, Value)>,
    pub control: fcmp_ctrl_validator::ControlPlan,
    pub bases: Vec<usize>,
}
pub(crate) struct Code {
    pub bodies: Vec<Body>,
    pub imported: usize,
    pub types: Vec<FuncSig>,
    pub function_types: Vec<u32>,
}
pub struct Module<'a> {
    pub(crate) init: fcmp_global_init_valid::InitPlan<'a>,
    pub(crate) code: Rc<Code>,
    pub(crate) min_pages: u32,
    pub(crate) min_elements: u32,
}

pub(crate) fn zero(t: ValType) -> Value {
    use WasmVal::*;
    match t {
        ValType::I32 => Value::Bits(I32(0)),
        ValType::I64 => Value::Bits(I64(0)),
        ValType::F32 => Value::Bits(F32Bits(0)),
        ValType::F64 => Value::Bits(F64Bits(0)),
        ValType::V128 => Value::Bits(V128([0; 16])),
        ValType::FuncRef => Value::Func(None),
        ValType::ExternRef => Value::Extern(None),
    }
}
fn declarations(raw: &[u8]) -> Result<(Vec<(u32, Value)>, &[u8])> {
    let mut c = Cursor::new(raw);
    let groups = c.read_u32()?;
    let mut raw = c.remaining();
    let mut locals = Vec::new();
    let mut end = 0u32;
    for _ in 0..groups {
        let mut c = Cursor::new(raw);
        let count = c.read_u32()?;
        let (&b, tail) = c
            .remaining()
            .split_first()
            .ok_or_else(|| bad("truncated local"))?;
        let ty = ValType::from_wasm_byte(b).ok_or(CompileError::InvalidValTypeByte(b))?;
        end = end
            .checked_add(count)
            .ok_or_else(|| bad("local index overflow"))?;
        if count != 0 {
            locals.push((end, zero(ty)));
        }
        raw = tail;
    }
    Ok((locals, raw))
}
fn vector(raw: &[u8], has_memory: bool) -> Result<Op> {
    let (decoded, _) = fcmp_instr_simd128::decode(raw)?;
    let mut rewritten = Vec::new();
    let access =
        if let fcmp_simd_validator::Immediate::Memory { offset, lane, .. } = decoded.immediate() {
            // Evaluate on a small checked window of the shared sparse memory. The kernel sees address zero.
            let code = decoded.opcode();
            let width = match code {
                0 | 11 => 16,
                1..=6 | 10 | 87 | 91 | 93 => 8,
                7 | 84 | 88 => 1,
                8 | 85 | 89 => 2,
                9 | 86 | 90 | 92 => 4,
                _ => return Err(bad("unknown SIMD access")),
            };
            rewritten.push(0xfd);
            rewritten.push(code as u8);
            rewritten.extend([0, 0]);
            rewritten.extend(lane);
            Some(VectorAccess {
                offset,
                width,
                write: matches!(code, 11 | 88..=91),
            })
        } else {
            None
        };
    let (kernel, _) =
        SimdInstruction::decode(if access.is_some() { &rewritten } else { raw }, has_memory)?;
    Ok(Op::Vector { kernel, access })
}
impl<'a> Module<'a> {
    pub fn compile(bytes: &'a [u8]) -> Result<Self> {
        let init = fcmp_global_init_valid::validate_module(bytes)?;
        let validated = fcmp_mem_table_valid::validate(bytes)?;
        let controls = fcmp_ctrl_validator::validate_module(bytes)?;
        let traces = fcmp_type_stack::validate_module(bytes)?;
        let m = init.module();
        let mut bodies = Vec::new();
        for ((&raw, plan), trace) in m.bodies().iter().zip(controls).zip(traces) {
            let (locals, expr) = declarations(raw)?;
            let mut ops = Vec::new();
            for point in &trace.points {
                let tail = expr
                    .get(point.offset..)
                    .ok_or_else(|| bad("invalid instruction boundary"))?;
                ops.push(if tail.first() == Some(&0xfd) {
                    vector(tail, !validated.resources.memories().is_empty())?
                } else {
                    Op::Scalar(decode_one(tail)?.0)
                });
            }
            let bases = plan
                .control
                .frames()
                .iter()
                .map(|frame| {
                    trace
                        .points
                        .get(frame.body_pc)
                        .map_or(0, |p| p.frame_height)
                })
                .collect();
            bodies.push(Body {
                ops,
                locals,
                control: plan.control,
                bases,
            });
        }
        let code = Code {
            imported: m.function_types().len() - bodies.len(),
            bodies,
            types: m.types().to_vec(),
            function_types: m.function_types().to_vec(),
        };
        Ok(Self {
            init,
            code: Rc::new(code),
            min_pages: validated
                .resources
                .memories()
                .iter()
                .map(|s| s.min)
                .max()
                .unwrap_or(0),
            min_elements: validated
                .resources
                .tables()
                .iter()
                .map(|s| s.limits.min)
                .max()
                .unwrap_or(0),
        })
    }
}
