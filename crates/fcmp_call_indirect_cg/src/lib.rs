//! Guards for runtime funcref dispatch. Each aligned 16-byte entry contains a
//! 64-bit frame-adapter address at offset 0 and a canonical u32 type ID at 8.
//! A frame adapter receives the caller's opaque argument/result/memory/fuel
//! frame pointer and returns a status in the platform C ABI integer register.
//! The embedding runtime supplies current table base and length at each call.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType};
use fcmp_instr_scalar::{validate_body, Context, Immediate};
use std::collections::HashMap;

#[derive(Default)]
pub struct Signatures {
    canonical: HashMap<FuncSig, u32>,
}
impl Signatures {
    /// Share one registry across all modules that exchange funcrefs.
    pub fn intern(&mut self, sig: &FuncSig) -> Result<u32, CompileError> {
        if let Some(id) = self.canonical.get(sig) {
            return Ok(*id);
        }
        let id = u32::try_from(self.canonical.len()).map_err(|_| {
            CompileError::TranslationValidationFailure("signature ID space exhausted".into())
        })?;
        self.canonical.insert(sig.clone(), id);
        Ok(id)
    }
}
#[derive(Debug, PartialEq)]
pub struct CallSite {
    pub instruction: usize,
    pub table: u32,
    pub signature: u32,
}
/// Validate the complete scalar function expression before installing call
/// sites. The stack validator handles polymorphic unreachable blocks, result
/// tuples, operand ordering, and table element types.
pub fn lower(
    bytes: &[u8],
    ctx: &Context,
    caller: &FuncSig,
    locals: &[ValType],
    ids: &mut Signatures,
) -> Result<Vec<CallSite>, CompileError> {
    let body = validate_body(bytes, ctx, caller, locals)?;
    let mut sites = Vec::new();
    for (instruction, op) in body.iter().enumerate() {
        if let (0x11, Immediate::Pair(ty, table)) = (op.opcode, &op.immediate) {
            let sig = ctx
                .types
                .get(*ty as usize)
                .ok_or(CompileError::UnknownIndex {
                    kind: "type",
                    index: *ty,
                })?;
            sites.push(CallSite {
                instruction,
                table: *table,
                signature: ids.intern(sig)?,
            });
        }
    }
    Ok(sites)
}

pub const UNDEFINED: u32 = 6;
pub const MISMATCH: u32 = 7;
/// Integer-frame adapter status, including the scalar selector's standard
/// statuses and two additional explicit call-site traps.
pub fn outcome(
    status: u32,
    fuel: u64,
    types: &[ValType],
    slots: &[u64],
) -> Result<ExecutionOutcome, CompileError> {
    let reason = match status {
        UNDEFINED => TrapReason::UndefinedTableElement,
        MISMATCH => TrapReason::IndirectCallSignatureMismatch,
        _ => return fcmp_isel_x64_alu::decode_outcome(status, fuel, types, slots),
    };
    Ok(ExecutionOutcome::Trapped {
        reason,
        remaining_fuel: fuel,
    })
}
impl CallSite {
    /// GNU AT&T assembly fragment. C arguments: entries, u32 length, u32
    /// index, frame. Numeric labels may be repeated within one assembly unit.
    pub fn x64(&self) -> String {
        format!("cmpl %esi, %edx\njae 1f\nmovl %edx,%edx\nshlq $4,%rdx\naddq %rdx,%rdi\nmovq (%rdi),%rax\ntestq %rax,%rax\njz 1f\ncmpl ${},8(%rdi)\njne 2f\nmovq %rcx,%rdi\njmp *%rax\n1: movl ${},%eax\nret\n2: movl ${},%eax\nret\n",self.signature,UNDEFINED,MISMATCH)
    }
    /// AAPCS64 equivalent. All branch displacements are in instruction words.
    pub fn arm64(&self) -> Result<Vec<u32>, CompileError> {
        use fcmp_isel_arm64_alu::{select, Op, Width};
        let mut code = vec![0x6b01005f, 0]; // cmp w2,w1; b.hs undefined
        code.extend(select(Op::ExtendU, Width::I32, 2, 2, 0, 0)?);
        code.extend(select(Op::ShiftAdd(4), Width::I64, 0, 0, 2, 0)?);
        code.push(0xf9400009); // ldr x9,[x0]
        let null = code.len();
        code.extend([0, 0xb940080a]); // cbz x9,undefined; ldr w10,[x0,#8]
        code.extend(select(
            Op::Const(self.signature.into()),
            Width::I32,
            11,
            0,
            0,
            0,
        )?);
        code.push(0x6b0b015f); // cmp w10,w11
        let mismatch_branch = code.len();
        code.extend([0, 0xaa0303e0, 0xd61f0120]); // b.ne mismatch; mov x0,x3; br x9
        let undefined = code.len();
        code.extend(select(Op::Const(UNDEFINED.into()), Width::I32, 0, 0, 0, 0)?);
        code.push(0xd65f03c0);
        let mismatch = code.len();
        code.extend(select(Op::Const(MISMATCH.into()), Width::I32, 0, 0, 0, 0)?);
        code.push(0xd65f03c0);
        code[1] = 0x54000002 | (((undefined - 1) as u32) << 5);
        code[null] = 0xb4000009 | (((undefined - null) as u32) << 5);
        code[mismatch_branch] = 0x54000001 | (((mismatch - mismatch_branch) as u32) << 5);
        Ok(code)
    }
}
