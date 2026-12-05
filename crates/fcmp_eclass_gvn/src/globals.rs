use fcmp_abi::CompileError;
use fcmp_global_init_valid::{validate_module, ExternalType};
use fcmp_leb128::Cursor;

/// The validated module numbers imported globals first. A mutable global never
/// becomes eligible merely because this function has no explicit global.set.
pub(crate) fn immutable_globals(bytes: &[u8]) -> Result<Vec<bool>, CompileError> {
    let plan = validate_module(bytes)?;
    let mut immutable: Vec<_> = plan
        .imports()
        .iter()
        .filter_map(|import| match &import.ty {
            ExternalType::Global(ty) => Some(!ty.mutable),
            _ => None,
        })
        .collect();

    // InitPlan exposes import types and borrowed, validated section payloads.
    // For each defined global, skip its one typed initializer with the same
    // instruction decoders used by the SSA frontend.
    for section in plan.module().sections().iter().filter(|s| s.id == 6) {
        let mut cursor = Cursor::new(section.payload);
        let count = cursor.read_u32()?;
        let mut input = cursor.remaining();
        for _ in 0..count {
            let [_, mutable, rest @ ..] = input else {
                return Err(bad());
            };
            immutable.push(*mutable == 0);
            let length = if rest.first() == Some(&0xfd) {
                fcmp_instr_simd128::decode(rest)?.1
            } else {
                fcmp_instr_scalar::decode_one(rest)?.1
            };
            let [0x0b, tail @ ..] = rest.get(length..).ok_or_else(bad)? else {
                return Err(bad());
            };
            input = tail;
        }
        if !input.is_empty() {
            return Err(bad());
        }
    }
    Ok(immutable)
}

fn bad() -> CompileError {
    CompileError::TranslationValidationFailure("malformed validated global declaration".into())
}
