use super::*;
use fcmp_leb128::Cursor;
/// Inclusive-exclusive group ends keep sparse local access independent of declared count.
pub(crate) struct Layout {
    pub(crate) groups: Vec<(u32, ValType)>,
}
impl Layout {
    pub(crate) fn parse<'a>(sig: &FuncSig, bytes: &'a [u8]) -> Result<(Self, &'a [u8])> {
        let mut c = Cursor::new(bytes);
        let count = c.read_u32()?;
        let mut end = u32::try_from(sig.params.len()).map_err(|_| bad("too many parameters"))?;
        let mut groups = vec![];
        for _ in 0..count {
            let n = c.read_u32()?;
            let (&b, rest) = c
                .remaining()
                .split_first()
                .ok_or_else(|| bad("missing local type"))?;
            c = Cursor::new(rest);
            let ty = ValType::from_wasm_byte(b).ok_or(CompileError::InvalidValTypeByte(b))?;
            end = end.checked_add(n).ok_or_else(|| bad("too many locals"))?;
            if n > 0 {
                groups.push((end, ty))
            }
        }
        Ok((Self { groups }, c.remaining()))
    }
    pub(crate) fn ty(&self, sig: &FuncSig, n: u32) -> Result<ValType> {
        sig.params
            .get(n as usize)
            .copied()
            .or_else(|| {
                self.groups
                    .get(self.groups.partition_point(|&(end, _)| end <= n))
                    .map(|&(_, t)| t)
            })
            .ok_or(CompileError::UnknownIndex {
                kind: "local",
                index: n,
            })
    }
}
