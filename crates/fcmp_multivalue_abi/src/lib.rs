//! Native multi-result linkage for lifted Wasm functions. The first two results,
//! in Wasm order, share the existing calling convention's integer/vector banks.
//! Later results occupy 8-byte scalar or 16-byte vector slots in a caller-owned,
//! 16-byte-aligned area. R10 (SysV) or X8 (AAPCS64) carries its base. Existing
//! parameters and the runtime context keep their ordinary positions.
//! Each thunk adapts one direction, allowing old and new callees to coexist.
#![forbid(unsafe_code)]
use fcmp_abi::{CompileError, FuncSig, TargetIsa, ValType};
use fcmp_abi_calling_conv::{Convention, Place};
use fcmp_cfg_lifter::{lift_module, Terminator};
mod asm;
pub use asm::Direction;
type Result<T> = std::result::Result<T, CompileError>;
fn bad(message: &str) -> CompileError {
    CompileError::TranslationValidationFailure(message.into())
}
fn add(a: u32, b: u32) -> Result<u32> {
    a.checked_add(b)
        .ok_or_else(|| bad("frame exceeds address range"))
}
fn align(a: u32, b: u32) -> Result<u32> {
    add(a, (b - a % b) % b)
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResultPlace {
    LegacyRegister(Place),
    ReturnArea(u32),
}
#[derive(Clone, Debug)]
pub struct Layout {
    target: TargetIsa,
    signature: FuncSig,
    legacy: Convention,
    places: Vec<ResultPlace>,
    area_size: u32,
}
impl Layout {
    pub fn new(target: TargetIsa, signature: &FuncSig) -> Result<Self> {
        if !(2..=16).contains(&signature.results.len()) {
            return Err(bad("multi-result ABI supports 2 through 16 results"));
        }
        if signature
            .results
            .iter()
            .any(|t| matches!(t, ValType::FuncRef | ValType::ExternRef))
        {
            return Err(bad("reference results require runtime reference tracking"));
        }
        let legacy = Convention::outgoing(target, signature)?;
        let mut bytes = 0;
        let mut places = Vec::new();
        for (i, (&ty, place)) in signature.results.iter().zip(&legacy.results).enumerate() {
            if i < 2 {
                if !matches!(place, Place::Reg(_)) {
                    return Err(bad("first two results require physical registers"));
                }
                places.push(ResultPlace::LegacyRegister(*place))
            } else {
                let width = (ty.byte_width() as u32).max(8);
                bytes = align(bytes, width)?;
                places.push(ResultPlace::ReturnArea(bytes));
                bytes = add(bytes, width)?
            }
        }
        Ok(Self {
            target,
            signature: signature.clone(),
            legacy,
            places,
            area_size: align(bytes, 16)?,
        })
    }
    pub fn results(&self) -> &[ResultPlace] {
        &self.places
    }
    pub fn return_area_bytes(&self) -> u32 {
        self.area_size
    }
    pub fn signature(&self) -> &FuncSig {
        &self.signature
    }
    pub fn assembly(&self, direction: Direction, entry: &str, target: &str) -> Result<String> {
        asm::render(self, direction, entry, target)
    }
}
#[derive(Clone, Debug)]
pub struct LoweredFunction {
    pub function_index: u32,
    pub layout: Layout,
    pub return_sites: Vec<Vec<usize>>,
}
/// Validate the binary and its typed CFG before selecting multi-result ABI entry
/// points. Functions returning zero or one result retain their ordinary ABI.
pub fn lower_module(bytes: &[u8], target: TargetIsa) -> Result<Vec<LoweredFunction>> {
    let mut out = vec![];
    for f in lift_module(bytes)? {
        if f.signature.results.len() < 2 {
            continue;
        }
        let layout = Layout::new(target, &f.signature)?;
        let mut return_sites = vec![];
        for b in &f.blocks {
            if let Terminator::Return(values) = &b.terminator {
                if values.len() != f.signature.results.len()
                    || !values
                        .iter()
                        .zip(&f.signature.results)
                        .all(|(v, t)| f.value_types.get(*v) == Some(t))
                {
                    return Err(bad("SSA return types disagree with signature"));
                }
                return_sites.push(values.clone());
            }
        }
        out.push(LoweredFunction {
            function_index: f.function_index,
            layout,
            return_sites,
        })
    }
    Ok(out)
}
