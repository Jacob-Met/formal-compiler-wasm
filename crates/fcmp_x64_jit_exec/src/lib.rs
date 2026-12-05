//! Linux x86-64 runner for the workspace integer instruction selector.
//! The only compilation input is a complete Wasm module. The selector reports
//! unsupported instructions after module validation. Imports, start functions,
//! globals and tables require a linker and are outside this standalone instance.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod bridge;
mod image;
mod layout;

use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
use fcmp_instr_scalar::Context;
use fcmp_interp_mem::PAGE_SIZE;
use fcmp_isel_x64_alu::{decode_outcome, select_shared, Features};
use image::{Image, Region};
use layout::{Declarations, Initializer};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, CompileError>;
fn error(s: impl ToString) -> CompileError {
    CompileError::TranslationValidationFailure(s.to_string())
}

pub struct JitModule {
    image: Option<Image>,
    signatures: Vec<FuncSig>,
    exports: BTreeMap<String, u32>,
    pages: u32,
    data: Vec<Initializer>,
}

#[derive(Debug)]
pub enum InstanceError {
    Resource(CompileError),
    Trap(TrapReason),
}

impl JitModule {
    pub fn compile(wasm: &[u8]) -> Result<Self> {
        Self::compile_observed(wasm, |_, _, _| Ok(()))
    }

    fn compile_observed(
        wasm: &[u8],
        observe: impl FnMut(image::Phase, usize, usize) -> Result<()>,
    ) -> Result<Self> {
        let m = fcmp_module_sections::parse_module(wasm)?;
        let declarations = Declarations::read(&m)?;
        let signatures: Vec<_> = m
            .function_types()
            .iter()
            .map(|&i| m.types()[i as usize].clone())
            .collect();
        let image = if signatures.is_empty() {
            None
        } else {
            let context = Context {
                types: m.types().to_vec(),
                functions: m.function_types().to_vec(),
                memory_count: u32::from(declarations.has_memory),
                data_count: declarations.data_count,
                ..Context::default()
            };
            let asm = select_shared(wasm, &context, Features::host())?;
            Some(Image::from_selection(asm, &signatures, observe)?)
        };
        let exports = m
            .exports()
            .iter()
            .filter(|e| e.kind == 0)
            .map(|e| (e.name.to_owned(), e.index))
            .collect();
        Ok(Self {
            image,
            signatures,
            exports,
            pages: declarations.pages,
            data: declarations.active,
        })
    }

    pub fn export(&self, name: &str) -> Option<u32> {
        self.exports.get(name).copied()
    }

    pub fn instantiate(&self) -> std::result::Result<Instance<'_>, InstanceError> {
        let len = self.pages as usize * PAGE_SIZE;
        if self.data.iter().any(|s| {
            s.start
                .checked_add(s.bytes.len())
                .is_none_or(|end| end > len)
        }) {
            return Err(InstanceError::Trap(TrapReason::OutOfBoundsMemoryAccess));
        }
        let memory = if len == 0 {
            None
        } else {
            Some(Region::new(len).map_err(InstanceError::Resource)?)
        };
        let mut instance = Instance {
            module: self,
            memory,
        };
        for segment in &self.data {
            let end = segment.start + segment.bytes.len();
            instance.memory_mut()[segment.start..end].copy_from_slice(&segment.bytes);
        }
        Ok(instance)
    }
}

pub struct Instance<'a> {
    module: &'a JitModule,
    memory: Option<Region>,
}

#[repr(C)]
struct VMContext {
    arguments: *const u64,
    results: *mut u64,
    memory: *mut u8,
    length: usize,
    fuel: u64,
    status: u32,
}

impl Instance<'_> {
    pub fn memory(&self) -> &[u8] {
        self.memory.as_ref().map_or(&[], Region::bytes)
    }
    pub fn memory_mut(&mut self) -> &mut [u8] {
        self.memory.as_mut().map_or(&mut [], Region::bytes_mut)
    }
    pub fn invoke(&mut self, index: u32, args: &[WasmVal], fuel: u64) -> Result<ExecutionOutcome> {
        let sig = self
            .module
            .signatures
            .get(index as usize)
            .ok_or(CompileError::UnknownIndex {
                kind: "function",
                index,
            })?;
        if sig.params.len() != args.len() {
            return Err(error("wrong argument count"));
        }
        let mut inputs = Vec::with_capacity(args.len());
        for (arg, &expected) in args.iter().zip(&sig.params) {
            if arg.val_type() != expected {
                return Err(CompileError::OperandStackTypeMismatch {
                    expected,
                    actual: Some(arg.val_type()),
                });
            }
            inputs.push(match arg {
                WasmVal::I32(v) => u64::from(*v),
                WasmVal::I64(v) => *v,
                _ => return Err(error("unsupported invocation value")),
            });
        }
        let mut out = vec![0u64; sig.results.len()];
        let code = self
            .module
            .image
            .as_ref()
            .ok_or_else(|| error("missing function image"))?;
        let memory = self.memory.as_mut().map_or(&mut [][..], Region::bytes_mut);
        // The selector bounds its native frame at 8192 slots. Supply a private
        // 1 MiB stack even if the embedder invokes us from a tiny host thread.
        let (status, left) = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(1 << 20)
                .spawn_scoped(scope, || {
                    let mut vm = VMContext {
                        arguments: inputs.as_ptr(),
                        results: out.as_mut_ptr(),
                        memory: memory.as_mut_ptr(),
                        length: memory.len(),
                        fuel,
                        status: 0,
                    };
                    code.invoke(index as usize, &mut vm)?;
                    Ok::<_, CompileError>((vm.status, vm.fuel))
                })
                .map_err(error)?
                .join()
                .map_err(|_| error("native worker terminated"))?
        })?;
        decode_outcome(status, left, &sig.results, &out)
    }
}

#[cfg(test)]
mod tests;
