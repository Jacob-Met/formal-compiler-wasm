//! Validated, metered Wasm execution. Module bytes outlive their linked instances.
//! Limits apply to each linear memory and table. A single invocation shares its
//! fuel and 1024-frame limit across guest and host calls. Ordinary instructions
//! cost one unit, call instructions cost two, and bulk operations cost one
//! plus the unsigned element/byte count divided by 64. Registered hosts debit
//! their declared additional cost before invocation. Host callbacks are trusted
//! synchronous code and must bound their own computation.
//! Function and external references use `invoke_values`; numeric callers can
//! request the compiler ABI's exact `ExecutionOutcome` with `invoke`.
#![forbid(unsafe_code)]
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
use fcmp_global_init_valid::Instance;
pub use fcmp_global_init_valid::{Address, Store, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
mod compile;
mod execute;
mod memory;
pub use compile::Module;
use compile::{Code, Op};
pub type Result<T> = std::result::Result<T, CompileError>;
fn bad(message: &str) -> CompileError {
    CompileError::TranslationValidationFailure(message.to_owned())
}
const MAX_SLOTS: usize = 262144;
pub const MAX_FRAMES: usize = 1024;
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub memory_pages: u32,
    pub table_elements: u32,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            memory_pages: 256,
            table_elements: 65536,
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Values {
        results: Vec<Value>,
        remaining_fuel: u64,
    },
    Trapped {
        reason: TrapReason,
        remaining_fuel: u64,
    },
}
impl Outcome {
    pub fn numeric(self) -> Result<ExecutionOutcome> {
        Ok(match self {
            Self::Trapped {
                reason,
                remaining_fuel,
            } => ExecutionOutcome::Trapped {
                reason,
                remaining_fuel,
            },
            Self::Values {
                results,
                remaining_fuel,
            } => ExecutionOutcome::Values {
                remaining_fuel,
                results: results
                    .into_iter()
                    .map(|v| match v {
                        Value::Bits(b) => Ok(b),
                        _ => Err(bad("reference result requires invoke_values")),
                    })
                    .collect::<Result<_>>()?,
            },
        })
    }
}
type HostCallback = Rc<dyn Fn(&[Value]) -> std::result::Result<Vec<Value>, TrapReason>>;
enum Function {
    Host {
        sig: FuncSig,
        cost: u64,
        call: HostCallback,
    },
    Wasm {
        module: usize,
        body: usize,
    },
}
struct Linked<'a> {
    instance: Instance<'a>,
    code: Rc<Code>,
    dropped_data: BTreeSet<u32>,
    dropped_elements: BTreeSet<u32>,
}
struct Registry<'a> {
    instances: Vec<Linked<'a>>,
    functions: BTreeMap<usize, Function>,
    limits: Limits,
}
pub struct Vm<'a> {
    store: Store,
    registry: Registry<'a>,
    names: BTreeMap<String, BTreeMap<String, Address>>,
}
impl<'a> Vm<'a> {
    pub fn new(limits: Limits) -> Self {
        Self {
            store: Store::default(),
            registry: Registry {
                instances: vec![],
                functions: BTreeMap::new(),
                limits,
            },
            names: BTreeMap::new(),
        }
    }
    pub fn store(&self) -> &Store {
        &self.store
    }
    pub fn export(&self, module: &str, name: &str) -> Option<Address> {
        self.names.get(module)?.get(name).copied()
    }
    /// Allocate an explicitly exported host memory under the same limit used for guest growth.
    pub fn host_memory(
        &mut self,
        module: &str,
        name: &str,
        limits: fcmp_global_init_valid::Limits,
    ) -> Result<Address> {
        self.bind_resource(module, name, |s, cap| {
            if limits.min > cap.memory_pages {
                return Err(bad("initial memory limit exceeded"));
            }
            s.add_memory(limits)
        })
    }
    pub fn host_table(
        &mut self,
        module: &str,
        name: &str,
        ty: ValType,
        limits: fcmp_global_init_valid::Limits,
    ) -> Result<Address> {
        self.bind_resource(module, name, |s, cap| {
            if limits.min > cap.table_elements {
                return Err(bad("initial table limit exceeded"));
            }
            s.add_table(ty, limits)
        })
    }
    pub fn host_global(
        &mut self,
        module: &str,
        name: &str,
        ty: fcmp_global_init_valid::GlobalType,
        value: Value,
    ) -> Result<Address> {
        self.bind_resource(module, name, |s, _| s.add_global(ty, value))
    }
    fn bind_resource(
        &mut self,
        module: &str,
        name: &str,
        allocate: impl FnOnce(&mut Store, Limits) -> Result<Address>,
    ) -> Result<Address> {
        if self.export(module, name).is_some() {
            return Err(bad("duplicate host binding"));
        }
        let a = allocate(&mut self.store, self.registry.limits)?;
        self.names
            .entry(module.into())
            .or_default()
            .insert(name.into(), a);
        Ok(a)
    }
    pub fn register_host(
        &mut self,
        module: &str,
        name: &str,
        sig: FuncSig,
        cost: u64,
        call: impl Fn(&[Value]) -> std::result::Result<Vec<Value>, TrapReason> + 'static,
    ) -> Result<Address> {
        if self.export(module, name).is_some() {
            return Err(bad("duplicate host binding"));
        }
        let a = self.store.add_function(sig.clone());
        let Address::Func(id) = a else {
            return Err(bad("expected function address"));
        };
        self.registry.functions.insert(
            id,
            Function::Host {
                sig,
                cost,
                call: Rc::new(call),
            },
        );
        self.names
            .entry(module.into())
            .or_default()
            .insert(name.into(), a);
        Ok(a)
    }
    pub fn instantiate(
        &mut self,
        name: &str,
        module: Module<'a>,
        fuel: u64,
    ) -> Result<ExecutionOutcome> {
        if self.names.contains_key(name) {
            return Err(bad("duplicate module name"));
        }
        if module.min_pages > self.registry.limits.memory_pages
            || module.min_elements > self.registry.limits.table_elements
        {
            return Err(bad("initial resource limit exceeded"));
        }
        let mut installed = false;
        let mut start_error = None;
        let names = &self.names;
        let registry = &mut self.registry;
        let code = module.code;
        let result = module.init.instantiate(
            &mut self.store,
            |import| names.get(import.module)?.get(import.name).copied(),
            fuel,
            |start, inst, store, gas| {
                let outcome = (|| {
                    registry.install(inst, code.clone())?;
                    installed = true;
                    registry.run(store, start.address, vec![], gas)?.numeric()
                })();
                match outcome {
                    Ok(v) => v,
                    Err(e) => {
                        start_error = Some(e);
                        ExecutionOutcome::Trapped {
                            reason: TrapReason::UnreachableExecuted,
                            remaining_fuel: gas,
                        }
                    }
                }
            },
        )?;
        if let Some(err) = start_error {
            return Err(err);
        }
        if let Some(instance) = result.instance {
            if !installed {
                registry.install(&instance, code)?;
            }
            let exports = module
                .init
                .module()
                .exports()
                .iter()
                .filter_map(|e| instance.export(e.name).map(|a| (e.name.to_owned(), a)))
                .collect();
            self.names.insert(name.to_owned(), exports);
        }
        Ok(result.outcome)
    }
    pub fn invoke_values(
        &mut self,
        module: &str,
        name: &str,
        args: &[Value],
        fuel: u64,
    ) -> Result<Outcome> {
        let addr = self
            .export(module, name)
            .ok_or_else(|| bad("missing export"))?;
        self.registry
            .run(&mut self.store, addr, args.to_vec(), fuel)
    }
    pub fn invoke(
        &mut self,
        module: &str,
        name: &str,
        args: &[WasmVal],
        fuel: u64,
    ) -> Result<ExecutionOutcome> {
        self.invoke_values(
            module,
            name,
            &args.iter().copied().map(Value::Bits).collect::<Vec<_>>(),
            fuel,
        )?
        .numeric()
    }
    pub fn memory_digest(&self, module: &str, export: &str) -> Result<u64> {
        self.store.memory_digest(
            self.export(module, export)
                .ok_or_else(|| bad("missing memory export"))?,
        )
    }
}
impl<'a> Registry<'a> {
    fn install(&mut self, instance: &Instance<'a>, code: Rc<Code>) -> Result<()> {
        let module = self.instances.len();
        for body in 0..code.bodies.len() {
            let Address::Func(id) = instance.function((code.imported + body) as u32)? else {
                return Err(bad("expected function"));
            };
            self.functions.insert(id, Function::Wasm { module, body });
        }
        self.instances.push(Linked {
            instance: instance.clone(),
            code,
            dropped_data: BTreeSet::new(),
            dropped_elements: BTreeSet::new(),
        });
        Ok(())
    }
    fn sig(&self, id: usize) -> Result<&FuncSig> {
        match self
            .functions
            .get(&id)
            .ok_or_else(|| bad("unknown function address"))?
        {
            Function::Host { sig, .. } => Ok(sig),
            Function::Wasm { module, body } => {
                let code = &self.instances[*module].code;
                Ok(&code.types[code.function_types[code.imported + body] as usize])
            }
        }
    }
}
