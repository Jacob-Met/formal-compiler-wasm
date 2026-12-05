use super::*;
pub use fcmp_global_init_valid::{GlobalType, Limits};
use std::collections::BTreeMap;

pub(super) struct Host {
    pub sig: FuncSig,
    pub cost: u64,
    pub call: Box<dyn Fn(&[Value]) -> std::result::Result<Vec<Value>, TrapReason>>,
}
/// Supplies typed external objects to one evaluator instance. Function addresses may be
/// inserted in imported tables; host callbacks receive the same reference values at invocation.
#[derive(Default)]
pub struct Linker {
    pub(super) store: Store,
    pub(super) names: BTreeMap<(String, String), Address>,
    pub(super) hosts: BTreeMap<usize, Host>,
    pub(super) memories: BTreeMap<usize, LinearMemory>,
}
impl Linker {
    fn key(&self, module: &str, name: &str) -> Result<(String, String)> {
        let key = (module.to_owned(), name.to_owned());
        if self.names.contains_key(&key) {
            return Err(bad("duplicate host binding"));
        }
        Ok(key)
    }
    pub fn function(
        &mut self,
        module: &str,
        name: &str,
        sig: FuncSig,
        cost: u64,
        f: impl Fn(&[Value]) -> std::result::Result<Vec<Value>, TrapReason> + 'static,
    ) -> Result<Address> {
        let key = self.key(module, name)?;
        let a = self.store.add_function(sig.clone());
        let Address::Func(id) = a else {
            return Err(bad("invalid host function address"));
        };
        self.hosts.insert(
            id,
            Host {
                sig,
                cost,
                call: Box::new(f),
            },
        );
        self.names.insert(key, a);
        Ok(a)
    }
    pub fn global(
        &mut self,
        module: &str,
        name: &str,
        ty: GlobalType,
        v: Value,
    ) -> Result<Address> {
        let key = self.key(module, name)?;
        let a = self.store.add_global(ty, v)?;
        self.names.insert(key, a);
        Ok(a)
    }
    pub fn memory(
        &mut self,
        module: &str,
        name: &str,
        limits: Limits,
        initial: &[(u32, &[u8])],
    ) -> Result<Address> {
        let key = self.key(module, name)?;
        let mut mem = LinearMemory::new(limits.min, limits.max)?;
        for &(offset, bytes) in initial {
            mem.write(offset, 0, bytes)
                .map_err(|_| bad("host memory initializer outside memory"))?;
        }
        let a = self.store.add_memory(limits)?;
        let Address::Memory(id) = a else {
            return Err(bad("invalid host memory address"));
        };
        self.names.insert(key, a);
        self.memories.insert(id, mem);
        Ok(a)
    }
    pub fn table(
        &mut self,
        module: &str,
        name: &str,
        ty: ValType,
        limits: Limits,
    ) -> Result<Address> {
        let key = self.key(module, name)?;
        let a = self.store.add_table(ty, limits)?;
        self.names.insert(key, a);
        Ok(a)
    }
    pub fn set_element(&mut self, table: Address, index: u32, value: Value) -> Result<()> {
        self.store.set_table(table, index, value)
    }
}

impl State<'_> {
    pub(super) fn call_host(
        &self,
        address: usize,
        args: &[Value],
        fuel: &mut u64,
    ) -> Eval<Option<Vec<Value>>> {
        let Some(host) = self.hosts.get(&address) else {
            return Ok(None);
        };
        types(args, &host.sig.params)?;
        if *fuel < host.cost {
            *fuel = 0;
            return Err(TrapReason::FuelExhausted.into());
        }
        *fuel -= host.cost;
        let results = (host.call)(args)?;
        types(&results, &host.sig.results)?;
        self.check_refs(&results)?;
        Ok(Some(results))
    }
    pub(super) fn check_refs(&self, values: &[Value]) -> Result<()> {
        for v in values {
            if let Value::Func(Some(addr)) = v {
                if !self.hosts.contains_key(addr) && !self.by_address.contains_key(addr) {
                    return Err(bad("unlinked function reference"));
                }
            }
        }
        Ok(())
    }
}
