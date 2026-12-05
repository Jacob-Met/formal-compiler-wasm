use crate::*;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Table {
    ty: ValType,
    limits: Limits,
    entries: BTreeMap<u32, Value>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct Memory {
    limits: Limits,
    bytes: BTreeMap<u32, u8>,
}
impl Memory {
    fn fits(&self, base: u32, size: usize) -> bool {
        u64::from(base)
            .checked_add(size as u64)
            .is_some_and(|end| end <= u64::from(self.limits.min) * 65536)
    }
    fn write(&mut self, base: u32, bytes: &[u8]) {
        for (j, &v) in bytes.iter().enumerate() {
            let k = base + j as u32;
            if v == 0 {
                self.bytes.remove(&k);
            } else {
                self.bytes.insert(k, v);
            }
        }
    }
}
impl Table {
    fn set(&mut self, index: u32, value: Value) {
        if matches!(value, Value::Func(None) | Value::Extern(None)) {
            self.entries.remove(&index);
        } else {
            self.entries.insert(index, value);
        }
    }
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Store {
    functions: Vec<FuncSig>,
    globals: Vec<(GlobalType, Value)>,
    tables: Vec<Table>,
    memories: Vec<Memory>,
}
fn bounds(l: Limits, ceiling: u32) -> Result<()> {
    if l.min > l.max.unwrap_or(ceiling) || l.max.is_some_and(|n| n > ceiling) {
        Err(invalid("invalid allocation limits"))
    } else {
        Ok(())
    }
}
fn compatible(actual: Limits, wanted: Limits) -> bool {
    actual.min >= wanted.min
        && wanted
            .max
            .is_none_or(|bound| actual.max.is_some_and(|max| max <= bound))
}
fn match_value(t: ValType, v: Value) -> Result<()> {
    if t == v.ty() {
        Ok(())
    } else {
        Err(CompileError::OperandStackTypeMismatch {
            expected: t,
            actual: Some(v.ty()),
        })
    }
}
impl Store {
    pub fn add_function(&mut self, signature: FuncSig) -> Address {
        let i = self.functions.len();
        self.functions.push(signature);
        Address::Func(i)
    }
    pub fn add_global(&mut self, ty: GlobalType, value: Value) -> Result<Address> {
        match_value(ty.value, value)?;
        self.check_reference(value)?;
        let i = self.globals.len();
        self.globals.push((ty, value));
        Ok(Address::Global(i))
    }
    pub fn add_memory(&mut self, limits: Limits) -> Result<Address> {
        bounds(limits, 65536)?;
        let i = self.memories.len();
        self.memories.push(Memory {
            limits,
            bytes: BTreeMap::new(),
        });
        Ok(Address::Memory(i))
    }
    pub fn add_table(&mut self, ty: ValType, limits: Limits) -> Result<Address> {
        if !matches!(ty, ValType::FuncRef | ValType::ExternRef) {
            return Err(invalid("table reference type"));
        }
        bounds(limits, u32::MAX)?;
        let i = self.tables.len();
        self.tables.push(Table {
            ty,
            limits,
            entries: BTreeMap::new(),
        });
        Ok(Address::Table(i))
    }
    fn check_reference(&self, v: Value) -> Result<()> {
        if matches!(v,Value::Func(Some(n)) if n>=self.functions.len()) {
            Err(invalid("unknown store function address"))
        } else {
            Ok(())
        }
    }
    pub fn global(&self, address: Address) -> Result<Value> {
        match address {
            Address::Global(i) => self
                .globals
                .get(i)
                .map(|g| g.1)
                .ok_or_else(|| invalid("unknown store global")),
            _ => Err(invalid("expected global address")),
        }
    }
    pub fn set_global(&mut self, address: Address, value: Value) -> Result<()> {
        self.check_reference(value)?;
        let Address::Global(i) = address else {
            return Err(invalid("expected global address"));
        };
        let (ty, old) = self
            .globals
            .get_mut(i)
            .ok_or_else(|| invalid("unknown store global"))?;
        if !ty.mutable {
            return Err(invalid("global.set on immutable global"));
        }
        match_value(ty.value, value)?;
        *old = value;
        Ok(())
    }
    pub fn memory_byte(&self, address: Address, offset: u32) -> Result<u8> {
        let Address::Memory(i) = address else {
            return Err(invalid("expected memory address"));
        };
        let m = self
            .memories
            .get(i)
            .ok_or_else(|| invalid("unknown store memory"))?;
        if u64::from(offset) >= u64::from(m.limits.min) * 65536 {
            return Err(invalid("memory byte outside limits"));
        }
        Ok(*m.bytes.get(&offset).unwrap_or(&0))
    }
    /// Checked store operations for the linked start executor or embedder.
    pub fn write_memory(&mut self, address: Address, offset: u32, bytes: &[u8]) -> Result<()> {
        let Address::Memory(i) = address else {
            return Err(invalid("expected memory address"));
        };
        let memory = self
            .memories
            .get_mut(i)
            .ok_or_else(|| invalid("unknown store memory"))?;
        if !memory.fits(offset, bytes.len()) {
            return Err(invalid("write outside memory limits"));
        }
        memory.write(offset, bytes);
        Ok(())
    }
    pub fn set_table(&mut self, address: Address, index: u32, value: Value) -> Result<()> {
        self.check_reference(value)?;
        let Address::Table(i) = address else {
            return Err(invalid("expected table address"));
        };
        let table = self
            .tables
            .get_mut(i)
            .ok_or_else(|| invalid("unknown store table"))?;
        match_value(table.ty, value)?;
        if index >= table.limits.min {
            return Err(invalid("table element outside limits"));
        }
        table.set(index, value);
        Ok(())
    }
    pub fn table_value(&self, address: Address, index: u32) -> Result<Value> {
        let Address::Table(i) = address else {
            return Err(invalid("expected table address"));
        };
        let t = self
            .tables
            .get(i)
            .ok_or_else(|| invalid("unknown store table"))?;
        if index >= t.limits.min {
            return Err(invalid("table element outside limits"));
        }
        Ok(*t
            .entries
            .get(&index)
            .unwrap_or(&if t.ty == ValType::FuncRef {
                Value::Func(None)
            } else {
                Value::Extern(None)
            }))
    }
    pub fn memory_pages(&self, address: Address) -> Result<u32> {
        match address {
            Address::Memory(i) => self.memories.get(i).map(|m| m.limits.min),
            _ => None,
        }
        .ok_or_else(|| invalid("unknown memory"))
    }
    pub fn table_size(&self, address: Address) -> Result<u32> {
        match address {
            Address::Table(i) => self.tables.get(i).map(|t| t.limits.min),
            _ => None,
        }
        .ok_or_else(|| invalid("unknown table"))
    }
    pub fn grow_memory(
        &mut self,
        address: Address,
        delta: u32,
        page_cap: u32,
    ) -> Result<Option<u32>> {
        let Address::Memory(i) = address else {
            return Err(invalid("expected memory"));
        };
        let m = self
            .memories
            .get_mut(i)
            .ok_or_else(|| invalid("unknown memory"))?;
        let old = m.limits.min;
        let Some(new) = old
            .checked_add(delta)
            .filter(|&n| n <= page_cap.min(m.limits.max.unwrap_or(65536)))
        else {
            return Ok(None);
        };
        m.limits.min = new;
        Ok(Some(old))
    }
    pub fn grow_table(
        &mut self,
        address: Address,
        delta: u32,
        value: Value,
        element_cap: u32,
    ) -> Result<Option<u32>> {
        self.check_reference(value)?;
        let Address::Table(i) = address else {
            return Err(invalid("expected table"));
        };
        let t = self
            .tables
            .get_mut(i)
            .ok_or_else(|| invalid("unknown table"))?;
        match_value(t.ty, value)?;
        let old = t.limits.min;
        let Some(new) = old
            .checked_add(delta)
            .filter(|&n| n <= element_cap.min(t.limits.max.unwrap_or(u32::MAX)))
        else {
            return Ok(None);
        };
        if !matches!(value, Value::Func(None) | Value::Extern(None)) {
            for index in old..new {
                t.set(index, value);
            }
        }
        t.limits.min = new;
        Ok(Some(old))
    }
    /// Hash sparse zero runs in logarithmic time, including the unused tail.
    pub fn memory_digest(&self, address: Address) -> Result<u64> {
        let Address::Memory(i) = address else {
            return Err(invalid("expected memory"));
        };
        let m = self
            .memories
            .get(i)
            .ok_or_else(|| invalid("unknown memory"))?;
        const PRIME: u64 = 0x100000001b3;
        fn zeros(mut n: u64, mut h: u64) -> u64 {
            let mut p = PRIME;
            while n != 0 {
                if n & 1 != 0 {
                    h = h.wrapping_mul(p);
                }
                p = p.wrapping_mul(p);
                n >>= 1;
            }
            h
        }
        let mut h = 0xcbf29ce484222325;
        let mut pos = 0;
        for (&index, &byte) in &m.bytes {
            let i = u64::from(index);
            h = (zeros(i - pos, h) ^ u64::from(byte)).wrapping_mul(PRIME);
            pos = i + 1;
        }
        Ok(zeros(u64::from(m.limits.min) * 65536 - pos, h))
    }
    fn matches(&self, addr: Address, ty: &ExternalType) -> bool {
        match (addr, ty) {
            (Address::Func(i), ExternalType::Func(want)) => self.functions.get(i) == Some(want),
            (Address::Global(i), ExternalType::Global(want)) => self
                .globals
                .get(i)
                .is_some_and(|(actual, _)| actual == want),
            (Address::Memory(i), ExternalType::Memory(want)) => self
                .memories
                .get(i)
                .is_some_and(|m| compatible(m.limits, *want)),
            (Address::Table(i), ExternalType::Table(t, want)) => self
                .tables
                .get(i)
                .is_some_and(|m| *t == m.ty && compatible(m.limits, *want)),
            _ => false,
        }
    }
}
#[derive(Clone, Debug, Default)]
pub struct Instance<'a> {
    funcs: Vec<usize>,
    globals: Vec<usize>,
    tables: Vec<usize>,
    memories: Vec<usize>,
    exports: BTreeMap<&'a str, Address>,
    data: Vec<&'a [u8]>,
    elements: Vec<Vec<Value>>,
}
impl<'a> Instance<'a> {
    fn push(&mut self, addr: Address) {
        match addr {
            Address::Func(i) => self.funcs.push(i),
            Address::Global(i) => self.globals.push(i),
            Address::Table(i) => self.tables.push(i),
            Address::Memory(i) => self.memories.push(i),
        }
    }
    pub fn memory(&self, i: u32) -> Result<Address> {
        Ok(Address::Memory(*lookup(&self.memories, i, "memory")?))
    }
    pub fn table(&self, i: u32) -> Result<Address> {
        Ok(Address::Table(*lookup(&self.tables, i, "table")?))
    }
    pub fn global(&self, i: u32) -> Result<Address> {
        Ok(Address::Global(*lookup(&self.globals, i, "global")?))
    }
    pub fn function(&self, i: u32) -> Result<Address> {
        Ok(Address::Func(*lookup(&self.funcs, i, "function")?))
    }
    pub fn export(&self, name: &str) -> Option<Address> {
        self.exports.get(name).copied()
    }
    pub fn passive_data(&self, i: u32) -> Result<&'a [u8]> {
        Ok(*lookup(&self.data, i, "data")?)
    }
    pub fn passive_elements(&self, i: u32) -> Result<&[Value]> {
        Ok(lookup(&self.elements, i, "element")?)
    }
    fn eval(&self, e: Expr, s: &Store) -> Result<Value> {
        match e {
            Expr::Value(v) => Ok(v),
            Expr::ImportedGlobal(n) => s.global(self.global(n)?),
            Expr::Function(n) => Ok(Value::Func(Some(*lookup(&self.funcs, n, "function")?))),
        }
    }
    fn offset(&self, e: Expr, s: &Store) -> Result<u32> {
        match self.eval(e, s)? {
            Value::Bits(WasmVal::I32(n)) => Ok(n),
            _ => Err(invalid("segment offset must be i32")),
        }
    }
}
#[derive(Debug)]
pub struct Instantiation<'a> {
    pub instance: Option<Instance<'a>>,
    pub outcome: ExecutionOutcome,
}
impl Instantiation<'_> {
    fn trap(reason: TrapReason, fuel: u64) -> Self {
        Self {
            instance: None,
            outcome: ExecutionOutcome::Trapped {
                reason,
                remaining_fuel: fuel,
            },
        }
    }
}
/// Validated start dispatch. An imported function has no local body. A local
/// body's bytes include its local declarations followed by its instructions.
#[derive(Clone, Copy, Debug)]
pub struct StartCall<'a> {
    pub index: u32,
    pub address: Address,
    pub body: Option<&'a [u8]>,
}
impl<'a> InitPlan<'a> {
    /// Resolve module imports in declaration order. All link errors precede
    /// store writes. As in Core 2.0, earlier segment/start effects on imports
    /// remain observable if a later segment or start traps.
    pub fn instantiate(
        &self,
        store: &mut Store,
        mut resolve: impl FnMut(&Import<'a>) -> Option<Address>,
        fuel: u64,
        start: impl FnOnce(StartCall<'a>, &Instance<'a>, &mut Store, u64) -> ExecutionOutcome,
    ) -> Result<Instantiation<'a>> {
        let mut instance = Instance::default();
        for import in &self.imports {
            let a = resolve(import).ok_or_else(|| {
                invalid(&format!("missing import {}.{}", import.module, import.name))
            })?;
            if !store.matches(a, &import.ty) {
                return Err(invalid(&format!(
                    "type mismatch for {}.{}",
                    import.module, import.name
                )));
            }
            instance.push(a);
        }
        let imported_funcs = instance.funcs.len();
        for &t in self.module.function_types().iter().skip(imported_funcs) {
            instance.push(store.add_function(lookup(self.module.types(), t, "type")?.clone()));
        }
        for &(ty, limits) in &self.tables {
            instance.push(store.add_table(ty, limits)?);
        }
        for &limits in &self.memories {
            instance.push(store.add_memory(limits)?);
        }
        for &(ty, e) in &self.globals {
            let v = instance.eval(e, store)?;
            instance.push(store.add_global(ty, v)?);
        }
        for e in self.module.exports() {
            let address = match e.kind {
                0 => instance.function(e.index)?,
                1 => Address::Table(*lookup(&instance.tables, e.index, "table")?),
                2 => Address::Memory(*lookup(&instance.memories, e.index, "memory")?),
                3 => instance.global(e.index)?,
                _ => return Err(invalid("export kind")),
            };
            instance.exports.insert(e.name, address);
        }
        for e in &self.elements {
            let values = e
                .values
                .iter()
                .map(|&v| instance.eval(v, store))
                .collect::<Result<Vec<_>>>()?;
            if let Some((idx, offset)) = e.place {
                let base = instance.offset(offset, store)?;
                let table = &mut store.tables[*lookup(&instance.tables, idx, "table")?];
                if u64::from(base) + values.len() as u64 > u64::from(table.limits.min) {
                    return Ok(Instantiation::trap(TrapReason::UndefinedTableElement, fuel));
                }
                for (j, &value) in values.iter().enumerate() {
                    table.set(base + j as u32, value);
                }
            }
            instance
                .elements
                .push(if e.passive { values } else { vec![] });
        }
        for d in &self.data {
            if let Some(offset) = d.offset {
                let base = instance.offset(offset, store)?;
                let mem = &mut store.memories[*lookup(&instance.memories, 0, "memory")?];
                if !mem.fits(base, d.bytes.len()) {
                    return Ok(Instantiation::trap(
                        TrapReason::OutOfBoundsMemoryAccess,
                        fuel,
                    ));
                }
                mem.write(base, d.bytes);
                instance.data.push(&[]);
            } else {
                instance.data.push(d.bytes);
            }
        }
        let outcome = if let Some(n) = self.module.start() {
            let body = if (n as usize) < imported_funcs {
                None
            } else {
                Some(
                    *self
                        .module
                        .bodies()
                        .get(n as usize - imported_funcs)
                        .ok_or_else(|| invalid("missing start body"))?,
                )
            };
            start(
                StartCall {
                    index: n,
                    address: instance.function(n)?,
                    body,
                },
                &instance,
                store,
                fuel,
            )
        } else {
            ExecutionOutcome::Values {
                results: vec![],
                remaining_fuel: fuel,
            }
        };
        if matches!(&outcome,ExecutionOutcome::Values{results,..} if !results.is_empty()) {
            return Err(invalid("start executor returned unexpected values"));
        }
        let instance = matches!(outcome, ExecutionOutcome::Values { .. }).then_some(instance);
        Ok(Instantiation { instance, outcome })
    }
    /// Embedders needing all-or-nothing publication can isolate store writes,
    /// including writes to imported resources. External effects of a host
    /// callback cannot be rolled back by a Wasm store snapshot.
    pub fn instantiate_atomic(
        &self,
        store: &mut Store,
        resolve: impl FnMut(&Import<'a>) -> Option<Address>,
        fuel: u64,
        start: impl FnOnce(StartCall<'a>, &Instance<'a>, &mut Store, u64) -> ExecutionOutcome,
    ) -> Result<Instantiation<'a>> {
        let mut candidate = store.clone();
        let result = self.instantiate(&mut candidate, resolve, fuel, start)?;
        if result.instance.is_some() {
            *store = candidate;
        }
        Ok(result)
    }
}
