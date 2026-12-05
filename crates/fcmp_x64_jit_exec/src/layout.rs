use super::{error, Result, ValType};
use fcmp_leb128::Cursor;
use fcmp_module_sections::Module;

pub(super) struct Initializer {
    pub start: usize,
    pub bytes: Vec<u8>,
}
pub(super) struct Declarations {
    pub pages: u32,
    pub has_memory: bool,
    pub data_count: Option<u32>,
    pub active: Vec<Initializer>,
}
struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (v, tail) = self
            .0
            .split_at_checked(n)
            .ok_or_else(|| error("truncated declaration"))?;
        self.0 = tail;
        Ok(v)
    }
    fn word(&mut self) -> Result<u32> {
        let mut c = Cursor::new(self.0);
        let v = c.read_u32()?;
        self.0 = c.remaining();
        Ok(v)
    }
    fn signed(&mut self) -> Result<i32> {
        let mut c = Cursor::new(self.0);
        let v = c.read_i32()?;
        self.0 = c.remaining();
        Ok(v)
    }
}
impl Declarations {
    pub fn read(module: &Module<'_>) -> Result<Self> {
        let mut d = Self {
            pages: 0,
            has_memory: false,
            data_count: None,
            active: Vec::new(),
        };
        for s in module.sections() {
            let mut r = Reader(s.payload);
            match s.id {
                0 | 1 | 3 | 7 | 10 => {}
                5 => {
                    let count = r.word()?;
                    if count == 0 {
                        continue;
                    }
                    if count != 1 {
                        return Err(error("runner requires at most one memory"));
                    }
                    d.has_memory = true;
                    let flags = r.word()?;
                    d.pages = r.word()?;
                    let max = if flags == 1 { Some(r.word()?) } else { None };
                    fcmp_interp_mem::LinearMemory::new(d.pages, max)?;
                }
                11 => {
                    for _ in 0..r.word()? {
                        let kind = r.word()?;
                        if kind == 2 {
                            let _ = r.word()?;
                        }
                        let start = if kind == 1 {
                            None
                        } else {
                            if r.take(1)? != [0x41] {
                                return Err(error("expected an i32 constant data offset"));
                            }
                            let n = r.signed()? as u32 as usize;
                            if r.take(1)? != [0x0b] {
                                return Err(error("unterminated offset"));
                            }
                            Some(n)
                        };
                        let length = r.word()? as usize;
                        let bytes = r.take(length)?;
                        if let Some(start) = start {
                            d.active.push(Initializer {
                                start,
                                bytes: bytes.to_vec(),
                            })
                        }
                    }
                }
                12 => d.data_count = Some(r.word()?),
                _ => return Err(error(format!("unsupported runtime section {}", s.id))),
            }
        }
        for (&idx, body) in module.function_types().iter().zip(module.bodies()) {
            let sig = &module.types()[idx as usize];
            if sig
                .params
                .iter()
                .chain(&sig.results)
                .any(|t| !matches!(t, ValType::I32 | ValType::I64))
            {
                return Err(error("native integer signature required"));
            }
            // Reject oversized run-length declarations before a downstream
            // compiler expands them. This is the selector's native-frame ceiling.
            let mut locals = sig.params.len();
            let mut r = Reader(body);
            for _ in 0..r.word()? {
                let n = r.word()? as usize;
                r.take(1)?;
                locals = locals
                    .checked_add(n)
                    .ok_or_else(|| error("local count overflow"))?;
            }
            if locals > 8192 || sig.results.len() > 8192 {
                return Err(error("native frame exceeds 8192 local slots"));
            }
        }
        Ok(d)
    }
}
