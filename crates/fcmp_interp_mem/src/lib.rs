//! Wasm32 linear memory. Unwritten pages are implicit zeros, so the exact
//! four-GiB boundary can be represented even on a narrow host.
#![forbid(unsafe_code)]
mod function;
pub use fcmp_abi::{CompileError, ExecutionOutcome, FuncSig, TrapReason, ValType, WasmVal};
pub use function::MemoryFunction;
use std::collections::BTreeMap;
pub const PAGE_SIZE: usize = 65536;
pub const MAX_PAGES: u32 = 65536;
const FNV_PRIME: u64 = 0x100000001b3;

pub struct LinearMemory {
    pages: u32,
    maximum: u32,
    data: BTreeMap<u32, Box<[u8]>>,
}

impl LinearMemory {
    pub fn new(initial: u32, maximum: Option<u32>) -> Result<Self, CompileError> {
        let maximum = maximum.unwrap_or(MAX_PAGES);
        if initial > maximum || maximum > MAX_PAGES {
            return Err(CompileError::TranslationValidationFailure(
                "invalid memory32 limits".into(),
            ));
        }
        Ok(Self {
            pages: initial,
            maximum,
            data: BTreeMap::new(),
        })
    }
    pub fn size(&self) -> u32 {
        self.pages
    }
    pub fn byte_len(&self) -> u64 {
        u64::from(self.pages) * PAGE_SIZE as u64
    }
    pub fn grow(&mut self, delta: u32) -> u32 {
        let old = self.pages;
        if delta > self.maximum - old {
            return u32::MAX;
        }
        self.pages += delta;
        old
    }
    fn address(&self, base: u32, offset: u32, width: u64) -> Result<u64, TrapReason> {
        let start = u64::from(base) + u64::from(offset);
        if start > self.byte_len() || width > self.byte_len() - start {
            return Err(TrapReason::OutOfBoundsMemoryAccess);
        }
        Ok(start)
    }
    fn chunks(mut start: u64, mut len: usize, mut f: impl FnMut(u32, usize, usize)) {
        while len > 0 {
            let offset = (start % PAGE_SIZE as u64) as usize;
            let n = len.min(PAGE_SIZE - offset);
            f((start / PAGE_SIZE as u64) as u32, offset, n);
            start += n as u64;
            len -= n;
        }
    }
    fn read_at(&self, start: u64, out: &mut [u8]) {
        let mut cursor = 0;
        Self::chunks(start, out.len(), |page, offset, n| {
            let dest = &mut out[cursor..cursor + n];
            match self.data.get(&page) {
                Some(p) => dest.copy_from_slice(&p[offset..offset + n]),
                None => dest.fill(0),
            }
            cursor += n;
        });
    }
    fn write_at(&mut self, start: u64, input: &[u8]) {
        let mut cursor = 0;
        Self::chunks(start, input.len(), |page, offset, n| {
            let src = &input[cursor..cursor + n];
            if let Some(p) = self.data.get_mut(&page) {
                p[offset..offset + n].copy_from_slice(src);
            } else if src.iter().any(|&b| b != 0) {
                let mut p = vec![0; PAGE_SIZE].into_boxed_slice();
                p[offset..offset + n].copy_from_slice(src);
                self.data.insert(page, p);
            }
            cursor += n;
        });
    }
    pub fn read(&self, base: u32, offset: u32, out: &mut [u8]) -> Result<(), TrapReason> {
        let start = self.address(base, offset, out.len() as u64)?;
        self.read_at(start, out);
        Ok(())
    }
    pub fn write(&mut self, base: u32, offset: u32, input: &[u8]) -> Result<(), TrapReason> {
        let start = self.address(base, offset, input.len() as u64)?;
        self.write_at(start, input);
        Ok(())
    }
    pub fn fill(&mut self, dest: u32, byte: u8, len: u32) -> Result<(), TrapReason> {
        let dest = self.address(dest, 0, u64::from(len))?;
        Self::chunks(dest, len as usize, |page, offset, n| {
            if byte == 0 && offset == 0 && n == PAGE_SIZE {
                self.data.remove(&page);
            } else if let Some(p) = self.data.get_mut(&page) {
                p[offset..offset + n].fill(byte);
            } else if byte != 0 {
                let mut p = vec![0; PAGE_SIZE].into_boxed_slice();
                p[offset..offset + n].fill(byte);
                self.data.insert(page, p);
            }
        });
        Ok(())
    }
    /// Both ranges are checked before the first change. Direction and a fixed
    /// scratch buffer preserve memmove semantics across page boundaries.
    pub fn copy(&mut self, dest: u32, src: u32, len: u32) -> Result<(), TrapReason> {
        let len = u64::from(len);
        let dest = self.address(dest, 0, len)?;
        let src = self.address(src, 0, len)?;
        if dest == src || len == 0 {
            return Ok(());
        }
        let backwards = dest > src && dest < src + len;
        let mut buf = [0u8; 4096];
        let mut done = 0;
        while done < len {
            let n = (len - done).min(buf.len() as u64);
            let offset = if backwards { len - done - n } else { done };
            let chunk = &mut buf[..n as usize];
            self.read_at(src + offset, chunk);
            self.write_at(dest + offset, chunk);
            done += n;
        }
        Ok(())
    }
    /// FNV-1a over the entire logical memory. Zero runs multiply the hash by
    /// prime^n modulo 2^64, including the initial and trailing sparse pages.
    pub fn fnv1a64(&self) -> u64 {
        fn skip(mut n: u64) -> u64 {
            let (mut factor, mut power) = (1u64, FNV_PRIME);
            while n != 0 {
                if n & 1 != 0 {
                    factor = factor.wrapping_mul(power);
                }
                power = power.wrapping_mul(power);
                n >>= 1;
            }
            factor
        }
        let mut hash = 0xcbf29ce484222325u64;
        let mut end = 0;
        for (&page, p) in &self.data {
            let start = u64::from(page) * PAGE_SIZE as u64;
            hash = hash.wrapping_mul(skip(start - end));
            for &b in p.iter() {
                hash = (hash ^ u64::from(b)).wrapping_mul(FNV_PRIME);
            }
            end = start + PAGE_SIZE as u64;
        }
        hash.wrapping_mul(skip(self.byte_len() - end))
    }
}
