use super::{bad, Result};
use fcmp_interp_mem::LinearMemory;
use std::ops::Range;

pub const TEXT: u64 = 0x0010_0000;
pub const STACK: u64 = 0x2000_0000;
pub const VM: u64 = 0x1_0000_0000;
pub const RETURN: u64 = u64::MAX - 3;
const LIMIT: usize = 64 << 20;

#[derive(Clone)]
struct Region {
    start: u64,
    data: Vec<u8>,
    writable: bool,
    executable: bool,
}
#[derive(Clone)]
pub struct Image {
    pub entry: u64,
    regions: Vec<Region>,
    bytes: usize,
}
impl Image {
    pub fn raw(entry: u64, text: &[u8]) -> Result<Self> {
        if text.is_empty() || text.len() % 4 != 0 || entry % 4 != 0 {
            return Err(bad("unaligned or empty A64 text"));
        }
        let mut image = Self {
            entry,
            regions: Vec::new(),
            bytes: 0,
        };
        image.map(entry, text, text.len(), false, true)?;
        Ok(image)
    }
    fn map(
        &mut self,
        start: u64,
        data: &[u8],
        size: usize,
        writable: bool,
        executable: bool,
    ) -> Result<()> {
        let end = start
            .checked_add(size as u64)
            .ok_or_else(|| bad("mapping wraps"))?;
        if size == 0
            || data.len() > size
            || size > LIMIT - self.bytes
            || end > VM
            || writable && executable
            || self
                .regions
                .iter()
                .any(|r| r.start < end && start < r.start + r.data.len() as u64)
        {
            return Err(bad("invalid or overlapping guest mapping"));
        }
        let mut bytes = vec![0; size];
        bytes[..data.len()].copy_from_slice(data);
        self.regions.push(Region {
            start,
            data: bytes,
            writable,
            executable,
        });
        self.bytes += size;
        Ok(())
    }
    pub fn data(&mut self, start: u64, bytes: &[u8], size: usize, writable: bool) -> Result<()> {
        self.map(start, bytes, size, writable, false)
    }
    /// Linked little-endian EM_AARCH64 ELF64 executables. No dynamic loader, relocations or syscalls.
    pub fn elf(b: &[u8]) -> Result<Self> {
        fn u(b: &[u8], i: usize, n: usize) -> Result<u64> {
            let v = b
                .get(i..i.checked_add(n).ok_or_else(|| bad("ELF offset"))?)
                .ok_or_else(|| bad("truncated ELF"))?;
            let mut a = [0u8; 8];
            a[..n].copy_from_slice(v);
            Ok(u64::from_le_bytes(a))
        }
        if b.get(..7) != Some(b"\x7fELF\x02\x01\x01")
            || u(b, 16, 2)? != 2
            || u(b, 18, 2)? != 183
            || u(b, 20, 4)? != 1
            || u(b, 52, 2)? != 64
            || u(b, 54, 2)? != 56
        {
            return Err(bad("invalid AArch64 ELF header"));
        }
        let entry = u(b, 24, 8)?;
        let off = usize::try_from(u(b, 32, 8)?).map_err(|_| bad("ELF offset"))?;
        let count = u(b, 56, 2)? as usize;
        if count > 128 || off.checked_add(56 * count).is_none_or(|n| n > b.len()) {
            return Err(bad("ELF program headers"));
        }
        let mut out = Self {
            entry,
            regions: vec![],
            bytes: 0,
        };
        for i in 0..count {
            let h = off + i * 56;
            let ty = u(b, h, 4)?;
            if matches!(ty, 2 | 3) {
                return Err(bad("dynamic image unsupported"));
            }
            if ty != 1 {
                continue;
            }
            let flags = u(b, h + 4, 4)?;
            let file = u(b, h + 8, 8)?;
            let va = u(b, h + 16, 8)?;
            let fsz = u(b, h + 32, 8)?;
            let size = u(b, h + 40, 8)?;
            let align = u(b, h + 48, 8)?;
            if fsz > size
                || size > LIMIT as u64
                || flags & 4 == 0
                || flags & !7 != 0
                || align > 1 && (!align.is_power_of_two() || file % align != va % align)
            {
                return Err(bad("bad ELF load segment"));
            }
            let end = file
                .checked_add(fsz)
                .filter(|&x| x <= b.len() as u64)
                .ok_or_else(|| bad("ELF file span"))?;
            if size != 0 {
                out.map(
                    va,
                    &b[file as usize..end as usize],
                    size as usize,
                    flags & 2 != 0,
                    flags & 1 != 0,
                )?;
            }
        }
        if entry % 4 != 0
            || out
                .locate(entry, 4)
                .filter(|(i, _)| out.regions[*i].executable)
                .is_none()
        {
            return Err(bad("ELF entry outside executable text"));
        }
        Ok(out)
    }
    fn locate(&self, addr: u64, n: usize) -> Option<(usize, Range<usize>)> {
        self.regions.iter().enumerate().find_map(|(i, r)| {
            let j = usize::try_from(addr.checked_sub(r.start)?).ok()?;
            let end = j.checked_add(n)?;
            (end <= r.data.len()).then_some((i, j..end))
        })
    }
}
pub(super) struct Memory<'a> {
    image: Image,
    pub linear: &'a mut LinearMemory,
}
impl<'a> Memory<'a> {
    pub fn new(mut image: Image, linear: &'a mut LinearMemory, stack: usize) -> Result<Self> {
        if stack == 0 || stack % 16 != 0 {
            return Err(bad("stack size must be a positive multiple of 16"));
        }
        image.data(STACK, &[], stack, true)?;
        Ok(Self { image, linear })
    }
    pub fn fetch(&self, pc: u64) -> Result<u32> {
        let (i, r) = self
            .image
            .locate(pc, 4)
            .filter(|(i, _)| pc % 4 == 0 && self.image.regions[*i].executable)
            .ok_or_else(|| bad("instruction fetch outside executable text"))?;
        Ok(u32::from_le_bytes(
            self.image.regions[i].data[r]
                .try_into()
                .map_err(|_| bad("instruction length"))?,
        ))
    }
    pub fn read(&self, addr: u64, out: &mut [u8]) -> Result<()> {
        if addr >= VM {
            let off = u32::try_from(addr - VM).map_err(|_| bad("address outside VMContext"))?;
            self.linear
                .read(off, 0, out)
                .map_err(|_| bad("guest linear read out of bounds"))
        } else {
            let (i, r) = self
                .image
                .locate(addr, out.len())
                .ok_or_else(|| bad("guest read out of bounds"))?;
            out.copy_from_slice(&self.image.regions[i].data[r]);
            Ok(())
        }
    }
    pub fn write(&mut self, addr: u64, bytes: &[u8]) -> Result<()> {
        if addr >= VM {
            let off = u32::try_from(addr - VM).map_err(|_| bad("address outside VMContext"))?;
            self.linear
                .write(off, 0, bytes)
                .map_err(|_| bad("guest linear write out of bounds"))
        } else {
            let (i, r) = self
                .image
                .locate(addr, bytes.len())
                .filter(|(i, _)| self.image.regions[*i].writable)
                .ok_or_else(|| bad("unmapped or readonly guest write"))?;
            self.image.regions[i].data[r].copy_from_slice(bytes);
            Ok(())
        }
    }
}
