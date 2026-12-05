use super::{error, Result, VMContext};
use fcmp_abi::FuncSig;
use std::{
    ffi::c_void,
    fmt::Write as _,
    fs, io,
    os::unix::fs::DirBuilderExt,
    path::PathBuf,
    process::Command,
    ptr::NonNull,
    sync::atomic::{AtomicU64, Ordering},
};

const READ: i32 = 1;
const WRITE: i32 = 2;
const EXEC: i32 = 4;
extern "C" {
    fn mmap(
        addr: *mut c_void,
        length: usize,
        protection: i32,
        flags: i32,
        fd: i32,
        offset: i64,
    ) -> *mut c_void;
    fn munmap(addr: *mut c_void, length: usize) -> i32;
    fn mprotect(addr: *mut c_void, length: usize, protection: i32) -> i32;
    fn getpagesize() -> i32;
    fn personality(persona: std::os::raw::c_ulong) -> i32;
}

pub(super) struct Region {
    ptr: NonNull<u8>,
    len: usize,
}
impl Region {
    pub fn new(len: usize) -> Result<Self> {
        if len == 0 || len > isize::MAX as usize {
            return Err(error("invalid mapping size"));
        }
        // Linux may add execute permission implicitly for legacy personalities.
        // Refuse to allocate before any writable pages can be exposed that way.
        let flags = unsafe { personality(0xffff_ffff) };
        if flags < 0 {
            return Err(error(io::Error::last_os_error()));
        }
        if flags & 0x0400000 != 0 {
            return Err(error("legacy READ_IMPLIES_EXEC conflicts with W^X"));
        }
        // Linux x86-64 MAP_PRIVATE | MAP_ANONYMOUS. This mapping has no file alias.
        let p = unsafe { mmap(std::ptr::null_mut(), len, READ | WRITE, 0x02 | 0x20, -1, 0) };
        if p as isize == -1 {
            return Err(error(io::Error::last_os_error()));
        }
        match NonNull::new(p.cast()) {
            Some(ptr) => Ok(Self { ptr, len }),
            None => {
                unsafe { munmap(p, len) };
                Err(error("null mapping"))
            }
        }
    }
    pub fn bytes(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
    }
    pub fn bytes_mut(&mut self) -> &mut [u8] {
        unsafe { std::slice::from_raw_parts_mut(self.ptr.as_ptr(), self.len) }
    }
}
impl Drop for Region {
    fn drop(&mut self) {
        unsafe { munmap(self.ptr.as_ptr().cast(), self.len) };
    }
}

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let p =
                std::env::temp_dir().join(format!("fcmp-assembler-{}-{id}", std::process::id()));
            match fs::DirBuilder::new().mode(0o700).create(&p) {
                Ok(()) => return Ok(Self(p)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(error(e)),
            }
        }
    }
    fn run(&self, exe: &str, args: &[&str]) -> Result<()> {
        let out = Command::new(exe)
            .current_dir(&self.0)
            .args(args)
            .output()
            .map_err(error)?;
        if !out.status.success() {
            return Err(error(format!(
                "{exe}: {}",
                String::from_utf8_lossy(&out.stderr)
            )));
        }
        Ok(())
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Phase {
    Writable,
    Sealed,
}

pub(super) struct Image {
    region: Region,
    table: usize,
    entries: usize,
}
// The sole writable view is consumed before Image is constructed. Neither the
// code pages nor their dispatch table can be modified through any Image method.
unsafe impl Send for Image {}
unsafe impl Sync for Image {}

impl Image {
    pub fn from_selection(
        mut assembly: String,
        signatures: &[FuncSig],
        mut observe: impl FnMut(Phase, usize, usize) -> Result<()>,
    ) -> Result<Self> {
        let page = usize::try_from(unsafe { getpagesize() }).map_err(error)?;
        if !page.is_power_of_two() || page < 16 {
            return Err(error("unsupported host page size"));
        }
        let scratch = Scratch::new()?;
        let count = signatures.len();
        assembly.push_str("\n.text\n");
        let mut script =
            format!("SECTIONS {{ . = 0; .text : {{ *(.text) }} . = ALIGN({page}); .rodata : {{\n");
        for (index, sig) in signatures.iter().enumerate() {
            super::bridge::append(&mut assembly, index, sig)?;
            writeln!(script, "QUAD(entry_{index})").unwrap();
        }
        script.push_str("QUAD(SIZEOF(.text)) } /DISCARD/ : { *(.note.GNU-stack) } }\n");
        fs::write(scratch.0.join("selected.s"), assembly).map_err(error)?;
        fs::write(scratch.0.join("layout.ld"), script).map_err(error)?;
        scratch.run("/usr/bin/as", &["--64", "-o", "code.o", "selected.s"])?;
        scratch.run(
            "/usr/bin/ld",
            &[
                "-m",
                "elf_x86_64",
                "--no-undefined",
                "--oformat=binary",
                "-T",
                "layout.ld",
                "-o",
                "image",
                "code.o",
            ],
        )?;
        let bytes = fs::read(scratch.0.join("image")).map_err(error)?;
        let metadata = count
            .checked_add(1)
            .and_then(|n| n.checked_mul(8))
            .ok_or_else(|| error("image overflow"))?;
        let table = bytes
            .len()
            .checked_sub(metadata)
            .ok_or_else(|| error("missing entry table"))?;
        if table == 0 || table % page != 0 {
            return Err(error("misaligned read-only table"));
        }
        let mut words = bytes[table..]
            .chunks_exact(8)
            .map(|b| u64::from_le_bytes(b.try_into().unwrap()) as usize);
        let extent = words
            .next_back()
            .ok_or_else(|| error("missing text extent"))?;
        if extent == 0 || extent > table || words.any(|offset| offset >= extent) {
            return Err(error("entry outside text"));
        }
        let mut region = Region::new(bytes.len())?;
        region.bytes_mut().copy_from_slice(&bytes);
        let base = region.ptr.as_ptr();
        observe(Phase::Writable, base as usize, table)?;
        // Seal the entry table separately. It remains non-executable.
        if unsafe { mprotect(base.add(table).cast(), metadata, READ) } != 0
            || unsafe { mprotect(base.cast(), table, READ | EXEC) } != 0
        {
            return Err(error(io::Error::last_os_error()));
        }
        observe(Phase::Sealed, base as usize, table)?;
        Ok(Self {
            region,
            table,
            entries: count,
        })
    }
    pub fn invoke(&self, index: usize, context: &mut VMContext) -> Result<()> {
        if index >= self.entries {
            return Err(error("invalid native entry"));
        }
        let at = self.table + 8 * index;
        let offset =
            u64::from_le_bytes(self.region.bytes()[at..at + 8].try_into().unwrap()) as usize;
        // Only validated internal function offsets can appear here. The code
        // receives live argument/result spans matching its validated signature.
        let entry: unsafe extern "C" fn(*mut VMContext) =
            unsafe { std::mem::transmute(self.region.ptr.as_ptr().add(offset)) };
        unsafe { entry(context) };
        Ok(())
    }
}
