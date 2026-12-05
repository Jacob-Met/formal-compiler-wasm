use fcmp_abi::TargetIsa;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};
static SERIAL: AtomicUsize = AtomicUsize::new(0);
pub struct Assembly {
    dir: PathBuf,
    target: TargetIsa,
}
impl Assembly {
    pub fn new(target: TargetIsa, source: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "fcmp-disasm-{}-{}",
            std::process::id(),
            SERIAL.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        let asm = dir.join("instructions.s");
        fs::write(&asm, source).unwrap();
        let triple = match target {
            TargetIsa::X86_64Avx2 => "x86_64-linux-gnu",
            TargetIsa::AArch64Neon => "aarch64-linux-gnu",
        };
        let out = Command::new("clang")
            .args(["-target", triple, "-c"])
            .arg(&asm)
            .arg("-o")
            .arg(dir.join("prog.o"))
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        Self { dir, target }
    }
    pub fn object(&self) -> Vec<u8> {
        section(&self.dir.join("prog.o"), b".text")
    }
    #[allow(dead_code)]
    pub fn linked(&self, symbol: u64) -> Vec<u8> {
        let emulation = match self.target {
            TargetIsa::X86_64Avx2 => "elf_x86_64",
            TargetIsa::AArch64Neon => "aarch64elf",
        };
        let image = self.dir.join("elf");
        let out = Command::new("ld.lld")
            .args([
                "-m",
                emulation,
                "--no-relax",
                "--image-base=0",
                "-Ttext=0x10ff8",
                "-e",
                "entry",
                "--defsym",
                &format!("destination={symbol}"),
            ])
            .arg(self.dir.join("prog.o"))
            .arg("-o")
            .arg(&image)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        section(&image, b".text")
    }
}
impl Drop for Assembly {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}
fn section(file: &Path, name: &[u8]) -> Vec<u8> {
    let elf = fs::read(file).unwrap();
    assert_eq!(&elf[..6], b"\x7fELF\x02\x01");
    let u64at = |i: usize| u64::from_le_bytes(elf[i..i + 8].try_into().unwrap()) as usize;
    let u16at = |i: usize| u16::from_le_bytes(elf[i..i + 2].try_into().unwrap()) as usize;
    let headers = u64at(40);
    let stride = u16at(58);
    let count = u16at(60);
    let names = u64at(headers + stride * u16at(62) + 24);
    for i in 0..count {
        let h = headers + i * stride;
        let start = names + u32::from_le_bytes(elf[h..h + 4].try_into().unwrap()) as usize;
        if elf[start..].split(|x| *x == 0).next() == Some(name) {
            let p = u64at(h + 24);
            return elf[p..p + u64at(h + 32)].to_vec();
        }
    }
    panic!("section missing")
}
