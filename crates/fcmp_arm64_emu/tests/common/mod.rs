#![allow(dead_code)]
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::{
    fs,
    io::Write,
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};
static NEXT: AtomicU64 = AtomicU64::new(0);
pub fn wat(src: &str) -> Vec<u8> {
    let mut p = Command::new("wat2wasm")
        .args(["-", "--output=-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    p.stdin.take().unwrap().write_all(src.as_bytes()).unwrap();
    let o = p.wait_with_output().unwrap();
    assert!(o.status.success());
    o.stdout
}
pub fn link(src: &str, symbol: &str) -> Vec<u8> {
    let path = std::env::temp_dir().join(format!(
        "a64-emu-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&path).unwrap();
    fs::write(path.join("guest.s"), src).unwrap();
    let clang = if std::path::Path::new("/usr/bin/clang-21").exists() {
        "clang-21"
    } else {
        "clang"
    };
    let output = Command::new(clang)
        .current_dir(&path)
        .args([
            "--target=aarch64-linux-gnu",
            "-nostdlib",
            "-static",
            "-fuse-ld=lld",
            "-Wl,--build-id=none",
            "-Xlinker",
            "-e",
            "-Xlinker",
            symbol,
            "guest.s",
            "-o",
            "guest",
        ])
        .output()
        .unwrap();
    let image = fs::read(path.join("guest"));
    fs::remove_dir_all(path).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    image.unwrap()
}
pub fn original<'a>(wasm: &'a [u8]) -> Vm<'a> {
    let mut vm = Vm::new(Limits::default());
    vm.instantiate("m", Module::compile(wasm).unwrap(), 1000)
        .unwrap();
    vm
}
