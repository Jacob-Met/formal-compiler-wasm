"""Assemble and run the generated leaf functions on QEMU's AArch64 CPU."""
import os
from pathlib import Path
import selectors
import shutil
import signal
import subprocess
import sys
import tempfile
import time


def tool(*names):
    for name in names:
        if path := shutil.which(name):
            return path
    raise RuntimeError(f"required assembler/linker unavailable: {names}")


def run(src):
    with tempfile.TemporaryDirectory(prefix="fcmp-qemu-") as tmp:
        d = Path(tmp)
        (d / "guest.s").write_bytes(src)
        subprocess.run([tool("llvm-mc", "llvm-mc-21"), "-triple=aarch64", "-filetype=obj",
                        str(d / "guest.s"), "-o", str(d / "guest.o")], check=True)
        subprocess.run([tool("ld.lld","ld.lld-21"), "-m","aarch64elf","-Ttext=0x40080000",
                        "-o", str(d / "guest"), str(d / "guest.o")], check=True)
        env = os.environ.copy()
        qemu = shutil.which("qemu-system-aarch64")
        args = ["-M","virt","-cpu","cortex-a57","-kernel",str(d / "guest"),"-semihosting","-nographic"]
        if qemu:
            cmd = [qemu, *args]
        else:
            sdk = Path(env.get("ANDROID_HOME","/usr/lib/android-sdk"))
            engine = sdk / "emulator"
            qemu = engine / "qemu/linux-x86_64/qemu-system-aarch64-headless"
            images = sorted((sdk / "system-images").glob("*/*/*/kernel-ranchu"))
            if not qemu.is_file() or not images:
                raise RuntimeError("AArch64 QEMU is required for native byte execution")
            sysdir = d / "sys"
            sysdir.mkdir()
            for file in images[0].parent.iterdir():
                (sysdir / file.name).symlink_to(file)
            (d / "data.img").touch()
            env.update(LD_LIBRARY_PATH=str(engine / "lib64"),ANDROID_EMULATOR_HOME=tmp)
            cmd = [str(qemu), "-sysdir", str(sysdir), "-kernel", str(sysdir / "kernel-ranchu"),
                   "-datadir", tmp, "-data", str(d / "data.img"), "-no-window", "-no-audio",
                   "-no-snapshot", "-accel","off","-no-metrics","-gpu","off","-qemu",*args]
        guest = subprocess.Popen(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, start_new_session=True)
        observed = bytearray()
        try:
            with selectors.DefaultSelector() as sel:
                sel.register(guest.stdout, selectors.EVENT_READ)
                deadline = time.monotonic() + 35
                while time.monotonic() < deadline and sel.select(max(0,deadline-time.monotonic())):
                    part=os.read(guest.stdout.fileno(),65536)
                    if not part:
                        break
                    observed.extend(part)
                    if b"FCMP_A64_FAIL_" in observed:
                        break
                    if b"FCMP_A64_PASS" in observed:
                        return
            raise RuntimeError(observed[-4000:].decode(errors="replace"))
        finally:
            if guest.poll() is None:
                os.killpg(guest.pid,signal.SIGTERM)
                try:
                    guest.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    os.killpg(guest.pid,signal.SIGKILL)
                    guest.wait()


if __name__ == "__main__":
    run(sys.stdin.buffer.read())
