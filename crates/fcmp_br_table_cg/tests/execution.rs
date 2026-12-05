mod support;
use fcmp_abi::{fnv1a64, TargetIsa, ValType, WasmVal};
use fcmp_br_table_cg::{Dispatch, Placement};
use fcmp_shadow_vm::{Limits, Module, Vm};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};
use support::*;

fn llvm(dir: &Path, isa: TargetIsa, assembly: &str) -> Vec<u8> {
    let triple = if isa == TargetIsa::X86_64Avx2 {
        "x86_64"
    } else {
        "aarch64"
    };
    let obj = dir.join("case.o");
    let flat = dir.join("case.bin");
    let mut p = Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple", triple, "-o"])
        .arg(&obj)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    p.stdin
        .take()
        .unwrap()
        .write_all(assembly.as_bytes())
        .unwrap();
    assert!(p.wait().unwrap().success());
    assert!(Command::new("llvm-objcopy")
        .args(["--only-section=.text", "-O", "binary"])
        .arg(obj)
        .arg(&flat)
        .status()
        .unwrap()
        .success());
    fs::read(flat).unwrap()
}

fn bodies(dir: &Path, isa: TargetIsa, dispatch: &Dispatch) -> Vec<u8> {
    let x64 = isa == TargetIsa::X86_64Avx2;
    let mut s = if x64 {
        ".text\n.intel_syntax noprefix\n".to_string()
    } else {
        ".text\n".into()
    };
    for j in 0..COUNT {
        let first = PREFIX + 5;
        let a = j * 4;
        let key = 11 + j;
        let add = 27 + j;
        s += &format!(".org {}\n", (j + 1) * SLOT);
        s += &if x64 {
            format!("cmp qword ptr [rdx],{first}\njb .Ltrap{j}\nsub qword ptr [rdx],{first}\nmov eax,edi\nxor eax,{key}\nmov dword ptr [rsi+{a}],eax\ncmp qword ptr [rdx],4\njb .Ltrap{j}\nsub qword ptr [rdx],4\nlea eax,[rdi+{add}]\nmov [rdx+8],eax\nxor eax,eax\nret\n.Ltrap{j}:\nmov qword ptr [rdx],0\nmov eax,5\nret\n")
        } else {
            format!("ldr x9,[x2]\ncmp x9,#{first}\nb.lo .Ltrap{j}\nsub x9,x9,#{first}\nmov w10,#{key}\neor w10,w0,w10\nstr w10,[x1,#{a}]\ncmp x9,#4\nb.lo .Ltrap{j}\nsub x9,x9,#4\nstr x9,[x2]\nadd w10,w0,#{add}\nstr w10,[x2,#8]\nmov w0,#0\nret\n.Ltrap{j}:\nstr xzr,[x2]\nmov w0,#5\nret\n")
        };
    }
    let mut code = llvm(dir, isa, &s);
    code[..dispatch.text.len()].copy_from_slice(&dispatch.text);
    code
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
mod host {
    use super::*;
    use std::ffi::c_void;
    extern "C" {
        fn mmap(p: *mut c_void, n: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut c_void;
        fn mprotect(p: *mut c_void, n: usize, prot: i32) -> i32;
        fn munmap(p: *mut c_void, n: usize) -> i32;
    }
    pub struct Native {
        base: *mut u8,
        len: usize,
        entry: usize,
    }
    impl Native {
        pub fn new(text: &[u8], data: &[u8], reverse: bool) -> Self {
            assert!(text.len() <= CODE && data.len() <= CODE);
            let (entry, table) = if reverse { (CODE, 0) } else { (0, CODE) };
            unsafe {
                let base = mmap(std::ptr::null_mut(), 2 * CODE, 3, 0x22, -1, 0) as *mut u8;
                assert_ne!(base as isize, -1);
                std::ptr::copy_nonoverlapping(text.as_ptr(), base.add(entry), text.len());
                std::ptr::copy_nonoverlapping(data.as_ptr(), base.add(table), data.len());
                assert_eq!(mprotect(base.add(entry).cast(), CODE, 5), 0);
                assert_eq!(mprotect(base.add(table).cast(), CODE, 1), 0);
                Self {
                    base,
                    len: 2 * CODE,
                    entry,
                }
            }
        }
        pub fn call(&self, idx: u32, mem: &mut [u8], state: &mut [u64; 2]) -> u32 {
            // Only the trusted compiler test fixture above is mapped executable.
            unsafe {
                let f: extern "C" fn(u64, *mut u8, *mut u64) -> u32 =
                    std::mem::transmute(self.base.add(self.entry));
                f(
                    (0xdeadbeefu64 << 32) | u64::from(idx),
                    mem.as_mut_ptr(),
                    state.as_mut_ptr(),
                )
            }
        }
    }
    impl Drop for Native {
        fn drop(&mut self) {
            unsafe {
                munmap(self.base.cast(), self.len);
            }
        }
    }
}
fn machine(code: &[u8], d: &Dispatch, idx: u32, fuel: u64, slide: u64) -> (u32, [u64; 2], u64) {
    use fcmp_arm64_emu::{Image, Machine, VM};
    let mut image = Image::raw(d.at.text + slide, code).unwrap();
    image
        .data(d.at.rodata + slide, &d.rodata, d.rodata.len(), false)
        .unwrap();
    let context = 0x700000;
    let mut state = [0u8; 16];
    state[..8].copy_from_slice(&fuel.to_le_bytes());
    image.data(context, &state, 16, true).unwrap();
    let mut linear = fcmp_interp_mem::LinearMemory::new(1, Some(1)).unwrap();
    let mut cpu = Machine::new(image, &mut linear, 4096).unwrap();
    cpu.x[0] = 0xbaadf00d_00000000 | u64::from(idx);
    cpu.x[1] = VM;
    cpu.x[2] = context;
    cpu.run(96).unwrap();
    cpu.read(context, &mut state).unwrap();
    (
        cpu.x[0] as u32,
        [
            u64::from_le_bytes(state[..8].try_into().unwrap()),
            u64::from_le_bytes(state[8..].try_into().unwrap()),
        ],
        cpu.linear_hash(),
    )
}

#[test]
fn final_machine_dispatch_agrees_with_metered_wasm() {
    let dir = std::env::temp_dir().join(format!("fcmp-tables-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let mut rng = fcmp_abi::SplitMix64::new(0x91bd);
    let random = (0..37)
        .map(|_| (rng.next_u64() % 5) as u8)
        .collect::<Vec<_>>();
    for (arms, default) in [
        (Vec::new(), 4),
        (vec![3, 0, 3, 0, 4, 2, 3, 1], 2),
        (random, 3),
    ] {
        let wasm = wasm(&arms, default);
        for isa in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
            for reverse in [false, true] {
                let at = Placement {
                    text: BASE,
                    rodata: if reverse {
                        BASE - CODE as u64
                    } else {
                        BASE + CODE as u64
                    },
                };
                let dispatch = assemble(&wasm, isa, at);
                let code = bodies(&dir, isa, &dispatch);
                #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
                let native = (isa == TargetIsa::X86_64Avx2)
                    .then(|| host::Native::new(&code, &dispatch.rodata, reverse));
                for idx in inputs().into_iter().chain(0..arms.len() as u32) {
                    for fuel in [
                        0,
                        PREFIX,
                        PREFIX + 4,
                        PREFIX + 5,
                        PREFIX + 8,
                        PREFIX + 9,
                        77,
                    ] {
                        let mut vm = Vm::new(Limits::default());
                        vm.instantiate("m", Module::compile(&wasm).unwrap(), 100)
                            .unwrap();
                        let want = vm.invoke("m", "f", &[WasmVal::I32(idx)], fuel).unwrap();
                        let digest = vm.memory_digest("m", "m").unwrap();
                        let (status, state, hash) = if isa == TargetIsa::AArch64Neon {
                            machine(&code, &dispatch, idx, fuel, 12 + (idx as u64 % 9) * 4096)
                        } else {
                            #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
                            {
                                let mut mem = vec![0; 65536];
                                let mut state = [fuel, 0];
                                let status =
                                    native.as_ref().unwrap().call(idx, &mut mem, &mut state);
                                (status, state, fnv1a64(&mem))
                            }
                            #[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
                            {
                                continue;
                            }
                        };
                        let actual = fcmp_isel_x64_alu::decode_outcome(
                            status,
                            state[0],
                            &[ValType::I32],
                            &state[1..],
                        )
                        .unwrap();
                        assert_eq!(actual, want, "{isa:?} i={idx} fuel={fuel}");
                        assert_eq!(hash, digest, "{isa:?} memory i={idx} fuel={fuel}");
                    }
                }
            }
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn independent_llvm_intent_and_changed_default_are_observable() {
    use fcmp_disasm_verify::{decode, verify};
    let dir = std::env::temp_dir().join(format!("fcmp-table-llvm-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    for isa in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let at = Placement {
            text: BASE,
            rodata: BASE + CODE as u64,
        };
        let wasm = wasm(&[3, 0, 3, 0, 4, 2, 3, 1], 2);
        let dispatch = assemble(&wasm, isa, at);
        let assembly = if isa == TargetIsa::X86_64Avx2 {
            ".text\n.intel_syntax noprefix\nmov eax,edi\nmov r10d,8\ncmp eax,r10d\ncmovae eax,r10d\nlea r11,[rip+.Ltable]\nmovsxd r10,dword ptr [r11+rax*4]\nadd r11,r10\njmp r11\n.org 4096\n.Ltable:\n.long 0\n"
        } else {
            ".text\nmov w9,#8\ncmp w0,w9\nb.hs .Lbounded\nmov w9,w0\n.Lbounded:\nadr x10,.Ltable\nldrsw x11,[x10,w9,uxtw #2]\nadd x10,x10,x11\nbr x10\n.org 4096\n.Ltable:\n.long 0\n"
        };
        let external = llvm(&dir, isa, assembly);
        assert_eq!(dispatch.text, &external[..dispatch.text.len()]);
        let intent: Vec<_> = decode(isa, &external[..dispatch.text.len()])
            .unwrap()
            .into_iter()
            .map(|d| d.instruction)
            .collect();
        verify(isa, &dispatch.text, &intent).unwrap();
        let mut wrong = dispatch.text.clone();
        // Both altered instructions still decode; the independent typed intent must differ.
        if isa == TargetIsa::X86_64Avx2 {
            wrong[13] ^= 1
        } else {
            wrong[8] ^= 1
        }
        assert!(verify(isa, &wrong, &intent).is_err());
        let mut mutant = dispatch.clone();
        mutant.rodata.copy_within(0..4, 32);
        let body = bodies(&dir, isa, &dispatch);
        let sample = 0xffff_fffe;
        let execute = |d: &Dispatch| {
            if isa == TargetIsa::AArch64Neon {
                machine(&body, d, sample, 100, 20)
            } else {
                #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
                {
                    let n = host::Native::new(&body, &d.rodata, false);
                    let mut buf = vec![0; 65536];
                    let mut state = [100, 0];
                    let status = n.call(sample, &mut buf, &mut state);
                    (status, state, fnv1a64(&buf))
                }
                #[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
                {
                    unreachable!()
                }
            }
        };
        if cfg!(all(target_arch = "x86_64", target_os = "linux")) || isa == TargetIsa::AArch64Neon {
            let valid = execute(&dispatch);
            let changed = execute(&mutant);
            assert_ne!(valid.1[1], changed.1[1]);
            assert_ne!(valid.2, changed.2);
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn checked_layout_and_validation_boundaries() {
    use fcmp_br_table_cg::{compile, encode, sizes};
    let isa = TargetIsa::X86_64Avx2;
    let at = Placement {
        text: 1 << 34,
        rodata: (1 << 34) + 4096,
    };
    let low = at.rodata - (1 << 31);
    let high = at.rodata + i32::MAX as u64;
    let d = encode(isa, at, &[low, high, low], high).unwrap();
    assert_eq!(
        d.rodata
            .chunks_exact(4)
            .map(|s| i32::from_le_bytes(s.try_into().unwrap()))
            .collect::<Vec<_>>(),
        [i32::MIN, i32::MAX, i32::MIN, i32::MAX]
    );
    for bad in [low - 1, high + 1, at.rodata, at.text + 1] {
        assert!(encode(isa, at, &[], bad).is_err());
    }
    assert_eq!(encode(isa, at, &[], low).unwrap().rodata.len(), 4);
    assert!(sizes(isa, usize::MAX).is_err());
    assert!(encode(
        isa,
        Placement {
            text: u64::MAX - 3,
            ..at
        },
        &[],
        0
    )
    .is_err());
    assert!(encode(
        isa,
        Placement {
            rodata: at.text + 4,
            ..at
        },
        &[],
        0
    )
    .is_err());
    assert!(encode(
        isa,
        Placement {
            rodata: at.rodata + 1,
            ..at
        },
        &[],
        0
    )
    .is_err());
    let arm = TargetIsa::AArch64Neon;
    for disp in [-1048576i64, 1048572, -1048580, 1048576] {
        let rodata = (at.text + 16).checked_add_signed(disp).unwrap();
        assert_eq!(
            encode(
                arm,
                Placement {
                    text: at.text,
                    rodata
                },
                &[],
                at.text + 128
            )
            .is_ok(),
            (-1048576..1048576).contains(&disp)
        );
    }
    assert!(encode(arm, at, &[], at.text + 101).is_err());
    let large = vec![at.text + 128; 65536];
    let d = encode(arm, at, &large, at.text + 128).unwrap();
    assert_eq!(d.text.len(), sizes(arm, 65536).unwrap().0);
    for malformed in [wasm(&[0, 6], 0), wasm(&[0], 6), {
        let mut v = wasm(&[], 1);
        v[13] = 0x7e;
        v
    }] {
        assert!(compile(
            &malformed,
            isa,
            |_, _, _, _| panic!("invalid input reached layout"),
            |_, _, _| panic!()
        )
        .is_err());
    }
    let v = wasm(&[2, 2, 1], 0);
    for n in 0..v.len() {
        let result = compile(
            &v[..n],
            isa,
            |_, _, _, _| Ok(at),
            |_, _, _| Ok(at.text + 256),
        );
        // A complete section prefix can be a valid module with no functions.
        if let Ok(sites) = result {
            assert!(sites.is_empty())
        }
    }
}

#[test]
fn cross_site_section_and_destination_conflicts() {
    use fcmp_br_table_cg::{compile,BlockId,MachFunc};
    let v = wasm(&[0, 1, 2], 1);
    // Duplicate this defined function; preserve type, memory and exports.
    let mut two = v[..8].to_vec();
    let mut at = 8;
    while at < v.len() {
        let id = v[at];
        at += 1;
        let mut len = 0usize;
        let mut shift = 0;
        loop {
            let b = v[at];
            at += 1;
            len |= usize::from(b & 127) << shift;
            if b < 128 {
                break;
            }
            shift += 7;
        }
        let mut content = v[at..at + len].to_vec();
        at += len;
        if id == 3 || id == 10 {
            let entry = content[1..].to_vec();
            content[0] = 2;
            content.extend(entry);
        }
        two.push(id);
        leb(content.len() as u32, &mut two);
        two.extend(content);
    }
    let isa = TargetIsa::X86_64Avx2;
    let loc = |f: &MachFunc, _: BlockId, _: fcmp_br_table_cg::VReg, _: usize| {
        let addr = BASE + u64::from(f.function_index()) * 8192;
        Ok(Placement {
            text: addr,
            rodata: addr + 4096,
        })
    };
    let good = compile(&two, isa, loc, |f, _, e| {
        Ok(BASE + u64::from(f.function_index()) * 8192 + (1 + case_for(f, e) as u64) * SLOT as u64)
    })
    .unwrap();
    assert_eq!(good.len(), 2);
    assert!(compile(
        &two,
        isa,
        |_, _, _, _| Ok(Placement {
            text: BASE,
            rodata: BASE + 4096
        }),
        |_, _, _| Ok(BASE + 256)
    )
    .is_err());
    assert!(compile(&two, isa, loc, |_, _, _| Ok(BASE + 8192 + 4096)).is_err());
}
