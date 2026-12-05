#![cfg(target_os = "linux")]
use fcmp_abi::{FuncSig, SplitMix64, ValType, WasmVal};
use fcmp_elf64_writer::*;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        static ID: AtomicUsize = AtomicUsize::new(0);
        let p = std::env::temp_dir().join(format!(
            "fcmp-object-{}-{}",
            std::process::id(),
            ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&p).unwrap();
        Self(p)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn run(dir: &Path, cmd: &str, args: &[&str]) -> String {
    let r = Command::new(cmd)
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(
        r.status.success(),
        "{cmd}: {}",
        String::from_utf8_lossy(&r.stderr)
    );
    String::from_utf8(r.stdout).unwrap()
}
fn link_observer(dir: &Path, object: &str, unwind: bool) {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/native_observer.rs");
    let mut cmd = Command::new("rustc");
    cmd.current_dir(dir)
        .args([
            "--edition=2021",
            "-g",
            "-C",
            "opt-level=1",
            "-C",
            "force-unwind-tables=yes",
            "-C",
        ])
        .arg(format!("link-arg={object}"))
        .args(["-o", "observer"])
        .arg(src);
    if unwind {
        cmd.args(["--cfg", "unwind_probe"]);
    }
    let r = cmd.output().unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
}
fn module(expr: &[u8], memory: bool) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    m.extend([1, 7, 1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f, 3, 2, 1, 0]);
    if memory {
        m.extend([5, 3, 1, 0, 1]);
    }
    let n = expr.len() as u8;
    m.extend([10, n + 4, 1, n + 2, 0]);
    m.extend(expr);
    m.push(11);
    m
}
fn add() -> Vec<u8> {
    module(&[0x20, 0, 0x20, 1, 0x6a], false)
}
fn u16at(b: &[u8], i: usize) -> usize {
    u16::from_le_bytes(b[i..i + 2].try_into().unwrap()) as usize
}
fn u32at(b: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(b[i..i + 4].try_into().unwrap())
}
fn u64at(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap())
}
fn string(b: &[u8], n: usize) -> &str {
    let s = &b[n..];
    std::str::from_utf8(&s[..s.iter().position(|&x| x == 0).unwrap()]).unwrap()
}
fn section<'a>(elf: &'a [u8], wanted: &str) -> (&'a [u8], u64) {
    assert_eq!(&elf[..6], b"\x7fELF\x02\x01");
    let table = u64at(elf, 40) as usize;
    let entsize = u16at(elf, 58);
    let count = u16at(elf, 60);
    let offs = |i: usize| {
        let h = table + i * entsize;
        (h, u64at(elf, h + 24) as usize, u64at(elf, h + 32) as usize)
    };
    let (_, o, l) = offs(u16at(elf, 62));
    let names = &elf[o..o + l];
    for i in 0..count {
        let (h, o, l) = offs(i);
        if string(names, u32at(elf, h) as usize) == wanted {
            let align = u64at(elf, h + 48);
            if align != 0 {
                assert_eq!(o as u64 % align, 0);
            }
            return (&elf[o..o + l], u64at(elf, h + 16));
        }
    }
    panic!("missing {wanted}")
}
fn cfa(pc: u32, reg: u8, offset: u32) -> Unwind {
    Unwind {
        pc,
        op: UnwindOp::Cfa { reg, offset },
    }
}
fn saved(pc: u32, reg: u8, cfa_bytes: i32) -> Unwind {
    Unwind {
        pc,
        op: UnwindOp::Saved { reg, cfa_bytes },
    }
}
fn restore(pc: u32, reg: u8) -> Unwind {
    Unwind {
        pc,
        op: UnwindOp::Restore { reg },
    }
}
fn assemble(dir: &Path, isa: TargetIsa, source: &str) -> Vec<u8> {
    fs::write(dir.join("input.s"), source).unwrap();
    let arch = if isa == TargetIsa::X86_64Avx2 {
        "x86_64-linux-gnu"
    } else {
        "aarch64-linux-gnu"
    };
    run(
        dir,
        "clang",
        &["-target", arch, "-c", "input.s", "-o", "ref.o"],
    );
    fs::read(dir.join("ref.o")).unwrap()
}
fn row(off: u32, kind: Kind, target: Reference, addend: i64) -> Fixup {
    Fixup {
        offset: off,
        kind,
        target,
        addend,
    }
}

#[test]
fn linkers_and_frame_decoders_resolve_both_architectures() {
    for isa in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        let dir = Temp::new();
        let d = &dir.0;
        let arm = isa == TargetIsa::AArch64Neon;
        let asm = if arm {
            r#"
.text
.globl checker
.type checker,%function
checker:
.cfi_startproc
stp x29,x30,[sp,#-16]!
.cfi_def_cfa_offset 16
.cfi_offset 29,-16
.cfi_offset 30,-8
mov x29,sp
.cfi_def_cfa_register 29
adrp x0,reference_constant
bl helper
ldp x29,x30,[sp],#16
.cfi_def_cfa sp,0
.cfi_restore 29
.cfi_restore 30
ret
.cfi_endproc
"#
        } else {
            r#"
.text
.globl checker
.type checker,@function
checker:
.cfi_startproc
pushq %rbp
.cfi_def_cfa_offset 16
.cfi_offset %rbp,-16
movq %rsp,%rbp
.cfi_def_cfa_register %rbp
call helper
movl reference_constant(%rip),%eax
popq %rbp
.cfi_def_cfa %rsp,8
.cfi_restore %rbp
ret
.cfi_endproc
"#
        };
        let refelf = assemble(d, isa, asm);
        let (code, _) = section(&refelf, ".text");
        let (fixups, unwind) = if arm {
            (
                vec![
                    row(8, Kind::PageHi21, Reference::Constant(0), 0),
                    row(12, Kind::Call26, Reference::External("helper".into()), 0),
                ],
                vec![
                    cfa(4, 31, 16),
                    saved(4, 29, -16),
                    saved(4, 30, -8),
                    cfa(8, 29, 16),
                    cfa(20, 31, 0),
                    restore(20, 29),
                    restore(20, 30),
                ],
            )
        } else {
            (
                vec![
                    row(5, Kind::Plt32, Reference::External("helper".into()), -4),
                    row(11, Kind::Pc32, Reference::Constant(0), -4),
                ],
                vec![
                    cfa(1, 7, 16),
                    saved(1, 6, -16),
                    cfa(4, 6, 16),
                    cfa(16, 7, 8),
                    restore(16, 6),
                ],
            )
        };
        let body = Body {
            text: code.to_vec(),
            fixups,
            unwind,
        };
        let build = |body: &Body| {
            emit_module(&add(), isa, &[37, 0, 0, 0, 91, 0, 0, 0], |_| {
                Ok(body.clone())
            })
            .unwrap()
        };
        let object = build(&body);
        assert_eq!(object, build(&body));
        assert_eq!(section(&object, ".text").0, code);
        let ours = section(&object, ".rela.text").0;
        let reference = section(&refelf, ".rela.text").0;
        assert_eq!(ours.len(), reference.len());
        for (a, b) in ours.chunks_exact(24).zip(reference.chunks_exact(24)) {
            assert_eq!(u64at(a, 0), u64at(b, 0));
            assert_eq!(u32at(a, 8), u32at(b, 8));
            assert_eq!(u64at(a, 16), u64at(b, 16));
        }
        fs::write(d.join("game.o"), &object).unwrap();
        let dump = run(d, "readelf", &["-W", "-S", "-s", "-r", "game.o"]);
        assert!(dump.contains("fcmp_fn_0") && dump.contains(".rela.eh_frame"));
        let rows = run(d, "readelf", &["--debug-dump=frames-interp", "game.o"]);
        assert!(rows.contains("FDE") && rows.contains("c-16"));
        let llvm = run(d, "llvm-dwarfdump", &["--eh-frame", "game.o"]);
        assert!(llvm.contains("DW_CFA_def_cfa"));
        if arm {
            assemble(d, isa, ".text\n.global helper\nhelper: ret\n");
            run(
                d,
                "ld.lld",
                &[
                    "--eh-frame-hdr",
                    "-e",
                    "fcmp_fn_0",
                    "game.o",
                    "ref.o",
                    "-o",
                    "game",
                ],
            );
            let image = fs::read(d.join("game")).unwrap();
            let (code, addr) = section(&image, ".text");
            let (_, constant) = section(&image, ".rodata");
            let funct = run(d, "readelf", &["-Ws", "game"]);
            let sym = |n: &str| {
                let l = funct
                    .lines()
                    .find(|l| l.split_whitespace().last() == Some(n))
                    .unwrap();
                u64::from_str_radix(l.split_whitespace().nth(1).unwrap(), 16).unwrap()
            };
            let start = sym("fcmp_fn_0");
            let i = (start - addr) as usize;
            let word = u32at(code, i + 8);
            let imm = (((word >> 5) & 0x7ffff) << 2) | ((word >> 29) & 3);
            let page_delta = ((imm << 11) as i32 >> 11) as i64 * 4096;
            assert_eq!(
                ((start + 8) & !4095) as i64 + page_delta,
                (constant & !4095) as i64
            );
            let call = ((u32at(code, i + 12) << 6) as i32 >> 6) as i64 * 4;
            assert_eq!((start + 12) as i64 + call, sym("helper") as i64);
            assert!(!section(&image, ".eh_frame_hdr").0.is_empty());
        } else if cfg!(target_arch = "x86_64") {
            let verify_stack = |obj: &str, expected: u32| {
                link_observer(d, obj, true);
                let output = run(d, "./observer", &[]);
                assert!(
                    output.contains("fcmp_fn_0") && output.contains("observe_caller"),
                    "{output}"
                );
                assert!(
                    output.lines().any(|l| l == format!("result={expected}")),
                    "{output}"
                );
            };
            verify_stack("game.o", 37);
            let mut altered = body.clone();
            altered.fixups[1].target = Reference::Constant(4);
            fs::write(d.join("altered.o"), build(&altered)).unwrap();
            verify_stack("altered.o", 91);
        }
    }
}

#[test]
fn actual_aarch64_selector_words_and_function_indices_are_preserved() {
    let wasm = module(&[0x20, 0, 0x20, 1, 0x6a], true);
    let selected = fcmp_isel_arm64_alu::compile(&wasm).unwrap();
    let image = emit_arm64_leaves(&wasm).unwrap();
    let words: Vec<_> = section(&image, ".text")
        .0
        .chunks_exact(4)
        .map(|x| u32at(x, 0))
        .collect();
    assert_eq!(words, selected[0].words);
    let tmp = Temp::new();
    fs::write(tmp.0.join("selected.o"), &image).unwrap();
    run(
        &tmp.0,
        "ld.lld",
        &[
            "--eh-frame-hdr",
            "-e",
            "fcmp_fn_0",
            "selected.o",
            "-o",
            "selected",
        ],
    );
    let linked = fcmp_arm64_emu::Image::elf(&fs::read(tmp.0.join("selected")).unwrap()).unwrap();
    let program = fcmp_ir_interp::Program::compile(&wasm).unwrap();
    let mut state = program.instantiate(100).unwrap().0.unwrap();
    let mut rng = SplitMix64::new(111);
    for i in 0..64 {
        let a = rng.next_u64() as u32;
        let b = rng.next_u64() as u32;
        let fuel = if i % 2 == 0 { i % 6 } else { 40 };
        let mut mem = fcmp_interp_mem::LinearMemory::new(1, None).unwrap();
        let mut cpu = fcmp_arm64_emu::Machine::new(linked.clone(), &mut mem, 256).unwrap();
        cpu.x[0] = a.into();
        cpu.x[1] = b.into();
        cpu.x[16] = fuel;
        cpu.run(words.len() as u64 + 1).unwrap();
        let got = match cpu.x[1] {
            0 => fcmp_abi::ExecutionOutcome::Values {
                results: vec![WasmVal::I32(cpu.x[0] as u32)],
                remaining_fuel: cpu.x[16],
            },
            3 => fcmp_abi::ExecutionOutcome::Trapped {
                reason: fcmp_abi::TrapReason::FuelExhausted,
                remaining_fuel: cpu.x[16],
            },
            status => panic!("unexpected status {status}"),
        };
        assert_eq!(
            got,
            program
                .invoke(&mut state, 0, &[WasmVal::I32(a), WasmVal::I32(b)], fuel)
                .unwrap()
        );
        assert_eq!(cpu.linear_hash(), state.memory.as_ref().unwrap().fnv1a64());
    }
}

#[cfg(target_arch = "x86_64")]
#[test]
fn selected_native_function_matches_interpreter_fuel_traps_and_persistent_memory() {
    use fcmp_isel_x64_alu::{decode_outcome, select_module, Features};
    use fcmp_strength_reduce::Context;
    let wasm = module(&[0x20, 0, 0x20, 1, 0x36, 2, 0, 0x20, 0, 0x28, 2, 0], true);
    let ctx = Context {
        types: vec![FuncSig::new(vec![ValType::I32; 2], vec![ValType::I32])],
        functions: vec![0],
        memory_count: 1,
        ..Default::default()
    };
    let asm = select_module(&wasm, &[ctx], Features::default()).unwrap();
    let d = Temp::new();
    let assembled = assemble(&d.0, TargetIsa::X86_64Avx2, &asm);
    let code = section(&assembled, ".text").0;
    assert_eq!(&code[..4], &[0x55, 0x48, 0x89, 0xe5]);
    assert_eq!(&code[code.len() - 2..], &[0xc9, 0xc3]);
    let body = Body {
        text: code.to_vec(),
        fixups: vec![],
        unwind: vec![
            cfa(1, 7, 16),
            saved(1, 6, -16),
            cfa(4, 6, 16),
            cfa(code.len() as u32 - 1, 7, 8),
            restore(code.len() as u32 - 1, 6),
        ],
    };
    let image = emit_module(&wasm, TargetIsa::X86_64Avx2, &[], |_| Ok(body.clone())).unwrap();
    fs::write(d.0.join("native.o"), image).unwrap();
    link_observer(&d.0, "native.o", false);
    let mut rows = Vec::new();
    let mut input = Vec::new();
    for seed in [17, 137] {
        let mut rng = SplitMix64::new(seed);
        for i in 0..64 {
            let addr = match i % 4 {
                0 => 65533,
                1 => 0,
                _ => rng.next_u64() % 65533,
            };
            let val = rng.next_u64() as u32;
            let fuel = if i % 3 == 0 { rng.next_u64() % 6 } else { 50 };
            rows.push((addr, val, fuel));
            for word in [addr, u64::from(val), fuel] {
                input.extend_from_slice(&word.to_le_bytes());
            }
        }
    }
    let mut child = Command::new(d.0.join("observer"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&input).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    let stride = 24 + 65536;
    assert_eq!(out.stdout.len(), stride * rows.len());
    let program = fcmp_ir_interp::Program::compile(&wasm).unwrap();
    let mut state = program.instantiate(100).unwrap().0.unwrap();
    for (raw, (addr, val, fuel)) in out.stdout.chunks_exact(stride).zip(rows) {
        let actual = decode_outcome(
            u64at(raw, 0) as u32,
            u64at(raw, 16),
            &[ValType::I32],
            &[u64at(raw, 8)],
        )
        .unwrap();
        let expected = program
            .invoke(
                &mut state,
                0,
                &[WasmVal::I32(addr as u32), WasmVal::I32(val)],
                fuel,
            )
            .unwrap();
        assert_eq!(actual, expected);
        assert_eq!(
            fcmp_abi::fnv1a64(&raw[24..]),
            state.memory.as_ref().unwrap().fnv1a64()
        );
    }
}

#[test]
fn malformed_inputs_fail_before_output_and_errors_preserve_validation_order() {
    let wasm = add();
    let simple = Body {
        text: vec![0; 16],
        fixups: vec![],
        unwind: vec![],
    };
    let x86 = TargetIsa::X86_64Avx2;
    let mut invalid = vec![vec![], wasm[..5].to_vec(), wasm[..wasm.len() - 1].to_vec()];
    let mut wrong_type = wasm.clone();
    // Change the i32 add operator to i64.add without changing its operands.
    let len = wrong_type.len();
    wrong_type[len - 2] = 0x7c;
    invalid.push(wrong_type);
    let mut oversized = wasm.clone();
    oversized[9] = 127;
    invalid.push(oversized);
    let mut rng = SplitMix64::new(197);
    for _ in 0..64 {
        let mut bad = wasm.clone();
        bad[(rng.next_u64() % 4) as usize] ^= 0x80;
        invalid.push(bad);
    }
    for bad in invalid {
        let mut selected = false;
        assert!(emit_module(&bad, x86, &[], |_| {
            selected = true;
            Ok(simple.clone())
        })
        .is_err());
        assert!(!selected);
    }
    let emit = |target, body: &Body| emit_module(&wasm, target, &[1, 2], |_| Ok(body.clone()));
    let valid = row(0, Kind::Pc32, Reference::Constant(0), -4);
    let mut cases = Vec::new();
    for f in [
        row(u32::MAX, Kind::Pc32, Reference::Constant(0), 0),
        row(13, Kind::Pc32, Reference::Constant(0), 0),
        row(0, Kind::Pc32, Reference::Constant(2), 0),
        row(0, Kind::Pc32, Reference::Constant(1), i64::MAX),
        row(0, Kind::Plt32, Reference::Function(1), 0),
        row(0, Kind::Plt32, Reference::External("bad\0name".into()), 0),
        row(0, Kind::Plt32, Reference::External("fcmp_fn_0".into()), 0),
        row(0, Kind::Call26, Reference::Function(0), 0),
    ] {
        cases.push(Body {
            fixups: vec![f],
            ..simple.clone()
        });
    }
    cases.push(Body {
        fixups: vec![
            valid.clone(),
            row(2, Kind::Pc32, Reference::Constant(0), -4),
        ],
        ..simple.clone()
    });
    for ops in [
        vec![cfa(16, 7, 0)],
        vec![cfa(6, 7, 8), cfa(5, 7, 16)],
        vec![cfa(0, 255, 8)],
        vec![saved(0, 6, -3)],
        vec![saved(0, 6, 8)],
    ] {
        cases.push(Body {
            unwind: ops,
            ..simple.clone()
        });
    }
    cases.push(Body {
        text: vec![],
        ..simple.clone()
    });
    for bad in cases {
        assert!(emit(x86, &bad).is_err());
    }
    let arm = TargetIsa::AArch64Neon;
    for bad in [
        Body {
            text: vec![0; 3],
            ..simple.clone()
        },
        Body {
            fixups: vec![row(0, Kind::Call26, Reference::Function(0), 0)],
            ..simple.clone()
        },
        Body {
            unwind: vec![cfa(3, 31, 0)],
            ..simple.clone()
        },
        Body {
            fixups: vec![valid],
            ..simple.clone()
        },
    ] {
        assert!(emit(arm, &bad).is_err());
    }
    let empty = emit_module(b"\0asm\x01\0\0\0", x86, &[], |_| {
        unreachable!("no functions")
    })
    .unwrap();
    assert!(section(&empty, ".text").0.is_empty());
}

#[test]
fn independent_symbols_and_fdes_survive_function_padding() {
    let wasm = vec![
        0, 97, 115, 109, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 3, 2, 0, 0, 10, 7, 2, 2, 0, 11, 2, 0,
        11,
    ];
    let mut seen = Vec::new();
    let image = emit_module(&wasm, TargetIsa::X86_64Avx2, &[], |f| {
        let id = f.function_index();
        seen.push(id);
        Ok(Body {
            text: vec![0; 5 + id as usize],
            fixups: if id == 0 {
                vec![row(1, Kind::Pc32, Reference::Function(1), -4)]
            } else {
                vec![]
            },
            unwind: vec![],
        })
    })
    .unwrap();
    assert_eq!(seen, [0, 1]);
    let (sym, _) = section(&image, ".symtab");
    let names = section(&image, ".strtab").0;
    let (a, b) = (&sym[4 * 24..5 * 24], &sym[5 * 24..6 * 24]);
    assert_eq!(
        (
            string(names, u32at(a, 0) as usize),
            u64at(a, 8),
            u64at(a, 16)
        ),
        ("fcmp_fn_0", 0, 5)
    );
    assert_eq!(
        (
            string(names, u32at(b, 0) as usize),
            u64at(b, 8),
            u64at(b, 16)
        ),
        ("fcmp_fn_1", 16, 6)
    );
    assert_eq!(u64at(section(&image, ".rela.text").0, 8) >> 32, 5);
    let (eh, _) = section(&image, ".eh_frame");
    let (rel, _) = section(&image, ".rela.eh_frame");
    assert_eq!(rel.len(), 48);
    for (i, r) in rel.chunks_exact(24).enumerate() {
        let field = u64at(r, 0) as usize;
        assert_eq!(u64at(r, 8) >> 32, 4 + i as u64);
        assert_eq!(u32at(eh, field - 4) as usize, field - 4);
        assert_eq!(u32at(eh, field + 4), 5 + i as u32);
    }
}
