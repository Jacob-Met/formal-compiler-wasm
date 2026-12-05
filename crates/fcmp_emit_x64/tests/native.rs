#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use fcmp_abi::{fnv1a64, ExecutionOutcome, TrapReason};
use fcmp_emit_x64::{encode, Item, Reg, Selected::*};
use std::{env, fs, process::Command};

fn r(n: u8) -> Reg {
    Reg::new(n).unwrap()
}
fn run(cmd: &mut Command) -> String {
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}
#[test]
fn encoded_control_flow_executes_with_real_memory_and_fuel() {
    let (rax, rdx, rsi, rdi, r8) = (r(0), r(2), r(6), r(7), r(8));
    let mut items = vec![
        Item::Inst(Load64 {
            dst: rax,
            base: rdx,
            displacement: 0,
        }),
        Item::Inst(Test64 { lhs: rax, rhs: rax }),
        Item::Jump {
            condition: Some(4),
            target: 2,
        },
        Item::Inst(MovImm64(r8, u64::MAX)),
        Item::Inst(Add64 { dst: rax, src: r8 }),
        Item::Inst(Store64 {
            src: rax,
            base: rdx,
            displacement: 0,
        }),
        Item::Inst(Test64 { lhs: rsi, rhs: rsi }),
        Item::Jump {
            condition: Some(4),
            target: 1,
        },
        Item::Inst(Load64 {
            dst: rax,
            base: rdi,
            displacement: 8,
        }),
        Item::Inst(Add64 { dst: rax, src: rsi }),
        Item::Inst(Store64 {
            src: rax,
            base: rdi,
            displacement: 8,
        }),
    ];
    items.extend((0..128).map(|_| Item::Inst(Nop)));
    items.extend([
        Item::Label(1),
        Item::Inst(MovImm64(rax, 0)),
        Item::Inst(Ret),
        Item::Label(2),
        Item::Inst(MovImm64(rax, 5)),
        Item::Inst(Ret),
    ]);
    let image = encode(&items).unwrap();
    let dir = env::temp_dir().join(format!("fcmp-bin-control-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("code.S"),
        format!(
            ".text\n.globl entry\nentry:\n.byte {}\n.section .note.GNU-stack,\"\",@progbits\n",
            image
                .bytes
                .iter()
                .map(u8::to_string)
                .collect::<Vec<_>>()
                .join(",")
        ),
    )
    .unwrap();
    run(Command::new("cc").current_dir(&dir).args([
        "-shared",
        "-nostdlib",
        "code.S",
        "-o",
        "code.so",
    ]));
    use std::ffi::{c_char, c_void, CString};
    use std::os::unix::ffi::OsStrExt;
    #[link(name = "dl")]
    extern "C" {
        fn dlopen(path: *const c_char, flags: i32) -> *mut c_void;
        fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
        fn dlclose(handle: *mut c_void) -> i32;
    }
    let path = CString::new(dir.join("code.so").as_os_str().as_bytes()).unwrap();
    // The image is linked locally from the selected instructions above, exports
    // this SysV signature, and is kept loaded for the complete call sequence.
    let handle = unsafe { dlopen(path.as_ptr(), 2) };
    assert!(!handle.is_null());
    let symbol = unsafe { dlsym(handle, c"entry".as_ptr()) };
    assert!(!symbol.is_null());
    let entry: unsafe extern "C" fn(*mut u64, u64, *mut u64) -> u32 =
        unsafe { std::mem::transmute(symbol) };
    for i in 0u64..12 {
        let (fuel, inc) = (i / 4, i % 4);
        let mut remaining = fuel;
        let mut data = [65535, u64::MAX - 1];
        let status = unsafe { entry(data.as_mut_ptr(), inc, &mut remaining) };
        let actual = fcmp_isel_x64_alu::decode_outcome(status, remaining, &[], &[]).unwrap();
        let expected = if fuel == 0 {
            ExecutionOutcome::Trapped {
                reason: TrapReason::FuelExhausted,
                remaining_fuel: 0,
            }
        } else {
            ExecutionOutcome::Values {
                results: vec![],
                remaining_fuel: fuel - 1,
            }
        };
        assert_eq!(actual, expected);
        let word = (u64::MAX - 1).wrapping_add(if fuel == 0 { 0 } else { inc });
        let hash = |words: [u64; 2]| {
            fnv1a64(
                &words
                    .into_iter()
                    .flat_map(u64::to_le_bytes)
                    .collect::<Vec<_>>(),
            )
        };
        assert_eq!(hash(data), hash([65535, word]));
    }
    assert_eq!(unsafe { dlclose(handle) }, 0);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn independent_assembler_register_extensions_and_pool_fixups() {
    let mut p = vec![];
    let mut asm = String::from(".intel_syntax noprefix\n.text\n");
    for base in [4, 5, 12, 13] {
        let name = ["rsp", "rbp", "r12", "r13"][match base {
            4 => 0,
            5 => 1,
            12 => 2,
            _ => 3,
        }];
        for d in [-129, -128, 0, 127, 128] {
            p.push(Item::Inst(Load64 {
                dst: r(9),
                base: r(base),
                displacement: d,
            }));
            asm.push_str(&format!("mov r9, [{name}{d:+}]\n"));
        }
    }
    p.extend([
        Item::Inst(Paddd {
            dst: r(10),
            src: r(12),
        }),
        Item::Inst(Vpaddd {
            dst: r(9),
            left: r(3),
            right: r(12),
        }),
        Item::Inst(Andn64 {
            dst: r(9),
            inverted: r(8),
            mask: r(13),
        }),
        Item::LoadConstant {
            dst: r(11),
            value: [0x49; 16],
        },
        Item::LoadConstant {
            dst: r(2),
            value: [0x49; 16],
        },
        Item::Inst(Ret),
    ]);
    asm.push_str("paddd xmm10,xmm12\nvpaddd xmm9,xmm3,xmm12\nandn r9,r8,r13\nmovdqu xmm11,[rip+C]\nmovdqu xmm2,[rip+C]\nret\nC: .fill 16,1,73\n");
    let dir = env::temp_dir().join(format!("fcmp-gas-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("ref.s"), asm).unwrap();
    run(Command::new("as")
        .current_dir(&dir)
        .args(["--64", "ref.s", "-o", "ref.o"]));
    run(Command::new("objcopy").current_dir(&dir).args([
        "-O",
        "binary",
        "--only-section=.text",
        "ref.o",
        "ref.bin",
    ]));
    assert_eq!(
        encode(&p).unwrap().bytes,
        fs::read(dir.join("ref.bin")).unwrap()
    );
    fs::remove_dir_all(dir).unwrap();
}
