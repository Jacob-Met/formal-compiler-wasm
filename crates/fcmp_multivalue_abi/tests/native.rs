use fcmp_abi::{ExecutionOutcome, FuncSig, SplitMix64, TargetIsa, ValType as T, WasmVal};
use fcmp_multivalue_abi::{lower_module, Direction, Layout, ResultPlace};
use std::{
    fmt::Write as _,
    fs,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
};
fn run(mut c: Command, stdin: &[u8]) -> Vec<u8> {
    let mut p = c
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut pipe = p.stdin.take().unwrap();
    let bytes = stdin.to_vec();
    let feed = std::thread::spawn(move || pipe.write_all(&bytes));
    let out = p.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{:?}: {}",
        c,
        String::from_utf8_lossy(&out.stderr)
    );
    feed.join().unwrap().unwrap();
    out.stdout
}
fn wat(s: &str) -> Vec<u8> {
    let mut c = Command::new("wat2wasm");
    c.args(["-", "--output=-"]);
    run(c, s.as_bytes())
}
fn name(t: T) -> &'static str {
    match t {
        T::I32 => "i32",
        T::I64 => "i64",
        T::F32 => "f32",
        T::F64 => "f64",
        T::V128 => "v128",
        _ => panic!("test numeric type"),
    }
}
fn binary(results: &[T]) -> Vec<u8> {
    let args = (0..7)
        .map(|_| "i64")
        .chain((0..9).map(|_| "f64"))
        .collect::<Vec<_>>()
        .join(" ");
    let mut body = String::new();
    for (i, &t) in results.iter().enumerate() {
        writeln!(body, "i32.const {} {}.load", 128 + i * 16, name(t)).unwrap()
    }
    wat(&format!("(module (memory 1) (func (param {args}) (result {}) i32.const 16 local.get 6 i64.store i32.const 24 local.get 15 f64.store {body}))",results.iter().map(|&t|name(t)).collect::<Vec<_>>().join(" ")))
}
struct Dir(PathBuf);
impl Dir {
    fn new() -> Self {
        use std::sync::atomic::{AtomicU32, Ordering};
        static N: AtomicU32 = AtomicU32::new(0);
        let p = std::env::temp_dir().join(format!(
            "fcmp-multi-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&p).unwrap();
        Self(p)
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn ref_loc(types: &[T], pointer: bool, arm: bool, stack_bias: usize) -> Vec<String> {
    let (mut g, mut fp, mut off) = (0, 0, 0usize);
    types
        .iter()
        .enumerate()
        .map(|(i, &t)| {
            let integer = matches!(t, T::I32 | T::I64);
            let bank = if integer { &mut g } else { &mut fp };
            let n = *bank;
            *bank += 1;
            if n < 2 && (!pointer || i < 2) {
                if arm {
                    return format!(
                        "{}{n}",
                        match t {
                            T::I32 => "w",
                            T::I64 => "x",
                            T::V128 => "q",
                            T::F32 => "s",
                            _ => "d",
                        }
                    );
                }
                return if integer {
                    match (n, t) {
                        (0, T::I32) => "%eax",
                        (0, _) => "%rax",
                        (1, T::I32) => "%edx",
                        _ => "%rdx",
                    }
                    .into()
                } else {
                    format!("%xmm{n}")
                };
            }
            let width = t.byte_width().max(8);
            off = off.next_multiple_of(width);
            let pos = off;
            off += width;
            if arm {
                format!(
                    "[{}, #{}]",
                    if pointer { "x8" } else { "sp" },
                    pos + if pointer { 0 } else { stack_bias }
                )
            } else if pointer {
                format!("{pos}(%r10)")
            } else {
                format!("{}(%rsp)", pos + stack_bias)
            }
        })
        .collect()
}
fn prefix(t: T) -> (&'static str, &'static str) {
    match t {
        T::I32 => ("movl", "%r11d"),
        T::I64 => ("movq", "%r11"),
        T::F32 => ("movss", "%xmm15"),
        T::F64 => ("movsd", "%xmm15"),
        _ => ("movdqu", "%xmm15"),
    }
}
fn xcopy(s: &mut String, t: T, src: &str, dst: &str) {
    let (op, tmp) = prefix(t);
    if src.contains('(') && dst.contains('(') {
        writeln!(s, "  {op} {src}, {tmp}\n  {op} {tmp}, {dst}").unwrap()
    } else {
        writeln!(s, "  {op} {src}, {dst}").unwrap()
    }
}
// Invoke the locally assembled SysV entry in-process. The two writable buffers
// are independent; the Wasm engine owns the reference memory and fuel.
#[cfg(target_arch = "x86_64")]
fn invoke_shared(path: &std::path::Path, initial: &[u8]) -> Vec<u8> {
    use std::ffi::{c_char, c_int, c_void, CStr, CString};
    #[link(name = "dl")]
    extern "C" {
        fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
        fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
        fn dlerror() -> *const c_char;
        fn dlclose(handle: *mut c_void) -> c_int;
    }
    assert_eq!(initial.len(), 65544);
    let path = CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
    let mut memory = initial.to_owned();
    let mut slots = [0u8; 256];
    // SAFETY: this test has just assembled and linked the fixed two-pointer drive
    // entry. Its generated stores are bounded by the 16 result slots and Wasm
    // page plus fuel word. The handle remains live throughout the native call.
    unsafe {
        let handle = dlopen(path.as_ptr(), 2);
        if handle.is_null() {
            let e = dlerror();
            if e.is_null() {
                panic!("dlopen failed")
            }
            panic!("dlopen: {:?}", CStr::from_ptr(e))
        }
        let sym = dlsym(handle, c"drive".as_ptr());
        assert!(!sym.is_null(), "missing drive entry");
        let call: unsafe extern "C" fn(*mut u8, *mut u8) = std::mem::transmute(sym);
        call(memory.as_mut_ptr(), slots.as_mut_ptr());
        assert_eq!(dlclose(handle), 0);
    }
    memory.extend(slots);
    memory
}
#[cfg(target_arch = "x86_64")]
fn x86(layout: &Layout, pointer_entry: bool, mem: &[u8], corrupt_third: bool) -> Vec<u8> {
    let d = Dir::new();
    let types = &layout.signature().results;
    let mut s = layout
        .assembly(
            if pointer_entry {
                Direction::Callee
            } else {
                Direction::Caller
            },
            "adapt",
            "fixture_body",
        )
        .unwrap();
    if corrupt_third {
        let transfer = "movq %rax, 0(%r10)";
        assert_eq!(s.matches(transfer).count(), 1);
        s = s.replace(transfer, "incq %rax\n  movq %rax, 0(%r10)");
    }
    s.push_str(".text\n.globl drive\ndrive:\n pushq %r12\n pushq %r13\n subq $520,%rsp\n movq %rsi,%r12\n movq %rdi,%r13\n leaq 272(%rsp),%r10\n");
    // 7 integer arguments after the hidden context, then 9 FP arguments.
    s.push_str(" movq $17,0(%rsp)\n movq $4369,8(%rsp)\n movabsq $0x400921fb54442d18,%r11\n movq %r11,16(%rsp)\n call adapt\n leaq 272(%rsp),%r10\n");
    for (i, (&t, p)) in types
        .iter()
        .zip(ref_loc(types, pointer_entry, false, 0))
        .enumerate()
    {
        xcopy(&mut s, t, &p, &format!("{}(%r12)", i * 16))
    }
    s.push_str(" addq $520,%rsp\n popq %r13\n popq %r12\n ret\nfixture_body:\n");
    // Inputs and expected effects are independently specified from the Wasm body.
    s.push_str(
        " movq 16(%rsp),%r11\n movq %r11,16(%rdi)\n movq 24(%rsp),%r11\n movq %r11,24(%rdi)\n",
    );
    writeln!(s, " subq ${},65536(%rdi)", 7 + 2 * types.len()).unwrap();
    if !pointer_entry && types.len() > 2 {
        s.push_str(" testq $15,%r10\n jnz .Lmisaligned\n")
    }
    for (i, (&t, p)) in types
        .iter()
        .zip(ref_loc(types, !pointer_entry, false, 8))
        .enumerate()
    {
        xcopy(&mut s, t, &format!("{}(%rdi)", 128 + i * 16), &p)
    }
    s.push_str(
        " movq $-1,%r10\n ret\n.Lmisaligned:\n ud2\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    fs::write(d.0.join("fixture.S"), s).unwrap();
    let mut cc = Command::new("cc");
    cc.current_dir(&d.0)
        .args(["-shared", "-fPIC", "fixture.S", "-o", "fixture.so"]);
    run(cc, &[]);
    invoke_shared(&d.0.join("fixture.so"), mem)
}
fn bits(t: T, s: &[u8]) -> WasmVal {
    match t {
        T::I32 => WasmVal::I32(u32::from_le_bytes(s[..4].try_into().unwrap())),
        T::F32 => WasmVal::F32Bits(u32::from_le_bytes(s[..4].try_into().unwrap())),
        T::I64 => WasmVal::I64(u64::from_le_bytes(s[..8].try_into().unwrap())),
        T::F64 => WasmVal::F64Bits(u64::from_le_bytes(s[..8].try_into().unwrap())),
        T::V128 => WasmVal::V128(s[..16].try_into().unwrap()),
        _ => panic!(),
    }
}
#[cfg(target_arch = "x86_64")]
#[test]
fn native_one_sided_oracles_match_wasm_outcomes_memory_and_fuel() {
    let mut rng = SplitMix64::new(0xb319bb5);
    for types in [
        vec![T::I64, T::F32],
        vec![T::F64, T::V128, T::I32],
        vec![T::I64, T::I32, T::F64, T::V128, T::F32, T::I32],
        (0..16)
            .map(|i| [T::F32, T::I64, T::V128, T::I32, T::F64][i % 5])
            .collect(),
    ] {
        let wasm = binary(&types);
        let layouts = lower_module(&wasm, TargetIsa::X86_64Avx2).unwrap();
        assert_eq!(layouts.len(), 1);
        let l = &layouts[0];
        assert!(!l.return_sites.is_empty());
        let prog = fcmp_ir_interp::Program::compile(&wasm).unwrap();
        let mut state = prog.instantiate(1000).unwrap().0.unwrap();
        let mut mem = vec![0; 65536];
        for w in mem.chunks_exact_mut(8) {
            w.copy_from_slice(&rng.next_u64().to_le_bytes())
        }
        state.memory.as_mut().unwrap().write(0, 0, &mem).unwrap();
        let mut args = vec![WasmVal::I64(0); 7];
        args[6] = WasmVal::I64(4369);
        args.extend([WasmVal::F64Bits(0); 8]);
        args.push(WasmVal::F64Bits(0x400921fb54442d18));
        let reference = prog.invoke(&mut state, 0, &args, 1000).unwrap();
        let hash = state.memory.unwrap().fnv1a64();
        mem.extend_from_slice(&1000u64.to_le_bytes());
        for pointer in [true, false] {
            let buf = x86(&l.layout, pointer, &mem, false);
            assert_eq!(buf.len(), 65544 + 256);
            let returned = types
                .iter()
                .enumerate()
                .map(|(i, &t)| bits(t, &buf[65544 + 16 * i..]))
                .collect();
            let fuel = u64::from_le_bytes(buf[65536..65544].try_into().unwrap());
            assert_eq!(
                ExecutionOutcome::Values {
                    results: returned,
                    remaining_fuel: fuel
                },
                reference,
                "pointer={pointer}"
            );
            assert_eq!(fcmp_abi::fnv1a64(&buf[..65536]), hash)
        }
    }
}
#[test]
fn rejected_binaries_and_seeded_layouts() {
    let b = binary(&[T::I64, T::F32, T::I32]);
    for i in (0..b.len()).filter(|i| *i != 8) {
        if let Ok(f) = lower_module(&b[..i], TargetIsa::X86_64Avx2) {
            assert!(f.is_empty())
        }
    }
    let mut wrong = b.clone();
    let i = wrong.iter().rposition(|&x| x == 0x28).unwrap();
    wrong[i] = 0x29;
    assert!(lower_module(&wrong, TargetIsa::X86_64Avx2).is_err());
    let mut rng = SplitMix64::new(97);
    for target in [TargetIsa::X86_64Avx2, TargetIsa::AArch64Neon] {
        for n in 2..=16 {
            for _ in 0..12 {
                let v: Vec<_> = (0..n)
                    .map(|_| {
                        [T::I32, T::I64, T::F32, T::F64, T::V128][(rng.next_u64() % 5) as usize]
                    })
                    .collect();
                let l = Layout::new(target, &FuncSig::new(vec![], v.clone())).unwrap();
                let mut next = 0u32;
                for (i, (p, t)) in l.results().iter().zip(&v).enumerate() {
                    if i < 2 {
                        assert!(matches!(p, ResultPlace::LegacyRegister(_)))
                    } else {
                        let width = t.byte_width().max(8) as u32;
                        next = next.next_multiple_of(width);
                        assert_eq!(p, &ResultPlace::ReturnArea(next));
                        next += width
                    }
                }
                assert_eq!(l.return_area_bytes(), next.next_multiple_of(16));
            }
        }
    }
    for n in [0, 1, 17] {
        assert!(Layout::new(
            TargetIsa::X86_64Avx2,
            &FuncSig::new(vec![], vec![T::I32; n])
        )
        .is_err())
    }
}

#[test]
fn aarch64_object_executes_both_one_sided_contracts() {
    use fcmp_arm64_emu::{Image, Machine, TEXT, VM};
    let types = [
        T::F64,
        T::V128,
        T::I64,
        T::I32,
        T::F32,
        T::V128,
        T::I32,
        T::F64,
    ];
    let wasm = binary(&types);
    let l = lower_module(&wasm, TargetIsa::AArch64Neon)
        .unwrap()
        .remove(0)
        .layout;
    let prog = fcmp_ir_interp::Program::compile(&wasm).unwrap();
    let mut st = prog.instantiate(1000).unwrap().0.unwrap();
    let mut bytes = vec![0; 65536];
    let mut rng = SplitMix64::new(0xf00d);
    for chunk in bytes.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes())
    }
    st.memory.as_mut().unwrap().write(0, 0, &bytes).unwrap();
    let mut args = vec![WasmVal::I64(0); 7];
    args[6] = WasmVal::I64(4369);
    args.extend([WasmVal::F64Bits(0); 8]);
    args.push(WasmVal::F64Bits(0x400921fb54442d18));
    let expected = prog.invoke(&mut st, 0, &args, 1000).unwrap();
    let hash = st.memory.unwrap().fnv1a64();
    for ptr_entry in [false, true] {
        let dir = Dir::new();
        let mut s = l
            .assembly(
                if ptr_entry {
                    Direction::Callee
                } else {
                    Direction::Caller
                },
                "entry",
                "fixture",
            )
            .unwrap();
        s.push_str("fixture:\n mov x12,x0\n str x7,[x12,#16]\n ldr x14,[sp]\n str x14,[x12,#24]\n");
        writeln!(s, " sub x15,x15,#{}", 7 + 2 * types.len()).unwrap();
        if !ptr_entry {
            s.push_str(" tst x8,#15\n b.ne fail\n")
        }
        for (i, (&t, loc)) in types
            .iter()
            .zip(ref_loc(&types, !ptr_entry, true, 0))
            .enumerate()
        {
            let scratch = match t {
                T::I32 => "w14",
                T::I64 => "x14",
                T::F32 => "s31",
                T::F64 => "d31",
                _ => "q31",
            };
            let reg = if loc.starts_with('[') { scratch } else { &loc };
            writeln!(s, " ldr {reg},[x12,#{}]", 128 + 16 * i).unwrap();
            if reg == scratch {
                writeln!(s, " str {reg},{loc}").unwrap()
            }
        }
        s.push_str(" mov x8,#0\n ret\nfail:\n brk #1\n");
        fs::write(dir.0.join("test.S"), s).unwrap();
        let mut cc = Command::new("clang");
        cc.current_dir(&dir.0)
            .args(["--target=aarch64-linux-gnu", "-c", "test.S", "-o", "test.o"]);
        run(cc, &[]);
        let mut ld = Command::new("ld.lld");
        ld.current_dir(&dir.0).args([
            "--image-base=0x100000",
            "-Ttext=0x100000",
            "--oformat=binary",
            "test.o",
            "-o",
            "text.bin",
        ]);
        run(ld, &[]);
        let image = Image::raw(TEXT, &fs::read(dir.0.join("text.bin")).unwrap()).unwrap();
        let mut linear = fcmp_interp_mem::LinearMemory::new(1, None).unwrap();
        linear.write(0, 0, &bytes).unwrap();
        let mut m = Machine::new(image, &mut linear, 4096).unwrap();
        m.sp -= 768;
        let sp = m.sp;
        let out = sp + 384;
        m.x[0] = VM;
        m.x[7] = 4369;
        m.x[8] = out;
        m.x[15] = 1000;
        m.write(sp, &0x400921fb54442d18u64.to_le_bytes()).unwrap();
        m.run(5000).unwrap();
        assert_eq!(m.sp, sp);
        assert_eq!(m.linear_hash(), hash);
        let mut values = vec![];
        for (t, loc) in types.iter().zip(ref_loc(&types, ptr_entry, true, 0)) {
            let mut b = [0; 16];
            if loc.starts_with('[') {
                let off = loc
                    .split('#')
                    .nth(1)
                    .unwrap()
                    .trim_end_matches(']')
                    .parse::<u64>()
                    .unwrap();
                m.read(
                    (if ptr_entry { out } else { sp }) + off,
                    &mut b[..t.byte_width()],
                )
                .unwrap()
            } else {
                let n = loc[1..].parse::<usize>().unwrap();
                b = if loc.starts_with('w') || loc.starts_with('x') {
                    m.x[n] as u128
                } else {
                    m.v[n]
                }
                .to_le_bytes()
            }
            values.push(bits(*t, &b));
        }
        assert_eq!(
            ExecutionOutcome::Values {
                results: values,
                remaining_fuel: m.x[15]
            },
            expected
        )
    }
}

#[cfg(target_arch = "x86_64")]
#[test]
fn mutated_third_return_reaches_the_independent_caller() {
    let wasm = binary(&[T::F64, T::F32, T::I64]);
    let layout = lower_module(&wasm, TargetIsa::X86_64Avx2)
        .unwrap()
        .remove(0)
        .layout;
    let mut mem = vec![0; 65544];
    mem[160..168].copy_from_slice(&0xfeed5492u64.to_le_bytes());
    let correct = x86(&layout, true, &mem, false);
    let mutant = x86(&layout, true, &mem, true);
    assert_eq!(&correct[..65544], &mutant[..65544]);
    let at = 65544 + 32;
    assert_eq!(
        u64::from_le_bytes(correct[at..at + 8].try_into().unwrap()),
        0xfeed5492
    );
    assert_eq!(
        u64::from_le_bytes(mutant[at..at + 8].try_into().unwrap()),
        0xfeed5493
    );
}
