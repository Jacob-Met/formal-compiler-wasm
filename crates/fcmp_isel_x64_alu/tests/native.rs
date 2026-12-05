#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use fcmp_abi::{FuncSig, SplitMix64, ValType, WasmVal};
use fcmp_isel_x64_alu::{decode_outcome, select_module, Features};
use fcmp_strength_reduce::{Compiler, Context, Linker};
use std::{
    ffi::{c_char, c_void, CString},
    fs,
    path::PathBuf,
    process::Command,
};
fn leb(mut x: usize) -> Vec<u8> {
    let mut b = vec![];
    loop {
        let v = (x & 127) as u8;
        x >>= 7;
        b.push(v | if x == 0 { 0 } else { 128 });
        if x == 0 {
            return b;
        }
    }
}
fn section(b: &mut Vec<u8>, id: u8, v: Vec<u8>) {
    b.push(id);
    b.extend(leb(v.len()));
    b.extend(v);
}
#[derive(Clone)]
struct Body {
    ty: ValType,
    result: ValType,
    expr: Vec<u8>,
}
fn module(bodies: &[Body]) -> (Vec<u8>, Vec<Context>) {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    let mut ts = leb(bodies.len());
    let mut fs = leb(bodies.len());
    let mut cs = leb(bodies.len());
    let mut sigs = vec![];
    let byte = |t| if t == ValType::I32 { 0x7f } else { 0x7e };
    for (i, b) in bodies.iter().enumerate() {
        let t = byte(b.ty);
        ts.extend([0x60, 2, t, t, 1, byte(b.result)]);
        sigs.push(FuncSig::new(vec![b.ty, b.ty], vec![b.result]));
        fs.extend(leb(i));
        let mut body = vec![0];
        body.extend(&b.expr);
        body.push(0x0b);
        cs.extend(leb(body.len()));
        cs.extend(body);
    }
    section(&mut m, 1, ts);
    section(&mut m, 3, fs);
    section(&mut m, 5, vec![1, 0, 1]);
    section(&mut m, 10, cs);
    let c = Context {
        types: sigs,
        functions: (0..bodies.len() as u32).collect(),
        memory_count: 1,
        ..Default::default()
    };
    (m, vec![c; bodies.len()])
}
#[derive(Clone, Copy)]
struct Row {
    f: usize,
    a: u64,
    b: u64,
    fuel: u64,
}
struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn native(asm: &str, bodies: usize, rows: &[Row]) -> Vec<[u64; 4]> {
    let dir = Scratch(std::env::temp_dir().join(format!(
            "fcmp-native-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        )));
    fs::create_dir(&dir.0).unwrap();
    let a = dir.0.join("target.S");
    fs::write(&a, asm).unwrap();
    let so = dir.0.join("target.so");
    let built = Command::new("cc")
        .args(["-shared", "-nostdlib", "-o"])
        .arg(&so)
        .arg(&a)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let filename = CString::new(so.as_os_str().as_encoded_bytes()).unwrap();
    // The loader owns the mappings until all invocations finish. These are local
    // test products with the same five-argument System V ABI as select_module.
    let handle = unsafe { dlopen(filename.as_ptr(), 2) };
    assert!(!handle.is_null(), "native fixture could not be loaded");
    let image = Image(handle);
    let functions: Vec<Entry> = (0..bodies)
        .map(|i| {
            let name = CString::new(format!("fcmp_fn_{i}")).unwrap();
            let symbol = unsafe { dlsym(image.0, name.as_ptr()) };
            assert!(!symbol.is_null(), "missing selected function {i}");
            // Each test function takes two integer arguments and returns one value.
            unsafe { std::mem::transmute::<*mut c_void, Entry>(symbol) }
        })
        .collect();
    let mut memory = vec![0u8; 65536];
    let mut result = Vec::with_capacity(rows.len());
    for r in rows {
        let args = [r.a, r.b];
        let mut out = 0u64;
        let mut fuel = r.fuel;
        // Every pointer refers to a distinct live slice of the advertised size.
        let status = unsafe {
            functions[r.f](
                args.as_ptr(),
                &mut out,
                memory.as_mut_ptr(),
                memory.len() as u64,
                &mut fuel,
            )
        };
        result.push([u64::from(status), out, fuel, fcmp_abi::fnv1a64(&memory)]);
    }
    result
}
type Entry = unsafe extern "C" fn(*const u64, *mut u64, *mut u8, u64, *mut u64) -> u32;
#[link(name = "dl")]
extern "C" {
    fn dlopen(filename: *const c_char, flags: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> i32;
}
struct Image(*mut c_void);
impl Drop for Image {
    fn drop(&mut self) {
        unsafe {
            dlclose(self.0);
        }
    }
}

fn corpus() -> Vec<Body> {
    let mut all = vec![];
    for (ty, base, shift, and, constop, mask) in [
        (ValType::I32, 0x67u8, 0x74, 0x71, 0x41, 31),
        (ValType::I64, 0x79, 0x86, 0x83, 0x42, 63),
    ] {
        for k in 0..18 {
            let mut expr = vec![0x20, 0];
            if k >= 3 {
                expr.extend([0x20, 1]);
            }
            expr.push(base + k);
            all.push(Body {
                ty,
                result: ty,
                expr,
            });
        }
        all.push(Body {
            ty,
            result: ty,
            expr: vec![0x20, 0, 0x20, 1, constop, mask, and, shift],
        });
        all.push(Body {
            ty,
            result: ty,
            expr: vec![
                0x20,
                0,
                0x20,
                1,
                constop,
                2,
                shift,
                base + 3,
                constop,
                0x79,
                base + 3,
            ],
        });
        for k in 0..11 {
            let mut expr = vec![0x20, 0];
            if k > 0 {
                expr.extend([0x20, 1]);
            }
            expr.push(if ty == ValType::I32 {
                0x45 + k
            } else {
                0x50 + k
            });
            all.push(Body {
                ty,
                result: ValType::I32,
                expr,
            });
        }
    }
    for expr in [
        vec![0x20, 0, 0x20, 1, 0x20, 0, 0x1b],
        vec![0x20, 0, 0x04, 0x7f, 0x20, 1, 0x05, 0x41, 7, 0x0b],
        // Store first; a later divide can trap while preserving the new memory.
        vec![0x41, 4, 0x20, 0, 0x36, 2, 0, 0x20, 0, 0x20, 1, 0x6d],
        // Wrapped i32 address, then unsigned memory offset and width check.
        vec![0x20, 0, 0x20, 1, 0x41, 2, 0x74, 0x6a, 0x28, 2, 3],
        vec![0x20, 0, 0x28, 2, 0xff, 0xff, 0xff, 0xff, 0x0f],
    ] {
        all.push(Body {
            ty: ValType::I32,
            result: ValType::I32,
            expr,
        });
    }
    all
}
#[test]
fn emitted_x64_matches_metered_ssa_and_persistent_memory() {
    let bodies = corpus();
    let (bytes, ctx) = module(&bodies);
    let asm = select_module(&bytes, &ctx, Features::host()).unwrap();
    let fallback = select_module(&bytes, &ctx, Features::default()).unwrap();
    assert!(asm.contains("rcx*4 -7]"));
    assert!(asm.contains("cmovz") && asm.contains("idiv") && asm.contains("shl rax, cl"));
    let masked = asm
        .split("fcmp_fn_18:\n")
        .nth(1)
        .unwrap()
        .split(".size")
        .next()
        .unwrap();
    assert!(!masked.contains("and eax") && masked.contains("shl eax, cl"));
    assert!(fallback.contains("bsf") && fallback.contains("bsr") && !fallback.contains("popcnt "));
    if Features::host().bmi1 {
        assert!(asm.contains("tzcnt "));
    }
    if Features::host().lzcnt {
        assert!(asm.contains("lzcnt "));
    }
    if Features::host().popcnt {
        assert!(asm.contains("popcnt "));
    }
    let mut rows = vec![];
    let mut rng = SplitMix64::new(0xb1ad56);
    for (f, b) in bodies.iter().enumerate() {
        let min = if b.ty == ValType::I32 {
            1u64 << 31
        } else {
            1u64 << 63
        };
        for (a, d) in [
            (0, 0),
            (1, 1),
            (min, u64::MAX),
            (min, 0),
            (u64::MAX - 3, 1),
            (65532, 0),
            (65535, 0),
            (17, 65),
            (3, 33),
            (0x55, 0),
            (rng.next_u64(), rng.next_u64()),
            (rng.next_u64(), rng.next_u64()),
        ] {
            rows.push(Row {
                f,
                a,
                b: d,
                fuel: 100,
            });
        }
        for fuel in 0..9 {
            rows.push(Row {
                f,
                a: min,
                b: u64::MAX,
                fuel,
            });
        }
    }
    let out = native(&asm, bodies.len(), &rows);
    let baseline = native(&fallback, bodies.len(), &rows);
    assert_eq!(out, baseline);
    let c = Compiler::compile(&bytes, &ctx).unwrap();
    let (e, _) = c.executable().unwrap();
    let mut st = e.instantiate(Linker::default(), 100).unwrap().0.unwrap();
    for (r, result) in rows.iter().zip(&out) {
        let b = &bodies[r.f];
        let val = |x| {
            if b.ty == ValType::I32 {
                WasmVal::I32(x as u32)
            } else {
                WasmVal::I64(x)
            }
        };
        let expected = e
            .invoke(&mut st, r.f as u32, &[val(r.a), val(r.b)], r.fuel)
            .unwrap();
        let actual =
            decode_outcome(result[0] as u32, result[2], &[b.result], &[result[1]]).unwrap();
        assert_eq!(
            actual, expected,
            "f={} {:?} input=({:x},{:x}) fuel={}",
            r.f, b.expr, r.a, r.b, r.fuel
        );
        assert_eq!(
            result[3],
            st.memory.as_ref().unwrap().fnv1a64(),
            "memory after function {}",
            r.f
        );
    }
    let mutated = asm.replacen("rcx*4 -7]", "rcx*2 -7]", 1);
    assert_ne!(mutated, asm);
    let row = [Row {
        f: 19,
        a: 5,
        b: 3,
        fuel: 100,
    }];
    assert_ne!(
        native(&mutated, bodies.len(), &row),
        native(&asm, bodies.len(), &row)
    );
    println!("{} native/interpreter rows including traps, source fuel, FNV memory; CPU-feature and baseline paths agree",rows.len());
}
#[test]
fn validates_before_selection() {
    let b = Body {
        ty: ValType::I32,
        result: ValType::I32,
        expr: vec![0x20, 0, 0x20, 1, 0x6a],
    };
    let (m, ctx) = module(&[b]);
    for k in 0..m.len() {
        assert!(select_module(&m[..k], &ctx, Features::default()).is_err());
    }
    let mut wrong = m;
    let idx = wrong.len() - 2;
    wrong[idx] = 0x7c;
    assert!(select_module(&wrong, &ctx, Features::default()).is_err());
}
