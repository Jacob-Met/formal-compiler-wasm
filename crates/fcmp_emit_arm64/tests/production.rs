#[path = "../../fcmp_disasm_verify/tests/support/mod.rs"]
mod assembler;
use fcmp_abi::{fnv1a64, SplitMix64, TargetIsa::AArch64Neon, WasmVal};
use fcmp_disasm_verify::{decode, verify};
use fcmp_emit_arm64::{compile_neon, compile_scalar};
use fcmp_shadow_vm::{Limits, Module, Vm};
#[path = "support/execute.rs"]
mod execute;
fn wasm(params: &[u8], result: u8, expr: &[u8]) -> Vec<u8> {
    let mut v = b"\0asm\x01\0\0\0".to_vec();
    let mut section = |id: u8, s: &[u8]| {
        assert!(s.len() < 128);
        v.extend([id, s.len() as u8]);
        v.extend(s)
    };
    let mut sig = vec![1, 0x60, params.len() as u8];
    sig.extend(params);
    sig.extend([1, result]);
    section(1, &sig);
    section(3, &[1, 0]);
    section(5, &[1, 0, 1]);
    section(
        7,
        &[2, 3, b'r', b'u', b'n', 0, 0, 3, b'm', b'e', b'm', 2, 0],
    );
    let mut body = vec![1, (expr.len() + 2) as u8, 0];
    body.extend(expr);
    body.push(11);
    section(10, &body);
    v
}
#[test]
fn selected_modules_are_encoded_by_pure_rust_and_checked_by_w10d() {
    let ops = [
        13, 14, 0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x82, 0xe8, 0xe9, 0xf4, 0xf5,
    ]
    .into_iter()
    .chain(0x7c..=0x7f)
    .chain(0x9c..=0x9f)
    .chain(0xbc..=0xbf)
    .chain(0xdc..=0xdf)
    .chain(0x6e..=0x73)
    .chain(0x8e..=0x93);
    for op in ops {
        let mut expr = vec![0x20, 0];
        if op != 0x4d && !(0x7c..=0x7f).contains(&op) {
            expr.extend([0x20, 1])
        }
        if op == 0x52 {
            expr.extend([0x20, 0])
        }
        expr.push(0xfd);
        if op < 128 {
            expr.push(op)
        } else {
            expr.extend([op, 1])
        }
        if op == 13 {
            expr.extend([3, 18, 16, 17, 8, 20, 5, 0, 31, 9, 11, 13, 2, 15, 23, 30])
        }
        let m = wasm(&[0x7b, 0x7b], 0x7b, &expr);
        let fun = compile_neon(&m, 0x4020).unwrap().pop().unwrap();
        let llvm = assembler::Assembly::new(AArch64Neon, &fun.abi.assembly).object();
        assert_eq!(fun.image.bytes, llvm, "Wasm SIMD {op:#x}");
        let intent: Vec<_> = decode(AArch64Neon, &llvm)
            .unwrap()
            .into_iter()
            .map(|d| d.instruction)
            .collect();
        verify(AArch64Neon, &fun.image.bytes, &intent).unwrap();
        let mut changed = fun.image.bytes;
        changed[0] ^= 1;
        assert!(verify(AArch64Neon, &changed, &intent).is_err());
    }
    let m = wasm(&[0x7e, 0x7e], 0x7e, &[0x20, 0, 0x20, 1, 0x7c]);
    let bytes = compile_scalar(&m).unwrap().pop().unwrap();
    let ds = decode(AArch64Neon, &bytes).unwrap();
    assert!(ds.iter().any(|d| d.instruction.opcode == "add"));
    assert_eq!(ds.last().unwrap().instruction.opcode, "ret");
    let mut invalid = m.clone();
    let i = invalid.len() - 2;
    invalid[i] = 0x6a;
    assert!(compile_scalar(&invalid).is_err());
    assert!(compile_neon(&invalid, 0).is_err());
    for i in 1..m.len() {
        if Module::compile(&m[..i]).is_err() {
            assert!(compile_scalar(&m[..i]).is_err());
            assert!(compile_neon(&m[..i], 0).is_err())
        }
    }
}
#[test]
fn actual_emitted_store_load_preserves_vm_outcome_and_memory() {
    // Store xor(a,b) at the memory32 address, then reload from the same address.
    let m = wasm(
        &[0x7f, 0x7b, 0x7b],
        0x7b,
        &[
            0x20, 0, 0x20, 1, 0x20, 2, 0xfd, 0x51, 0xfd, 11, 0, 0, 0x20, 0, 0xfd, 0, 0, 0,
        ],
    );
    let f = compile_neon(&m, 0).unwrap().pop().unwrap();
    let llvm = assembler::Assembly::new(AArch64Neon, &f.abi.assembly).object();
    assert_eq!(f.image.bytes, llvm);
    decode(AArch64Neon, &f.image.bytes).unwrap();

    let decoded = decode(AArch64Neon, &f.image.bytes).unwrap();
    let mut rng = SplitMix64::new(0x0a64);
    let mut saw_write = false;
    let mut saw_trap_after_write = false;
    let empty = fnv1a64(&vec![0; 65536]);
    for i in 0..256 {
        let addr = match i % 5 {
            0 => 65520,
            1 => 65521,
            2 => u32::MAX,
            _ => (rng.next_u64() % 65520) as u32,
        };
        let args = [
            WasmVal::I32(addr),
            WasmVal::V128(rng.next_u64().to_le_bytes().repeat(2).try_into().unwrap()),
            WasmVal::V128(rng.next_u64().to_le_bytes().repeat(2).try_into().unwrap()),
        ];
        let fuel = if i % 3 < 2 { i % 12 } else { 80 };
        let (status, left, v, mem) = execute::run(&decoded, &f.abi.frame(&args).unwrap(), fuel);
        let actual = f.abi.outcome(status, left, &[v]).unwrap();
        let mut vm = Vm::new(Limits::default());
        vm.instantiate("app", Module::compile(&m).unwrap(), 100)
            .unwrap();
        assert_eq!(actual, vm.invoke("app", "run", &args, fuel).unwrap());
        let digest = vm.memory_digest("app", "mem").unwrap();
        assert_eq!(fnv1a64(&mem), digest);
        saw_write |= digest != empty;
        saw_trap_after_write |= digest != empty && status != 0;
    }
    assert!(saw_write && saw_trap_after_write);
}
