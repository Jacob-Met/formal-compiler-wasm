use fcmp_abi::{SplitMix64, WasmVal};
use fcmp_arm64_emu::*;
use fcmp_interp_mem::LinearMemory;
mod common;
use common::*;
#[test]
fn actual_leaf_words_match_original_values_traps_fuel_and_memory() {
    let mut rng = SplitMix64::new(476);
    for op in [
        "add", "sub", "mul", "and", "or", "xor", "shl", "shr_s", "shr_u", "div_s", "div_u",
        "rem_s", "rem_u", "ctz", "clz", "popcnt",
    ] {
        let unary = matches!(op, "ctz" | "clz" | "popcnt");
        let wasm=wat(&format!("(module (memory (export \"mem\") 1) (func (export \"f\") (param i64 i64) (result i64) local.get 0 {} i64.{op}))",if unary{""}else{"local.get 1"}));
        let mut vm = original(&wasm);
        for (a, b) in [
            (0, 0),
            (i64::MIN as u64, u64::MAX),
            (u64::MAX, 64),
            (17, 3),
            (rng.next_u64(), rng.next_u64()),
        ] {
            for fuel in [0, 1, 2, 3, 4, 52] {
                let args = [WasmVal::I64(a), WasmVal::I64(b)];
                let mut mem = LinearMemory::new(1, Some(1)).unwrap();
                let actual = scalar_leaf(&wasm, 0, &args, fuel, &mut mem).unwrap();
                assert_eq!(
                    actual,
                    vm.invoke("m", "f", &args, fuel).unwrap(),
                    "{op} {a}/{b} fuel={fuel}"
                );
                assert_eq!(mem.fnv1a64(), vm.memory_digest("m", "mem").unwrap());
            }
        }
    }
}
#[test]
fn actual_assembled_neon_matches_original_including_store_before_late_fuel_trap() {
    for (op, arity) in [
        ("i16x8.add_sat_s", 2),
        ("i8x16.sub_sat_u", 2),
        ("i16x8.q15mulr_sat_s", 2),
        ("i16x8.extadd_pairwise_i8x16_s", 1),
        ("i32x4.extmul_high_i16x8_u", 2),
        ("f32x4.min", 2),
        ("f64x2.max", 2),
        ("i8x16.swizzle", 2),
        ("v128.xor", 2),
    ] {
        let wasm=wat(&format!("(module (memory (export \"mem\") 1) (func (export \"f\") (param i32 v128 v128) (result v128) local.get 0 local.get 1 {} {op} v128.store local.get 0 v128.load))",if arity==2{"local.get 2"}else{""}));
        let c = compile_simd(&wasm).unwrap().remove(0);
        let elf = link(&c.assembly, &c.symbol);
        let image = Image::elf(&elf).unwrap();
        for off in [29, 65_520, 65_521, u32::MAX] {
            for fuel in [0, 3, 4, 5, 6, 7, 100] {
                let args = [
                    WasmVal::I32(off),
                    WasmVal::V128(0x7fc0123480000000ff847fff0080001fu128.to_le_bytes()),
                    WasmVal::V128(0xff82840000000000800000017f807f01u128.to_le_bytes()),
                ];
                let mut vm = original(&wasm);
                let expected = vm.invoke("m", "f", &args, fuel).unwrap();
                let mut mem = LinearMemory::new(1, Some(1)).unwrap();
                let actual = simd_leaf(&c, image.clone(), &args, fuel, &mut mem, 3000)
                    .unwrap_or_else(|e| panic!("{op} {e:?}"));
                assert_eq!(actual, expected, "{op} off={off} fuel={fuel}");
                assert_eq!(
                    mem.fnv1a64(),
                    vm.memory_digest("m", "mem").unwrap(),
                    "{op} off={off} fuel={fuel}"
                );
            }
        }
    }
}
#[test]
fn machine_permissions_alignment_recursion_budget_and_mutated_instruction() {
    let elf=link(".text\n.globl leaf\nleaf:\nstp x29,x30,[sp,#-16]!\nbl body\nldp x29,x30,[sp],#16\nret\nbody:\nadd x0,x0,x1\nret\n","leaf");
    for end in 0..64 {
        assert!(Image::elf(&elf[..end]).is_err());
    }
    let mut wrong = elf.clone();
    wrong[18] = 62;
    assert!(Image::elf(&wrong).is_err());
    let mut mem = LinearMemory::new(1, Some(1)).unwrap();
    let mut cpu = Machine::new(Image::elf(&elf).unwrap(), &mut mem, 1024).unwrap();
    let entry = cpu.pc;
    assert!(cpu.write(entry, &[0; 4]).is_err());
    cpu.x[0] = 9;
    cpu.x[1] = 4;
    cpu.run(7).unwrap();
    assert_eq!(cpu.x[0], 13);
    assert_eq!(cpu.sp, STACK + 1024);
    for (first, expected) in [(0x8b010000u32, 13), (0xcb010000u32, 5)] {
        let bytes = [first, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let mut cpu = Machine::new(Image::raw(TEXT, &bytes).unwrap(), &mut mem, 16).unwrap();
        cpu.x[0] = 9;
        cpu.x[1] = 4;
        cpu.run(2).unwrap();
        assert_eq!(cpu.x[0], expected);
    }
    let mut cpu = Machine::new(
        Image::raw(TEXT, &0x14000000u32.to_le_bytes()).unwrap(),
        &mut mem,
        16,
    )
    .unwrap();
    assert!(cpu.run(13).is_err());
    cpu.pc = STACK;
    assert!(cpu.step().is_err());
    cpu.pc = TEXT + 1;
    assert!(cpu.step().is_err());
    assert!(scalar_leaf(b"bad", 0, &[], 1, &mut mem).is_err());
}

#[test]
fn one_bit_mutation_in_real_selected_machine_word_changes_vm_outcome() {
    let wasm=wat("(module (func (export \"f\") (param i32 i32) (result i32) local.get 0 local.get 1 i32.add))");
    let mut code = fcmp_isel_arm64_alu::compile(&wasm).unwrap().remove(0);
    let original = common::original(&wasm)
        .invoke("m", "f", &[WasmVal::I32(12), WasmVal::I32(7)], 20)
        .unwrap();
    let run = |w: &[u32]| {
        let bytes = w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
        let mut mem = LinearMemory::new(0, None).unwrap();
        let mut cpu = Machine::new(Image::raw(TEXT, &bytes).unwrap(), &mut mem, 64).unwrap();
        cpu.x[0] = 12;
        cpu.x[1] = 7;
        cpu.x[16] = 20;
        cpu.run(120).unwrap();
        assert_eq!(cpu.x[1], 0);
        fcmp_abi::ExecutionOutcome::Values {
            results: vec![WasmVal::I32(cpu.x[0] as u32)],
            remaining_fuel: cpu.x[16],
        }
    };
    assert_eq!(run(&code.words), original);
    let sites = code
        .words
        .iter_mut()
        .filter(|w| **w & 0xffe0fc00 == 0x0b000000)
        .collect::<Vec<_>>();
    let [add] = sites
        .try_into()
        .unwrap_or_else(|_| panic!("expected one selected ADD W"));
    *add ^= 1 << 30;
    assert_ne!(run(&code.words), original);
}

#[test]
fn rejects_invalid_wasm_types_and_handles_seeded_malformed_instruction_words() {
    let mut mem = LinearMemory::new(0, None).unwrap();
    let mut wasm =
        wat("(module (func (param i32 i32) (result i32) local.get 0 local.get 1 i32.add))");
    let add = wasm.len() - 2;
    assert_eq!(wasm[add], 0x6a);
    wasm[add] = 0x7c;
    assert!(compile_simd(&wasm).is_err());
    assert!(scalar_leaf(&wasm, 0, &[WasmVal::I32(1), WasmVal::I32(2)], 25, &mut mem).is_err());
    let mut rng = SplitMix64::new(0xaea681);
    for _ in 0..4096 {
        let word = rng.next_u64() as u32;
        let mut cpu =
            Machine::new(Image::raw(TEXT, &word.to_le_bytes()).unwrap(), &mut mem, 16).unwrap();
        for r in &mut cpu.x {
            *r = rng.next_u64();
        }
        let _ = cpu.step();
    }
}
