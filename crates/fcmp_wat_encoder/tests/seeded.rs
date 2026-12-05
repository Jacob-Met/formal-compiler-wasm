use fcmp_abi::SplitMix64;
use fcmp_wat_encoder::{assemble, WasmModuleBuilder};
mod common;
use common::run;

#[test]
fn seeded_stack_programs_match_independent_output_across_function_index_128() {
    let mut rng = SplitMix64::new(0x41424344);
    let mut wat = String::from("(module ");
    let mut expected = Vec::new();
    for index in 0..141 {
        let mut value = rng.next_u64() as i32;
        wat.push_str(&format!(
            "(func $f{index} (export \"v{index}\") (result i32) i32.const {value} "
        ));
        for _ in 0..5 {
            let x = rng.next_u64() as i32;
            let op = match rng.next_u64() % 4 {
                0 => {
                    value = value.wrapping_add(x);
                    "i32.add"
                }
                1 => {
                    value = value.wrapping_sub(x);
                    "i32.sub"
                }
                2 => {
                    value = value.wrapping_mul(x);
                    "i32.mul"
                }
                _ => {
                    value ^= x;
                    "i32.xor"
                }
            };
            wat.push_str(&format!("i32.const {x} {op} "));
        }
        wat.push(')');
        expected.push(value);
    }
    wat.push_str("(func (export \"last\") (result i32) call $f140))");
    expected.push(expected[140]);
    let bytes = assemble(&wat).unwrap();
    let reference = run("wat2wasm", &["--output=-", "-"], wat.as_bytes());
    assert!(reference.status.success());
    assert!(bytes == reference.stdout);
    assert_eq!(
        WasmModuleBuilder::decode(&bytes).unwrap().encode().unwrap(),
        bytes
    );
    let script="const e=new WebAssembly.Instance(new WebAssembly.Module(require('fs').readFileSync(0))).exports;console.log([...Array(141).keys()].map(i=>e['v'+i]()).concat(e.last()).join(' '));";
    let r = run("node", &["-e", script], &bytes);
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    let values = String::from_utf8(r.stdout)
        .unwrap()
        .split_whitespace()
        .map(|s| s.parse::<i32>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(values, expected);
}

#[test]
fn signed_leb_terminal_bits_and_maximum_width_follow_wabt() {
    for (ty, imm, opcode, width, good_pos, good_neg, bad_pos, bad_neg) in [
        ("i32", "-2147483648", 0x41, 5, 0x07, 0x78, 0x08, 0x77),
        (
            "i64",
            "-9223372036854775808",
            0x42,
            10,
            0x00,
            0x7f,
            0x01,
            0x7e,
        ),
    ] {
        let bytes = assemble(&format!("(module (func (result {ty}) {ty}.const {imm}))")).unwrap();
        let end = bytes.len() - 2;
        assert_eq!(bytes[end - width], opcode);
        for (terminal, valid) in [
            (good_pos, true),
            (good_neg, true),
            (bad_pos, false),
            (bad_neg, false),
            (0x80, false),
        ] {
            let mut changed = bytes.clone();
            changed[end] = terminal;
            assert_eq!(
                WasmModuleBuilder::decode(&changed).is_ok(),
                valid,
                "{ty} {terminal}"
            );
            assert_eq!(
                run("wasm-validate", &["-"], &changed).status.success(),
                valid
            );
        }
    }
}
