use fcmp_malformed_wasm::{preflight, validate_with, CompileError, Limits};
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn tool(program: &str, args: &[&str], input: &[u8]) -> Output {
    let mut child = Command::new(program)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("WABT reference tools are required for conformance tests");
    child.stdin.take().unwrap().write_all(input).unwrap();
    child.wait_with_output().unwrap()
}
fn assemble(wat: &str) -> Vec<u8> {
    let out = tool("wat2wasm", &["-", "-o", "/dev/stdout"], wat.as_bytes());
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}
fn reference(input: &[u8]) -> Result<(), CompileError> {
    let out = tool("wasm-validate", &["-"], input);
    if out.status.success() {
        Ok(())
    } else {
        Err(CompileError::TranslationValidationFailure(
            String::from_utf8_lossy(&out.stderr).into_owned(),
        ))
    }
}
#[test]
fn independent_wasm2_modules_reach_the_type_validator() {
    for wat in [
        "(module)",
        "(module (type (func (param externref) (result externref))) (import \"λ\" \"β\" (func (type 0))))",
        "(module (func (export \"pair\") (result i32 i64) i32.const -1 i64.const -1))",
        "(module (global v128 (v128.const i32x4 1 2 3 4)) (func (result i32) v128.const i32x4 0 0 0 0 i32x4.all_true))",
        "(module (table 2 funcref) (func $f) (elem (i32.const 0) $f) (elem declare func $f))",
        "(module (table 2 externref) (elem (table 0) (i32.const 0) externref (ref.null extern)))",
        "(module (memory 1 2) (data $d \"ab\") (func i32.const 0 i32.const 0 i32.const 2 memory.init $d data.drop $d))",
        "(module (func (param i32) (result i32) local.get 0 if (result i32) i32.const 1 else i32.const 2 end))",
    ]{
        let bytes=assemble(wat);
        validate_with(&bytes,Limits::default(),|input,_,_|reference(input)).unwrap();
    }
}
#[test]
fn typed_rejection_propagates_after_structural_success() {
    // Assemble a well-typed return, then change only its declared result.
    // The body still produces an i32. No framing rule can decide its type.
    let mut bytes = assemble("(module (func (result i32) i32.const 7))");
    let index = bytes.iter().position(|&b| b == 0x7f).unwrap();
    bytes[index] = 0x7e;
    assert!(preflight(&bytes, Limits::default()).is_ok());
    let mut calls = 0;
    let e = validate_with(&bytes, Limits::default(), |input, _, _| {
        calls += 1;
        reference(input)
    })
    .unwrap_err();
    assert_eq!(calls, 1);
    assert!(
        matches!(e,CompileError::TranslationValidationFailure(ref s) if s.contains("type mismatch"))
    );
}
#[test]
fn validated_memory_fixture_reproduces_reference_execution_and_content_hash() {
    let bytes = assemble(
        r#"(module
        (memory 1)
        (data (i32.const 16) "wasm")
        (func (export "memory_hash") (result i64)
          (local $i i32) (local $h i64)
          i64.const 0xcbf29ce484222325 local.set $h
          loop $read
            local.get $h local.get $i i32.const 16 i32.add i64.load8_u
            i64.xor i64.const 0x100000001b3 i64.mul local.set $h
            local.get $i i32.const 1 i32.add local.tee $i i32.const 4 i32.lt_u br_if $read
          end local.get $h))"#,
    );
    let typed = validate_with(&bytes, Limits::default(), |input, _, _| {
        reference(input)?;
        Ok(input.to_owned())
    })
    .unwrap();
    let out = tool("wasm-interp", &["-", "--run-all-exports"], &typed);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let line = String::from_utf8(out.stdout).unwrap();
    let value = line
        .trim()
        .strip_prefix("memory_hash() => i64:")
        .unwrap()
        .parse::<u64>()
        .unwrap();
    assert_eq!(value, fcmp_abi::fnv1a64(b"wasm"));
}
