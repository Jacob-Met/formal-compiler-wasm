use fcmp_module_sections::parse_module;
const HEADER: &[u8] = b"\0asm\x01\0\0\0";
#[test]
fn datacount_precedes_code_even_when_custom_sections_intervene() {
    let mut valid = HEADER.to_vec();
    valid.extend_from_slice(&[12, 1, 0, 0, 1, 0, 10, 1, 0, 11, 1, 0]);
    assert!(parse_module(&valid).is_ok());
    let mut out_of_order = HEADER.to_vec();
    out_of_order.extend_from_slice(&[10, 1, 0, 0, 1, 0, 12, 1, 0]);
    assert!(
        parse_module(&out_of_order).is_err(),
        "a custom section cannot reset standard section order"
    );
}

#[test]
fn section_consumer_must_exhaust_its_borrowed_payload() {
    let bytes = [HEADER, &[1, 2, 0, 42]].concat();
    assert!(matches!(
        parse_module(&bytes),
        Err(fcmp_abi::CompileError::SectionBoundsMismatch {
            section_id: 1,
            remaining: 1
        })
    ));
}
#[test]
fn exported_constant_resolves_the_declared_signature() {
    let mut m = HEADER.to_vec();
    m.extend_from_slice(&[
        1, 5, 1, 0x60, 0, 1, 0x7f, 3, 2, 1, 0, 7, 5, 1, 1, b'f', 0, 0, 10, 6, 1, 4, 0, 0x41, 7,
        0x0b,
    ]);
    let parsed = parse_module(&m).unwrap();
    assert_eq!(parsed.function_types(), [0]);
    assert_eq!(parsed.types()[0].results, [fcmp_abi::ValType::I32]);
    assert_eq!(parsed.exports()[0].index, 0);
}
