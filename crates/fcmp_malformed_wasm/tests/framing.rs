use fcmp_abi::SplitMix64;
use fcmp_malformed_wasm::{preflight, validate_with, CompileError, Limits};
use std::cell::Cell;

const HEADER: &[u8] = b"\0asm\x01\0\0\0";
fn leb(mut n: usize) -> Vec<u8> {
    let mut v = Vec::new();
    loop {
        let low = (n & 127) as u8;
        n >>= 7;
        v.push(if n == 0 { low } else { low | 128 });
        if n == 0 {
            return v;
        }
    }
}
fn section(dst: &mut Vec<u8>, id: u8, payload: &[u8]) {
    dst.push(id);
    dst.extend(leb(payload.len()));
    dst.extend(payload);
}
fn module(sections: &[(u8, &[u8])]) -> Vec<u8> {
    let mut out = HEADER.to_vec();
    for &(id, p) in sections {
        section(&mut out, id, p);
    }
    out
}
fn code(body: &[u8]) -> Vec<u8> {
    let mut b = vec![1];
    b.extend(leb(body.len()));
    b.extend(body);
    module(&[(1, &[1, 0x60, 0, 0]), (3, &[1, 0]), (10, &b)])
}
fn rejected_before_typing(input: &[u8], limits: Limits) -> CompileError {
    let called = Cell::new(false);
    let result = validate_with(input, limits, |_, _, _| {
        called.set(true);
        Ok(())
    });
    assert!(!called.get());
    result.unwrap_err()
}
#[test]
fn incomplete_sections_stop_before_typing_at_every_byte_boundary() {
    // The intact control is a stack-neutral function with a deterministic
    // sequence of i32.const/drop pairs. Cut only inside its declared code
    // payload: complete prefixes at earlier section boundaries may be valid.
    let mut rng = SplitMix64::new(409);
    let mut body = vec![0];
    for _ in 0..160 {
        body.extend([0x41, (rng.next_u64() % 64) as u8, 0x1a]);
    }
    body.push(0x0b);
    let bytes = code(&body);
    assert_eq!(preflight(&bytes, Limits::default()).unwrap().code_count, 1);
    let body_start = bytes.len() - body.len();
    for end in body_start..bytes.len() {
        assert!(matches!(
            rejected_before_typing(&bytes[..end], Limits::default()),
            CompileError::SectionBoundsMismatch { section_id: 10, .. }
        ));
    }
    assert_eq!(bytes.len() - body_start, 482);
}
#[test]
fn specification_boundaries_have_distinct_errors_and_positive_controls() {
    for i in 0..HEADER.len() {
        let mut b = HEADER.to_vec();
        b[i] ^= 1;
        assert_eq!(
            rejected_before_typing(&b, Limits::default()),
            CompileError::MalformedModuleHeader
        );
    }
    for tail in [
        &[0, 128][..],
        &[0, 128, 128, 128, 128, 16],
        &[0, 128, 128, 128, 128, 128],
    ] {
        let b = [HEADER, tail].concat();
        assert_eq!(
            rejected_before_typing(&b, Limits::default()),
            CompileError::InvalidLeb128Encoding
        );
    }
    // Wasm allows a padded, width-correct u32 LEB; UTF-8 names may contain NUL.
    preflight(
        &[HEADER, &[0, 0x82, 0x80, 0x80, 0x80, 0, 1, 0]].concat(),
        Limits::default(),
    )
    .unwrap();
    let empty = [0];
    let custom = [1, b'x', 0xff];
    for b in [
        module(&[(1, &empty), (0, &custom), (1, &empty)]),
        module(&[(10, &empty), (12, &empty)]),
        module(&[(1, &[1, 0x60, 0xff, 0xff, 0xff, 0xff, 15])]),
        module(&[(0, &[1, 0xff])]),
        module(&[(2, &[1, 1, 0xc0, 0, 0, 0])]),
        module(&[(7, &[1, 1, 0xff, 0, 0])]),
        module(&[(12, &[1]), (11, &empty)]),
        code(&[0, 1]),
        module(&[(3, &[1, 0])]),
        module(&[(1, &[0, 1])]),
    ] {
        rejected_before_typing(&b, Limits::default());
    }
    let b = module(&[
        (0, &custom),
        (9, &empty),
        (0, &custom),
        (12, &empty),
        (10, &empty),
        (11, &empty),
    ]);
    assert_eq!(preflight(&b, Limits::default()).unwrap().section_count, 6);
}
#[test]
fn exact_limits_are_allowed_and_the_next_item_is_rejected() {
    let bytes = code(&[1, 3, 0x7f, 0x0b]);
    let exact = Limits {
        module_bytes: bytes.len(),
        section_bytes: 6,
        sections: 3,
        name_bytes: 0,
        vector_entries: 4,
        locals_per_function: 3,
    };
    assert_eq!(preflight(&bytes, exact).unwrap().code_count, 1);
    for limits in [
        Limits {
            module_bytes: bytes.len() - 1,
            ..exact
        },
        Limits {
            section_bytes: 5,
            ..exact
        },
        Limits {
            sections: 2,
            ..exact
        },
        Limits {
            vector_entries: 3,
            ..exact
        },
        Limits {
            locals_per_function: 2,
            ..exact
        },
    ] {
        rejected_before_typing(&bytes, limits);
    }
    let name = module(&[(0, &[2, 0xc3, 0xa9])]);
    preflight(
        &name,
        Limits {
            name_bytes: 2,
            ..Limits::default()
        },
    )
    .unwrap();
    rejected_before_typing(
        &name,
        Limits {
            name_bytes: 1,
            ..Limits::default()
        },
    );
}
