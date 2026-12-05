use fcmp_abi::{CompileError, SplitMix64};
use fcmp_leb128::*;

const FORMATS: [(usize, bool); 5] = [(32, false), (32, true), (33, true), (64, false), (64, true)];

fn bounds(width: usize, signed: bool) -> (i128, i128) {
    let limit = 2i128.pow((width - usize::from(signed)) as u32);
    (if signed { -limit } else { 0 }, limit - 1)
}

// Arithmetic oracle interprets a signed final digit in [-64,63]. Its
// admissibility test is an integer range check without terminal-bit masking.
fn oracle(bytes: &[u8], width: usize, signed: bool) -> Option<(i128, usize)> {
    let mut sum = 0i128;
    let mut factor = 1i128;
    let (lo, hi) = bounds(width, signed);
    for (i, &byte) in bytes.iter().take(width.div_ceil(7)).enumerate() {
        let mut digit = i128::from(byte % 128);
        if signed && (64..128).contains(&byte) {
            digit -= 128;
        }
        sum += factor * digit;
        if byte < 128 {
            return (lo..=hi).contains(&sum).then_some((sum, i + 1));
        }
        factor *= 128;
    }
    None
}

fn oracle_encode(mut value: i128, signed: bool) -> Vec<u8> {
    let mut bytes = Vec::new();
    let range = if signed { -64..=63 } else { 0..=127 };
    while !range.contains(&value) {
        bytes.push(value.rem_euclid(128) as u8 + 128);
        value = value.div_euclid(128);
    }
    bytes.push(value.rem_euclid(128) as u8);
    bytes
}

fn read(cursor: &mut Cursor, width: usize, signed: bool) -> Result<i128, CompileError> {
    match (width, signed) {
        (32, false) => cursor.read_u32().map(Into::into),
        (32, true) => cursor.read_i32().map(Into::into),
        (33, true) => cursor.read_s33().map(Into::into),
        (64, false) => cursor.read_u64().map(Into::into),
        (64, true) => cursor.read_i64().map(Into::into),
        _ => unreachable!(),
    }
}

fn write(value: i128, width: usize, signed: bool) -> Encoded {
    match (width, signed) {
        (32, false) => encode_u32(value as u32),
        (32, true) => encode_i32(value as i32),
        (33, true) => encode_s33(value as i64).unwrap(),
        (64, false) => encode_u64(value as u64),
        (64, true) => encode_i64(value as i64),
        _ => unreachable!(),
    }
}

fn check_input(bytes: &[u8], width: usize, signed: bool) {
    let mut cursor = Cursor::new(bytes);
    match oracle(bytes, width, signed) {
        Some((v, n)) => {
            assert_eq!(read(&mut cursor, width, signed), Ok(v));
            assert_eq!(cursor.position(), n);
            assert_eq!(cursor.remaining().as_ptr(), bytes[n..].as_ptr());
        }
        None => {
            assert_eq!(
                read(&mut cursor, width, signed),
                Err(CompileError::InvalidLeb128Encoding)
            );
            assert_eq!(cursor.position(), 0);
        }
    }
}

#[test]
fn terminal_bits_truncation_and_rollback() {
    for (width, signed) in FORMATS {
        let count = width.div_ceil(7);
        for pattern in [0x80, 0xbf, 0xc0, 0xff] {
            let mut bytes = vec![pattern; count - 1];
            for end in 0..count {
                check_input(&bytes[..end], width, signed);
            }
            bytes.extend([0, 0, 0x5c]);
            for last in 0..=255 {
                bytes[count - 1] = last;
                check_input(&bytes, width, signed);
            }
        }
        let mut bad = vec![42];
        bad.extend(vec![0x80; count]);
        bad.push(0);
        let mut cursor = Cursor::new(&bad);
        assert_eq!(read(&mut cursor, width, signed), Ok(42));
        assert_eq!(
            read(&mut cursor, width, signed),
            Err(CompileError::InvalidLeb128Encoding)
        );
        assert_eq!(cursor.remaining(), &bad[1..]);
    }
}

#[test]
fn canonical_encoding_valid_padding_and_extremes() {
    let mut rng = SplitMix64::new(0x0d17_8128);
    for (width, signed) in FORMATS {
        let (lo, hi) = bounds(width, signed);
        let mut values = vec![lo, hi, 0];
        for exponent in 0..=width {
            for delta in [-1, 0, 1] {
                for sign in [-1, 1] {
                    let v = sign * (1i128 << exponent) + delta;
                    if (lo..=hi).contains(&v) {
                        values.push(v);
                    }
                }
            }
        }
        for _ in 0..5000 {
            values.push(lo + i128::from(rng.next_u64()) % (hi - lo + 1));
        }
        for value in values {
            let encoded = write(value, width, signed);
            let mut padded = oracle_encode(value, signed);
            assert_eq!(encoded.as_bytes(), padded);
            loop {
                assert_eq!(read(&mut Cursor::new(&padded), width, signed), Ok(value));
                if padded.len() == width.div_ceil(7) {
                    break;
                }
                *padded.last_mut().unwrap() |= 128;
                padded.push(if value < 0 { 127 } else { 0 });
            }
        }
        for _ in 0..5000 {
            let bytes: Vec<_> = (0..width.div_ceil(7) + 2)
                .map(|_| rng.next_u64() as u8)
                .collect();
            check_input(&bytes, width, signed);
        }
    }
    for value in [i64::MIN, -4294967297, 4294967296, i64::MAX] {
        assert_eq!(encode_s33(value), Err(CompileError::InvalidLeb128Encoding));
    }
}
