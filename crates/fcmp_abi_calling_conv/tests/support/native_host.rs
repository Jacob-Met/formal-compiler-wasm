//! Native SysV caller linked to the actual frame-lowered wrappers emitted by the test.
std::arch::global_asm!(include_str!(env!("FCMP_TEST_CALLS_ASM")));
macro_rules! entry {
    ($name:ident,$result:ty) => {
        extern "C" {
            fn $name(
                context: usize,
                a: u64,
                b: f64,
                c: u64,
                d: f64,
                e: u64,
                f: f64,
                g: u64,
                h: f64,
                i: u64,
                j: f64,
                k: u64,
                l: f64,
                m: u64,
                n: f64,
                o: u64,
                p: f64,
                q: u64,
                r: f64,
                s: u64,
                t: f64,
            ) -> $result;
        }
    };
}
entry!(abi0_i64_1, u64);
entry!(abi0_f64_1, f64);
entry!(abi1_i64_1, u64);
entry!(abi1_f64_1, f64);
fn main() {
    let mut seed = 0x70f9_bc45_445b_d665_u64;
    for _ in 0..64 {
        let ints: [u64; 10] = std::array::from_fn(|_| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            seed
        });
        let vals =
            ints.map(|x| f64::from_bits((x & 0x800f_ffff_ffff_ffff) | 0x4000_0000_0000_0000));
        macro_rules! call {
            ($f:ident) => {{
                // The symbols are compiled from the validated Wasm call frame
                // with this exact signature. The opaque context is never dereferenced.
                unsafe {
                    $f(
                        74565, ints[0], vals[0], ints[1], vals[1], ints[2], vals[2], ints[3],
                        vals[3], ints[4], vals[4], ints[5], vals[5], ints[6], vals[6], ints[7],
                        vals[7], ints[8], vals[8], ints[9], vals[9],
                    )
                }
            }};
        }
        assert_eq!(call!(abi0_i64_1), ints[9]);
        assert_eq!(call!(abi1_i64_1), ints[9]);
        assert_eq!(call!(abi0_f64_1).to_bits(), vals[9].to_bits());
        assert_eq!(call!(abi1_f64_1).to_bits(), vals[9].to_bits());
    }
}
