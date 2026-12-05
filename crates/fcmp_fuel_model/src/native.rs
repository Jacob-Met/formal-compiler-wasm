use super::{indexed, invalid, Charge, CompileError, FuelPlan, ValType};

/// Append the two mutable globals, in order, after the module's original
/// globals: i64 remaining fuel and i32 exhaustion flag. Share them across
/// instrumented functions. The embedder initializes the budget and clears the
/// flag at invocation. A flagged unreachable is reported as FuelExhausted.
/// Append extra_locals to this function's original local declarations.
#[derive(Debug, Clone)]
pub struct NativeBody {
    pub expression: Vec<u8>,
    pub extra_locals: Vec<ValType>,
    pub fuel_global: u32,
    pub exhausted_global: u32,
}
fn constant(mut n: u64, b: &mut Vec<u8>) {
    b.push(0x42);
    loop {
        let x = (n & 127) as u8;
        n >>= 7;
        if n == 0 && x & 64 == 0 {
            b.push(x);
            break;
        }
        b.push(x | 128);
    }
}
fn operand(charge: Charge, cost_local: u32, b: &mut Vec<u8>) {
    match charge {
        Charge::Fixed(n) => constant(n, b),
        Charge::BulkBytes => indexed(0x20, cost_local, b),
    }
}
impl FuelPlan {
    /// Lower each validated header to ordinary Wasm integer instructions.
    /// A Wasm native compiler can inline this debit without a host callback.
    pub fn instrument_native(&self) -> Result<NativeBody, CompileError> {
        let dynamic = self.blocks.iter().any(|b| b.charge == Charge::BulkBytes);
        let cost_local = if dynamic {
            self.local_base
                .checked_add(1)
                .ok_or_else(|| invalid("no room for native metering temporaries"))?
        } else {
            0
        };
        let extra_locals = if dynamic {
            vec![ValType::I32, ValType::I64]
        } else {
            vec![]
        };
        let fuel = self.global_base;
        let flag = fuel + 1;
        let mut b = Vec::new();
        for header in &self.blocks {
            if header.charge == Charge::BulkBytes {
                // Keep the length on the guest stack and compute its unsigned price.
                indexed(0x22, self.local_base, &mut b);
                indexed(0x20, self.local_base, &mut b);
                b.extend([0x41, 6, 0x76, 0xad, 0x42, 1, 0x7c]);
                indexed(0x21, cost_local, &mut b);
            }
            indexed(0x23, fuel, &mut b);
            operand(header.charge, cost_local, &mut b);
            b.extend([0x54, 0x04, 0x40]); // i64.lt_u; if []
            constant(0, &mut b);
            indexed(0x24, fuel, &mut b);
            b.extend([0x41, 1]);
            indexed(0x24, flag, &mut b);
            b.extend([0x00, 0x0b]); // unreachable; end
            indexed(0x23, fuel, &mut b);
            operand(header.charge, cost_local, &mut b);
            b.push(0x7d);
            indexed(0x24, fuel, &mut b);
            b.extend_from_slice(&self.bytes[header.bytes.clone()]);
        }
        Ok(NativeBody {
            expression: b,
            extra_locals,
            fuel_global: fuel,
            exhausted_global: flag,
        })
    }
}
