use super::*;
impl Machine<'_> {
    pub(super) fn load_store(&mut self, i: u32) -> Result<bool> {
        let t = (i & 31) as usize;
        let n = ((i >> 5) & 31) as usize;
        let base = self.reg(n, true);
        let vec = i & (1 << 26) != 0;
        // Signed imm7 pair transfers. Read/write both elements as one checked region.
        if i & 0x3a000000 == 0x28000000 {
            let opc = i >> 30;
            let bytes = if vec {
                if opc == 3 {
                    return Ok(false);
                }
                4usize << opc
            } else {
                match opc {
                    0 => 4,
                    2 => 8,
                    _ => return Ok(false),
                }
            };
            let mode = (i >> 23) & 3;
            let load = i & (1 << 22) != 0;
            let t2 = ((i >> 10) & 31) as usize;
            if mode == 0 || load && t == t2 || !vec && n != 31 && mode != 2 && (n == t || n == t2) {
                return Ok(false);
            }
            let adj = base.wrapping_add_signed(sx(((i >> 15) & 127) as u64, 7) * bytes as i64);
            let addr = if mode == 1 { base } else { adj };
            let mut data = [0; 32];
            if load {
                self.mem.read(addr, &mut data[..2 * bytes])?;
                for (j, r) in [t, t2].into_iter().enumerate() {
                    let mut a = [0; 16];
                    a[..bytes].copy_from_slice(&data[j * bytes..(j + 1) * bytes]);
                    if vec {
                        self.v[r] = u128::from_le_bytes(a)
                    } else {
                        self.put(r, u128::from_le_bytes(a) as u64, 64, false)
                    }
                }
            } else {
                for (j, r) in [t, t2].into_iter().enumerate() {
                    let v = if vec {
                        self.v[r]
                    } else {
                        self.reg(r, false) as u128
                    };
                    data[j * bytes..(j + 1) * bytes].copy_from_slice(&v.to_le_bytes()[..bytes]);
                }
                self.mem.write(addr, &data[..2 * bytes])?;
            }
            if mode != 2 {
                self.put(n, adj, 64, true);
            }
            return Ok(true);
        }
        if i & 0x3a000000 != 0x38000000 {
            return Ok(false);
        }
        let size = i >> 30;
        let op = (i >> 22) & 3;
        let bytes = if vec && op >= 2 {
            if size != 0 {
                return Ok(false);
            }
            16
        } else {
            1usize << size
        };
        let signed = !vec && op >= 2;
        if signed && (size == 3 || op == 3 && size >= 2) {
            return Ok(false);
        }
        let load = if signed { true } else { op & 1 != 0 };
        let mut writeback = None;
        let addr = if i & (1 << 24) != 0 {
            base.wrapping_add(u64::from((i >> 10) & 4095) * bytes as u64)
        } else if i & (1 << 21) != 0 {
            if (i >> 10) & 3 != 2 {
                return Ok(false);
            }
            let val = self.reg(((i >> 16) & 31) as usize, false);
            let ext = match (i >> 13) & 7 {
                2 => val as u32 as u64,
                3 => val,
                6 => val as i32 as i64 as u64,
                7 => val,
                _ => return Ok(false),
            };
            base.wrapping_add(ext.wrapping_mul(if i & (1 << 12) != 0 { bytes as u64 } else { 1 }))
        } else {
            let mode = (i >> 10) & 3;
            if mode == 2 {
                return Ok(false);
            }
            let adj = base.wrapping_add_signed(sx(((i >> 12) & 511) as u64, 9));
            if mode != 0 {
                if !vec && n == t && n != 31 {
                    return Ok(false);
                }
                writeback = Some(adj);
            }
            if mode == 1 {
                base
            } else {
                adj
            }
        };
        let mut a = [0u8; 16];
        if load {
            self.mem.read(addr, &mut a[..bytes])?;
            let v = u128::from_le_bytes(a);
            if vec {
                self.v[t] = v
            } else if signed {
                self.put(
                    t,
                    sx(v as u64, 8 * bytes as u32) as u64,
                    if op == 2 { 64 } else { 32 },
                    false,
                )
            } else {
                self.put(t, v as u64, 64, false)
            }
        } else {
            let v = if vec {
                self.v[t]
            } else {
                self.reg(t, false) as u128
            };
            self.mem.write(addr, &v.to_le_bytes()[..bytes])?;
        }
        if let Some(val) = writeback {
            self.put(n, val, 64, true);
        }
        Ok(true)
    }
}
