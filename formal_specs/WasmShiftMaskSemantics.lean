import Init

namespace WasmShiftMaskSemantics

/-- WebAssembly i32.shl and i64.shl interpret the count modulo the operand width.
A left shift inserts zeroes and discards high bits for every operand bit pattern. -/
def wasm_shl32 (x k : BitVec 32) : BitVec 32 := x <<< (k.toNat % 32)
def wasm_shl64 (x k : BitVec 64) : BitVec 64 := x <<< (k.toNat % 64)

theorem mask_count32 (k : BitVec 32) : (k &&& 31#32).toNat = k.toNat % 32 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod k.toNat 5

theorem mask_count64 (k : BitVec 64) : (k &&& 63#64).toNat = k.toNat % 64 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod k.toNat 6

theorem shl32_mask (x k : BitVec 32) : wasm_shl32 x (k &&& 31#32) = wasm_shl32 x k := by
  simp only [wasm_shl32, mask_count32, Nat.mod_mod]

theorem shl64_mask (x k : BitVec 64) : wasm_shl64 x (k &&& 63#64) = wasm_shl64 x k := by
  simp only [wasm_shl64, mask_count64, Nat.mod_mod]

/-- Word addition can wrap before the fused instruction consumes its count.
Both scalar widths divide their count-word modulus. -/
theorem add_count32 (a b : BitVec 32) :
    (a + b).toNat % 32 = (a.toNat % 32 + b.toNat % 32) % 32 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2^32), Nat.add_mod]

theorem add_count64 (a b : BitVec 64) :
    (a + b).toNat % 64 = (a.toNat % 64 + b.toNat % 64) % 64 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2^64), Nat.add_mod]

/-- At or beyond the width an unmasked shift erases the word, whereas a
modular-count shift of one retains a set bit at position s % w. -/
theorem one_separates {w : Nat} (hw : 0 < w) (s : Nat) (overflow : w ≤ s) :
    (1#w <<< s) ≠ (1#w <<< (s % w)) := by
  intro h
  rw [BitVec.shiftLeft_eq_zero overflow] at h
  have bit := congrArg (fun v : BitVec w => v.getLsbD (s % w)) h
  have bound := Nat.mod_lt s hw
  simp [bound] at bit

theorem fuse_iff {w : Nat} (hw : 0 < w) (s : Nat) :
    (∀ x : BitVec w, x <<< s = x <<< (s % w)) ↔ s < w := by
  constructor
  · intro h
    by_cases hs : s < w
    · exact hs
    · exact False.elim (one_separates hw s (Nat.le_of_not_gt hs) (h (1#w)))
  · intro h x
    rw [Nat.mod_eq_of_lt h]

/-- Exact guards for a rewrite that is valid for every source operand. Sums of
masked counts are natural-number sums, and the fused count is real word addition. -/
theorem shl32_fusion_iff (a b : BitVec 32) :
    (∀ x : BitVec 32, wasm_shl32 (wasm_shl32 x a) b = wasm_shl32 x (a + b)) ↔
    (a &&& 31#32).toNat + (b &&& 31#32).toNat < 32 := by
  simp only [wasm_shl32, ← BitVec.shiftLeft_add, add_count32, mask_count32]
  exact fuse_iff (by decide) _

theorem shl64_fusion_iff (a b : BitVec 64) :
    (∀ x : BitVec 64, wasm_shl64 (wasm_shl64 x a) b = wasm_shl64 x (a + b)) ↔
    (a &&& 63#64).toNat + (b &&& 63#64).toNat < 64 := by
  simp only [wasm_shl64, ← BitVec.shiftLeft_add, add_count64, mask_count64]
  exact fuse_iff (by decide) _

theorem boundary32 (x : BitVec 32) :
    wasm_shl32 x 0 = x ∧ wasm_shl32 x 32 = x ∧ wasm_shl32 x 33 = wasm_shl32 x 1 ∧
    wasm_shl32 0xFFFFFFFF#32 31 = 0x80000000#32 ∧
    wasm_shl32 (wasm_shl32 1 31) 1 ≠ wasm_shl32 1 32 := by
  simp [wasm_shl32, BitVec.shiftLeft_zero] <;> decide

theorem boundary64 (x : BitVec 64) :
    wasm_shl64 x 0 = x ∧ wasm_shl64 x 64 = x ∧ wasm_shl64 x 65 = wasm_shl64 x 1 ∧
    wasm_shl64 0xFFFFFFFFFFFFFFFF#64 63 = 0x8000000000000000#64 ∧
    wasm_shl64 (wasm_shl64 1 63) 1 ≠ wasm_shl64 1 64 := by
  simp [wasm_shl64, BitVec.shiftLeft_zero] <;> decide

end WasmShiftMaskSemantics
