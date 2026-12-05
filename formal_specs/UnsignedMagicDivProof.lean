import Init

/-! Unsigned reciprocal division, with the multiplication width made explicit.
The reciprocal inequality alone is not sufficient for wrapping 64-bit multiply:
division by seven needs a 33-bit multiplier. The final theorems prove both a
wide implementation and the overflow-free 32-bit add correction. -/
namespace UnsignedMagicDivProof

/-- Exact arithmetic reciprocal theorem. The upper error is bounded by E,
and the input range is N, where the fixed-point denominator is N * E. -/
theorem reciprocal_nat (x N E m d : Nat) (hx : x < N) (hE : 0 < E)
    (hd : 0 < d) (lo : N * E ≤ m * d) (hi : m * d ≤ N * E + E) :
    x * m / (N * E) = x / d := by
  apply Nat.div_eq_of_lt_le
  · calc
      x / d * (N * E) ≤ x / d * (m * d) := Nat.mul_le_mul_left _ lo
      _ = (x / d * d) * m := by ac_rfl
      _ ≤ x * m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x d)
  · have hr : x < (x / d + 1) * d :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (x / d))
    have he : x * E < N * E := Nat.mul_lt_mul_of_pos_right hx hE
    have hc : (x * m) * d < ((x / d + 1) * (N * E)) * d := by
      calc
        (x * m) * d = x * (m * d) := Nat.mul_assoc _ _ _
        _ ≤ x * (N * E + E) := Nat.mul_le_mul_left _ hi
        _ = x * (N * E) + x * E := Nat.mul_add _ _ _
        _ < x * (N * E) + N * E := Nat.add_lt_add_left he _
        _ = (x + 1) * (N * E) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ ((x / d + 1) * d) * (N * E) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)
        _ = ((x / d + 1) * (N * E)) * d := by ac_rfl
    exact (Nat.mul_lt_mul_right hd).mp hc

/-- Granlund-Montgomery's fixed-point condition for all 32-bit inputs. -/
theorem granlund_montgomery_nat (x : BitVec 32) (m d s : Nat)
    (hd : 0 < d) (lo : 2 ^ (32 + s) ≤ m * d)
    (hi : m * d ≤ 2 ^ (32 + s) + 2 ^ s) :
    x.toNat * m / 2 ^ (32 + s) = x.toNat / d := by
  rw [Nat.pow_add] at lo hi ⊢
  exact reciprocal_nat _ _ _ _ _ x.isLt (Nat.two_pow_pos s) hd lo hi

/-- The actual widening, wrapping multiply, logical shift and narrowing. -/
def magic (w : Nat) (x : BitVec 32) (m s : Nat) : BitVec 32 :=
  ((x.zeroExtend w * BitVec.ofNat w m) >>> (32 + s)).setWidth 32

/-- The machine refinement states the missing no-overflow requirement explicitly.
It supports 64-bit multiplication and the 65-bit multiplier needed for seven. -/
theorem magic_correct (w : Nat) (x : BitVec 32) (m d s : Nat)
    (hw : 32 ≤ w) (hm : m < 2 ^ w) (hprod : x.toNat * m < 2 ^ w)
    (hd : 0 < d) (hd32 : d < 2 ^ 32)
    (lo : 2 ^ (32 + s) ≤ m * d)
    (hi : m * d ≤ 2 ^ (32 + s) + 2 ^ s) :
    magic w x m s = x / BitVec.ofNat 32 d := by
  apply BitVec.eq_of_toNat_eq
  have hg := granlund_montgomery_nat x m d s hd lo hi
  have hq : x.toNat / d < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  simp only [magic, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le hw, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hprod, BitVec.toNat_udiv,
    Nat.mod_eq_of_lt hd32]
  rw [hg, Nat.mod_eq_of_lt hq]

/-- A 32-bit multiplier always fits the product in 64 bits. -/
theorem magic64_correct (x : BitVec 32) (m d s : Nat)
    (hm : m < 2 ^ 32) (hd : 0 < d) (hd32 : d < 2 ^ 32)
    (lo : 2 ^ (32 + s) ≤ m * d)
    (hi : m * d ≤ 2 ^ (32 + s) + 2 ^ s) :
    magic 64 x m s = x / BitVec.ofNat 32 d := by
  have hmul : x.toNat * m < 2 ^ 64 := by
    have h := Nat.mul_lt_mul_of_lt_of_lt x.isLt hm
    exact h
  exact magic_correct 64 x m d s (by decide)
    (Nat.lt_trans hm (by decide)) hmul hd hd32 lo hi

theorem div3_correct (x : BitVec 32) : magic 64 x 2863311531 1 = x / 3 :=
  magic64_correct x 2863311531 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem div5_correct (x : BitVec 32) : magic 64 x 3435973837 2 = x / 5 :=
  magic64_correct x 3435973837 5 2 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem div10_correct (x : BitVec 32) : magic 64 x 3435973837 3 = x / 10 :=
  magic64_correct x 3435973837 10 3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem div100_correct (x : BitVec 32) : magic 64 x 1374389535 5 = x / 100 :=
  magic64_correct x 1374389535 100 5 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Seven's correct reciprocal needs a 65-bit product. -/
theorem div7_wide_correct (x : BitVec 32) : magic 65 x 4908534053 3 = x / 7 := by
  have hx := x.isLt
  change x.toNat < 4294967296 at hx
  apply magic_correct 65 x 4908534053 7 3 (by decide) (by decide)
  · change x.toNat * 4908534053 < 36893488147419103232
    omega
  all_goals decide

/-- Real 64-bit multiply-high followed by narrowing. -/
def mulhi (x : BitVec 32) (m : Nat) : BitVec 32 :=
  ((x.zeroExtend 64 * BitVec.ofNat 64 m) >>> 32).setWidth 32

theorem mulhi_toNat (x : BitVec 32) (m : Nat) (hm : m < 2 ^ 32) :
    (mulhi x m).toNat = x.toNat * m / 2 ^ 32 := by
  have hm64 : m < 2 ^ 64 := Nat.lt_trans hm (by decide)
  have hp : x.toNat * m < 2 ^ 64 := by
    have h := Nat.mul_lt_mul_of_lt_of_lt x.isLt hm
    exact h
  have hq : x.toNat * m / 2 ^ 32 < 2 ^ 32 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr hp
  simp only [mulhi, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

/-- The reciprocal's low word. -/
def high7 (x : BitVec 32) : BitVec 32 := mulhi x 613566757

/-- The add correction avoids both the 65-bit product and a 33-bit sum. -/
def div7 (x : BitVec 32) : BitVec 32 :=
  (((x - high7 x) >>> 1) + high7 x) >>> 2

theorem high7_toNat (x : BitVec 32) :
    (high7 x).toNat = x.toNat * 613566757 / 4294967296 :=
  mulhi_toNat x 613566757 (by decide)

theorem high7_le (x : BitVec 32) : high7 x ≤ x := by
  apply BitVec.le_def.mpr
  rw [high7_toNat]
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 4294967296)).mpr
  calc
    x.toNat * 613566757 ≤ x.toNat * 4294967296 :=
      Nat.mul_le_mul_left _ (by decide)
    _ < (x.toNat + 1) * 4294967296 :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by decide)

/-- Average without overflowing a word, then divide by four. -/
theorem correction_toNat (x q : BitVec 32) (hle : q ≤ x) :
    ((((x - q) >>> 1) + q) >>> 2).toNat = (x.toNat + q.toNat) / 8 := by
  have hn := BitVec.le_def.mp hle
  have hx := x.isLt
  have hs := BitVec.toNat_sub_of_le hle
  have ha : ((x - q) >>> 1).toNat + q.toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs]
    have hb := Nat.div_le_self (x.toNat - q.toNat) 2
    change (x.toNat - q.toNat) / 2 + q.toNat < 2 ^ 32
    omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add_of_lt ha, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hs]
  change ((x.toNat - q.toNat) / 2 + q.toNat) / 4 = (x.toNat + q.toNat) / 8
  omega

/-- Splitting a reciprocal into its high bit and low word commutes with flooring. -/
theorem quotient_add_high (x c B k : Nat) (hB : 0 < B) :
    (x + x * c / B) / k = x * (B + c) / (B * k) := by
  rw [Nat.add_comm x, ← Nat.add_mul_div_right (x * c) x hB,
    Nat.div_div_eq_div_mul, ← Nat.mul_add, Nat.add_comm c B]

/-- All 2^32 inputs, including UINT32_MAX, using only a 64-bit product. -/
theorem div7_correct (x : BitVec 32) : div7 x = x / 7 := by
  apply BitVec.eq_of_toNat_eq
  have hc := correction_toNat x (high7 x) (high7_le x)
  have hg := granlund_montgomery_nat x 4908534053 7 3
    (by decide) (by decide) (by decide)
  change x.toNat * 4908534053 / 34359738368 = x.toNat / 7 at hg
  change (div7 x).toNat = x.toNat / 7
  unfold div7
  rw [hc, high7_toNat]
  exact (quotient_add_high x.toNat 613566757 4294967296 8 (by decide)).trans hg

/-- The original 64-bit statement is false even when its reciprocal premises hold.
This is a kernel-checked counterexample, not an assumed overflow exclusion. -/
theorem wrapping7_counterexample :
    2 ^ 35 ≤ 4908534053 * 7 ∧ 4908534053 * 7 ≤ 2 ^ 35 + 2 ^ 3 ∧
    magic 64 4294967295 4908534053 3 = 76695844 ∧
    (4294967295 : BitVec 32) / 7 = 613566756 ∧
    magic 64 4294967295 4908534053 3 ≠ (4294967295 : BitVec 32) / 7 := by decide

/-- A single-unit change to each proved multiplier breaks a real dividend. -/
theorem multiplier_mutations_fail :
    magic 64 3 2863311530 1 ≠ (3 : BitVec 32) / 3 ∧
    magic 64 5 3435973836 2 ≠ (5 : BitVec 32) / 5 ∧
    magic 64 10 3435973836 3 ≠ (10 : BitVec 32) / 10 ∧
    magic 64 100 1374389534 5 ≠ (100 : BitVec 32) / 100 ∧
    magic 65 7 4908534052 3 ≠ (7 : BitVec 32) / 7 := by decide

/-- Removing the add correction or changing its low word is observable. -/
theorem add_correction_mutations_fail :
    high7 7 >>> 2 ≠ (7 : BitVec 32) / 7 ∧
    (((7 - mulhi 7 613566756) >>> 1) + mulhi 7 613566756) >>> 2 ≠
      (7 : BitVec 32) / 7 ∧
    magic 64 3 2863311531 2 ≠ (3 : BitVec 32) / 3 := by decide

end UnsignedMagicDivProof
