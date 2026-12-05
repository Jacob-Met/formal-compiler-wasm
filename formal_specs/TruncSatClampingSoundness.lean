import Init.Data.BitVec.Lemmas

namespace TruncSatClampingSoundness

inductive Format | binary32 | binary64 deriving DecidableEq
inductive Target | i32 | u32 | i64 | u64 deriving DecidableEq

def fractionBits : Format → Nat | .binary32 => 23 | .binary64 => 52
def bias : Format → Nat | .binary32 => 127 | .binary64 => 1023
def radix (f : Format) := 2 ^ fractionBits f
def denominator (f : Format) := 1 <<< (bias f + fractionBits f - 1)
def specialExponent (f : Format) := 2 * bias f + 1

def upper : Target → Nat
  | .i32 => 2^31 | .u32 => 2^32 | .i64 => 2^63 | .u64 => 2^64
def lowerMag : Target → Nat
  | .i32 => 2^31 | .u32 => 0 | .i64 => 2^63 | .u64 => 0
def low (t : Target) : Int := -(lowerMag t : Int)
def high (t : Target) : Int := (upper t : Int) - 1

theorem upper_positive (t : Target) : 0 < upper t := by cases t <;> decide
theorem low_nonpos (t : Target) : low t ≤ 0 := by cases t <;> decide
theorem high_nonneg (t : Target) : 0 ≤ high t := by cases t <;> decide

/-- Finite values are exact integer multiples of the least subnormal. Exponent
zero has no hidden bit; exponent one begins at exactly one full significand. -/
def units (r e m : Nat) := match e with
  | 0 => m
  | n+1 => (r + m) * (1 <<< n)
def magnitude (f : Format) (key : Nat) :=
  units (radix f) (key / radix f) (key % radix f)

inductive Value where
  | nan
  | infinity (negative : Bool)
  | finite (negative : Bool) (numerator denominator : Nat)
  deriving DecidableEq

def decodeMagnitude (f : Format) (negative : Bool) (key : Nat) : Value :=
  if key / radix f = specialExponent f then
    if key % radix f = 0 then .infinity negative else .nan
  else .finite negative (magnitude f key) (denominator f)

def decode32 (w : BitVec 32) := decodeMagnitude .binary32 w.msb (w.setWidth 31).toNat
def decode64 (w : BitVec 64) := decodeMagnitude .binary64 w.msb (w.setWidth 63).toNat

def truncated (negative : Bool) (num den : Nat) : Int :=
  if negative then -(num / den : Nat) else (num / den : Nat)

def clamp (t : Target) (z : Int) := max (low t) (min (high t) z)

/-- Same comparison order as fcmp_interp_alu::convert_float: truncate toward
zero, then test lower-inclusive/upper-exclusive. Both nonfinite classes trap. -/
def trapping (t : Target) : Value → Option Int
  | .finite neg num den =>
    let z := truncated neg num den
    if low t ≤ z ∧ z < (upper t : Int) then some z else none
  | _ => none

def saturating (t : Target) : Value → Int
  | .nan => 0
  | .infinity true => low t
  | .infinity false => high t
  | .finite neg num den => clamp t (truncated neg num den)

theorem clamp_bounds (t : Target) (z : Int) : low t ≤ clamp t z ∧ clamp t z ≤ high t := by
  have good := Int.le_trans (low_nonpos t) (high_nonneg t)
  exact ⟨Int.le_max_left _ _, Int.max_le.mpr ⟨good, Int.min_le_left _ _⟩⟩

theorem clamp_fixed (t : Target) (z : Int) (lo : low t ≤ z) (hi : z ≤ high t) :
    clamp t z = z := by
  simp only [clamp, Int.max_def, Int.min_def]; repeat' split <;> omega

theorem saturation_bounds (t : Target) (x : Value) :
    low t ≤ saturating t x ∧ saturating t x ≤ high t := by
  cases x with
  | nan => exact ⟨low_nonpos t, high_nonneg t⟩
  | infinity neg =>
    have good := Int.le_trans (low_nonpos t) (high_nonneg t)
    cases neg with
    | false => exact ⟨good, Int.le_refl _⟩
    | true => exact ⟨Int.le_refl _,good⟩
  | finite neg n d => exact clamp_bounds t _

theorem saturation_idempotent (t : Target) (x : Value) :
    clamp t (saturating t x) = saturating t x :=
  clamp_fixed t _ (saturation_bounds t x).1 (saturation_bounds t x).2

theorem trapping_agrees (t : Target) (x : Value) (z : Int) (h : trapping t x = some z) :
    saturating t x = z := by
  cases x with
  | nan => contradiction
  | infinity n => contradiction
  | finite n a d =>
    unfold trapping at h; dsimp only at h; split at h
    next good =>
      have eq : truncated n a d = z := Option.some.inj h
      subst z
      exact clamp_fixed t _ good.1 (by unfold high; omega)
    next => contradiction

/-- Negative magnitudes below lowerMag+1 still truncate to the minimum.
In particular every input strictly between -1 and 0 converts to unsigned zero. -/
def cutoff (t : Target) (negative : Bool) := if negative then lowerMag t + 1 else upper t

theorem finite_fits_iff (t : Target) (neg : Bool) (num den : Nat) (hd : 0 < den) :
    (low t ≤ truncated neg num den ∧ truncated neg num den < (upper t : Int)) ↔
      num < cutoff t neg * den := by
  have qn := Int.natCast_nonneg (num / den)
  have up : (0:Int) < upper t := Int.ofNat_lt.mpr (upper_positive t)
  cases neg
  case false =>
    change (low t ≤ (↑(num/den) : Int) ∧ (↑(num/den) : Int) < ↑(upper t)) ↔ _
    rw [and_iff_right (Int.le_trans (low_nonpos t) qn), Int.ofNat_lt]
    exact Nat.div_lt_iff_lt_mul hd
  case true =>
    change (-(lowerMag t : Int) ≤ -(↑(num/den) : Int) ∧ -(↑(num/den) : Int) < ↑(upper t)) ↔ _
    have hu : -(↑(num/den) : Int) < ↑(upper t) := by omega
    rw [and_iff_left hu, Int.neg_le_neg_iff, Int.ofNat_le]
    change (num/den ≤ lowerMag t) ↔ num < (lowerMag t+1)*den
    rw [← Nat.lt_succ_iff]; exact Nat.div_lt_iff_lt_mul hd

/-- The least encoded magnitude at or above the mathematical cutoff. Round
the significand upward, so the result also works when lowerMag+1 is not
representable (e.g. negative i64 edges for both source formats). -/
def firstReject (f : Format) (t : Target) (neg : Bool) : Nat :=
  let c := cutoff t neg
  let k := c.log2
  (bias f + k) * radix f + ((c-2^k)*radix f + (2^k-1)) / 2^k

theorem adjacent_cutoffs (f : Format) (t : Target) (neg : Bool) :
    0 < firstReject f t neg ∧
    magnitude f (firstReject f t neg - 1) < cutoff t neg * denominator f ∧
    cutoff t neg * denominator f ≤ magnitude f (firstReject f t neg) := by
  cases f <;> cases t <;> cases neg <;> decide

theorem units_same_exponent (r e a b : Nat) (h : a ≤ b) : units r e a ≤ units r e b := by
  cases e with
  | zero => exact h
  | succ n => exact Nat.mul_le_mul_right _ (Nat.add_le_add_left h r)

theorem units_higher_exponent (r e e' a b : Nat) (h : e < e') (ha : a < r) :
    units r e a ≤ units r e' b := by
  cases e' with
  | zero => omega
  | succ j =>
    cases e with
    | zero =>
      simp only [units, Nat.one_shiftLeft]
      exact Nat.le_trans (Nat.le_trans (Nat.le_of_lt ha) (Nat.le_add_right r b))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))
    | succ i =>
      have hij : i+1 ≤ j := by omega
      simp only [units, Nat.one_shiftLeft]
      calc
        (r+a)*2^i ≤ (r+r)*2^i := Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_of_lt ha) _)
        _ = r * 2^(i+1) := by simp only [Nat.pow_succ, Nat.mul_two, Nat.add_mul, Nat.mul_add]
        _ ≤ (r+b)*2^j := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) hij)

theorem magnitude_mono (f : Format) (a b : Nat) (h : a ≤ b) : magnitude f a ≤ magnitude f b := by
  let r := radix f
  have hr : 0 < r := Nat.pow_pos (by decide : 0 < 2)
  change units r (a/r) (a%r) ≤ units r (b/r) (b%r)
  have hq := Nat.div_le_div_right (c := r) h
  by_cases he : a/r = b/r
  · have ax := Nat.div_add_mod a r
    have bx := Nat.div_add_mod b r
    rw [he] at ax
    rw [he]
    apply units_same_exponent
    omega
  · exact units_higher_exponent _ _ _ _ _ (by omega) (Nat.mod_lt _ hr)

/-- Every finite binary encoding is classified by its raw sign and its ordinal
magnitude key. Monotonicity extends the two checked neighbors to the entire
format, independently of any host float comparison. -/
theorem raw_interval (f : Format) (t : Target) (neg : Bool) (key : Nat) :
    magnitude f key < cutoff t neg * denominator f ↔ key < firstReject f t neg := by
  obtain ⟨_,prev,next⟩ := adjacent_cutoffs f t neg
  constructor
  · intro h
    apply Nat.lt_of_not_le
    intro le
    exact Nat.not_lt_of_ge (Nat.le_trans next (magnitude_mono f _ _ le)) h
  · intro h
    exact Nat.lt_of_le_of_lt (magnitude_mono f _ _ (Nat.le_sub_one_of_lt h)) prev

theorem trapping_raw (f : Format) (t : Target) (neg : Bool) (key : Nat)
    (finite : key / radix f < specialExponent f) :
    trapping t (decodeMagnitude f neg key) =
      if key < firstReject f t neg then some (truncated neg (magnitude f key) (denominator f)) else none := by
  have hd : 0 < denominator f := by rw [denominator, Nat.one_shiftLeft]; exact Nat.pow_pos (by decide : 0 < 2)
  have ok := (finite_fits_iff t neg (magnitude f key) _ hd).trans (raw_interval f t neg key)
  simp only [decodeMagnitude, ite_eq_right (Nat.ne_of_lt finite), trapping, ok]

theorem clamp_low (t : Target) (z : Int) (h : z ≤ low t) : clamp t z = low t := by
  have good := Int.le_trans (low_nonpos t) (high_nonneg t)
  simp only [clamp, Int.min_def, Int.max_def]; repeat' split <;> omega

theorem clamp_high (t : Target) (z : Int) (h : high t ≤ z) : clamp t z = high t := by
  have good := Int.le_trans (low_nonpos t) (high_nonneg t)
  simp only [clamp, Int.min_def, Int.max_def]; repeat' split <;> omega

theorem saturating_raw (f : Format) (t : Target) (neg : Bool) (key : Nat)
    (finite : key / radix f < specialExponent f) :
    saturating t (decodeMagnitude f neg key) =
      if key < firstReject f t neg then truncated neg (magnitude f key) (denominator f)
      else if neg then low t else high t := by
  have hd : 0 < denominator f := by rw [denominator, Nat.one_shiftLeft]; exact Nat.pow_pos (by decide : 0 < 2)
  have ok := (finite_fits_iff t neg (magnitude f key) _ hd).trans (raw_interval f t neg key)
  simp only [decodeMagnitude, ite_eq_right (Nat.ne_of_lt finite), saturating]
  by_cases hv : key < firstReject f t neg
  · rw [ite_eq_left hv]
    obtain ⟨lo,hi⟩ := ok.mpr hv
    exact clamp_fixed t _ lo (by unfold high; omega)
  · rw [ite_eq_right hv]
    have bad := fun x => hv (ok.mp x)
    have lo := low_nonpos t
    have up : (0:Int) < upper t := Int.ofNat_lt.mpr (upper_positive t)
    have hn := Int.natCast_nonneg (magnitude f key / denominator f)
    cases neg with
    | false =>
      apply clamp_high
      have lower := Int.le_trans lo hn
      have upperFail : ¬ (↑(magnitude f key / denominator f) : Int) < ↑(upper t) :=
        fun lt => bad ⟨lower, lt⟩
      have bound := Int.not_lt.mp upperFail
      change (upper t : Int) - 1 ≤ (↑(magnitude f key / denominator f) : Int)
      omega
    | true =>
      apply clamp_low
      have upperOk := Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg hn) up
      have lowerFail : ¬ low t ≤ -(↑(magnitude f key / denominator f) : Int) :=
        fun le => bad ⟨le, upperOk⟩
      exact Int.le_of_lt (Int.lt_of_not_ge lowerFail)

theorem nan_rules (f : Format) (t : Target) (neg : Bool) (key : Nat)
    (ex : key / radix f = specialExponent f) (payload : key % radix f ≠ 0) :
    trapping t (decodeMagnitude f neg key) = none ∧ saturating t (decodeMagnitude f neg key) = 0 := by
  simp [decodeMagnitude, ex, payload, trapping, saturating]

theorem infinity_rules (f : Format) (t : Target) (neg : Bool) (key : Nat)
    (ex : key / radix f = specialExponent f) (payload : key % radix f = 0) :
    trapping t (decodeMagnitude f neg key) = none ∧
      saturating t (decodeMagnitude f neg key) = (if neg then low t else high t) := by
  cases neg <;> simp [decodeMagnitude, ex, payload, trapping, saturating]

theorem zero_and_subnormal (f : Format) (t : Target) (neg : Bool) (key : Nat)
    (sub : key < radix f) :
    trapping t (decodeMagnitude f neg key) = some 0 ∧ saturating t (decodeMagnitude f neg key) = 0 := by
  have h0 := Nat.div_eq_of_lt sub
  have hr := Nat.mod_eq_of_lt sub
  have large : radix f ≤ denominator f := by cases f <;> decide
  have ex : specialExponent f ≠ 0 := by cases f <;> decide
  have mag : magnitude f key = key := by simp [magnitude, h0, hr, units]
  have hz : truncated neg (magnitude f key) (denominator f) = 0 := by
    cases neg <;> simp [truncated, mag, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le sub large)]
  have tr : trapping t (decodeMagnitude f neg key) = some 0 := by
    simp [decodeMagnitude, h0, Ne.symm ex, trapping, hz, low_nonpos, Nat.ne_of_gt (upper_positive t)]
  exact ⟨tr,trapping_agrees _ _ _ tr⟩

/-- A binary32 unit is exactly 2^925 binary64 units. Widening the finite
operand before convert_float preserves its truncation, including subnormals. -/
theorem widened_quotient (num : Nat) :
    (num * (1 <<< 925)) / denominator .binary64 = num / denominator .binary32 := by
  have den : denominator .binary64 = denominator .binary32 * (1 <<< 925) := by decide
  rw [den, Nat.mul_div_mul_right _ _ (by decide : 0 < 1 <<< 925)]

/-- Concrete executable words include the greatest accepted f32 before +2^31,
the exact -2^31-1 f64 cutoff, and -1 with its neighbor toward zero for u64. -/
theorem encoding_landmarks :
    trapping .i32 (decode32 0x4effffff) = some 2147483520 ∧
    trapping .i32 (decode32 0xcf000000) = some (-2147483648) ∧
    trapping .i32 (decode32 0xcf000001) = none ∧
    trapping .i32 (decode32 0x4f000000) = none ∧
    saturating .i32 (decode32 0x4f000000) = 2147483647 ∧
    trapping .i32 (decode64 0xc1e00000001fffff) = some (-2147483648) ∧
    trapping .i32 (decode64 0xc1e0000000200000) = none ∧
    trapping .u64 (decode64 0xbfefffffffffffff) = some 0 ∧
    trapping .u64 (decode64 0xbff0000000000000) = none ∧
    trapping .u64 (decode64 0x43efffffffffffff) = some 18446744073709549568 ∧
    saturating .u64 (decode64 0x43f0000000000000) = 18446744073709551615 := by decide

end TruncSatClampingSoundness
