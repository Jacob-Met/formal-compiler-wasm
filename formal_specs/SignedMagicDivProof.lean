import Init
import Init.Data.BitVec.Bitblast
import Init.Data.Int.DivMod.Lemmas

/-! Truncating signed division by immediate powers of two. A positive signed
divisor needs k < w - 1. A word with just its sign bit set denotes MIN. -/
namespace SignedMagicDivProof

def divisor (w k : Nat) : BitVec w := 1#w <<< k
def magic (x : BitVec w) (k : Nat) : BitVec w :=
  (x + (x.sshiftRight (w-1) &&& (divisor w k - 1#w))).sshiftRight k

theorem biased_floor (x d : Int) (hx : x < 0) (hd : 0 < d) :
    (x + (d-1)) / d = x.tdiv d := by
  have hr := Int.emod_add_ediv_mul (-x) d
  have hn := Int.emod_nonneg (-x) (Int.ne_of_gt hd)
  have hb := Int.emod_lt_of_pos (-x) hd
  have hq : x.tdiv d = -((-x) / d) := by
    rw [← Int.tdiv_eq_ediv_of_nonneg (a := -x) (b := d) (by omega), Int.neg_tdiv, Int.neg_neg]
  rw [hq, Int.ediv_eq_iff_of_pos hd, Int.neg_mul]
  omega

theorem divisor_signed (hw : 1 < w) (hk : k < w-1) :
    (divisor w k).toInt = (2:Int)^k := by
  rw [divisor, ← BitVec.twoPow_eq, BitVec.toInt_twoPow]
  simp [show ¬w ≤ k by omega, show k+1 ≠ w by omega]

theorem sign_mask (hw : 1 < w) (x : BitVec w) :
    x.sshiftRight (w-1) = if x.toInt < 0 then BitVec.allOnes w else 0#w := by
  apply BitVec.toInt_inj.mp
  have low := BitVec.le_toInt x
  have high := BitVec.toInt_le (x := x)
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int.natCast_pow, show ((2:Nat):Int) = (2:Int) by decide]
  split
  next h =>
    rw [BitVec.toInt_allOnes, ite_eq_left (by omega)]
    exact Int.ediv_eq_neg_one_of_neg_of_le h (by omega)
  next h =>
    rw [BitVec.toInt_zero]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem mask_signed (hw : 1 < w) (hk : k < w-1) :
    (divisor w k - 1#w).toInt = (2:Int)^k - 1 := by
  have hD := divisor_signed hw hk
  have h1 := BitVec.toInt_one hw
  have pos : 0 < (2:Int)^k := Int.pow_pos (by decide)
  have bound : (2:Int)^k < 2^(w-1) := Int.pow_lt_pow_of_lt (by decide) hk
  rw [BitVec.toInt_sub_of_not_ssubOverflow, hD, h1]
  simp only [BitVec.ssubOverflow, hD, h1, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem magic_positive (hw : 1 < w) (hk : k < w-1) (x : BitVec w) :
    magic x k = x.sdiv (divisor w k) := by
  have hD := divisor_signed hw hk
  have pos : 0 < (2:Int)^k := Int.pow_pos (by decide)
  have bound : (2:Int)^k < 2^(w-1) := Int.pow_lt_pow_of_lt (by decide) hk
  have hm := mask_signed hw hk
  have low := BitVec.le_toInt x
  have notMinus : divisor w k ≠ -1#w := by
    intro h
    rw [h, BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes, ite_eq_left (by omega)] at hD
    omega
  apply BitVec.toInt_inj.mp
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr notMinus), hD, magic,
    BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int.natCast_pow, show ((2:Nat):Int) = (2:Int) by decide, sign_mask hw]
  split
  next hx =>
    rw [BitVec.allOnes_and, BitVec.toInt_add_of_not_saddOverflow, hm, biased_floor _ _ hx pos]
    simp only [BitVec.saddOverflow, hm, Bool.or_eq_true, decide_eq_true_eq]
    omega
  next hx =>
    rw [BitVec.zero_and, BitVec.add_zero]
    exact (Int.tdiv_eq_ediv_of_nonneg (by omega)).symm

theorem magic_negative (hw : 1 < w) (hk : k < w-1) (x : BitVec w) :
    -(magic x k) = x.sdiv (-(divisor w k)) := by
  have hd := divisor_signed hw hk
  have positive : 0 < (2:Int)^k := Int.pow_pos (by decide)
  have lower : 0 < (2:Int)^(w-1) := Int.pow_pos (by decide)
  have notMin : divisor w k ≠ BitVec.intMin w := by
    intro heq
    rw [heq, BitVec.toInt_intMin_of_pos (by omega)] at hd
    omega
  rw [magic_positive hw hk, BitVec.sdiv_neg notMin]

theorem word32 (x : BitVec 32) (k : Nat) (hk : k < 31) :
    (x + (x.sshiftRight 31 &&& ((1#32 <<< k) - 1#32))).sshiftRight k =
    x.sdiv (1#32 <<< k) := magic_positive (by decide) hk x

theorem word64 (x : BitVec 64) (k : Nat) (hk : k < 63) :
    (x + (x.sshiftRight 63 &&& ((1#64 <<< k) - 1#64))).sshiftRight k =
    x.sdiv (1#64 <<< k) := magic_positive (by decide) hk x

theorem overflow_pair (hw : 0 < w) (x y : BitVec w) :
    x.sdivOverflow y = true ↔ x = BitVec.intMin w ∧ y = -1#w := by
  simp [BitVec.sdivOverflow_eq, hw, BitVec.neg_one_eq_allOnes]

theorem overflow32 (x y : BitVec 32) :
    x.sdivOverflow y = true ↔ x = 0x80000000#32 ∧ y = 0xffffffff#32 :=
  overflow_pair (by decide) x y
theorem overflow64 (x y : BitVec 64) :
    x.sdivOverflow y = true ↔ x = 0x8000000000000000#64 ∧ y = 0xffffffffffffffff#64 :=
  overflow_pair (by decide) x y

inductive Outcome (w : Nat) where
  | returned (bits : BitVec w)
  | divideByZero
  | signedOverflow
  deriving DecidableEq, Repr

/-- WebAssembly traps are observable. BitVec.sdiv alone is a total bit operation. -/
def source (x y : BitVec w) : Outcome w :=
  if y = 0 then .divideByZero else if x.sdivOverflow y then .signedOverflow else .returned (x.sdiv y)

/-- k is a compiler hint. Validate the signed constant and range before
selecting shifts; even an incorrect hint can only select general division. -/
def lowered (x y : BitVec w) (k : Nat) : Outcome w :=
  if y = 0 then .divideByZero else if x.sdivOverflow y then .signedOverflow else
    if y = BitVec.intMin w then .returned (if x = BitVec.intMin w then 1#w else 0#w)
    else if k < w-1 ∧ y = divisor w k then .returned (magic x k)
    else if k < w-1 ∧ y = -(divisor w k) then .returned (-(magic x k))
    else .returned (x.sdiv y)

theorem lowering_correct (hw : 1 < w) (x y : BitVec w) (k : Nat) :
    lowered x y k = source x y := by
  unfold lowered source
  split
  next => rfl
  next =>
    split
    next => rfl
    next =>
      split
      next h => rw [h, BitVec.sdiv_intMin]
      next =>
        split
        next h => rw [h.2, magic_positive hw h.1]
        next =>
          split
          next h => rw [h.2, magic_negative hw h.1]
          next => rfl

theorem returned_is_truncation (hw : 1 < w) (x y : BitVec w) (k : Nat) {q : BitVec w}
    (h : lowered x y k = .returned q) : q.toInt = x.toInt.tdiv y.toInt := by
  rw [lowering_correct hw, source] at h
  split at h
  next => contradiction
  next =>
    split at h
    next => contradiction
    next ok =>
      cases h
      apply BitVec.toInt_sdiv_of_ne_or_ne
      by_cases hx : x = BitVec.intMin w
      · right; intro hy
        exact ok ((overflow_pair (by omega) x y).mpr ⟨hx, hy⟩)
      · exact Or.inl hx

inductive Metered (w : Nat) where
  | exhausted
  | finished (result : Outcome w) (remaining : Nat)
  deriving DecidableEq
/-- A constant followed by div_s costs two source instructions. No stack
effects from the constant are observable if the second instruction runs out of fuel. -/
def originalPair (x y : BitVec w) (fuel : Nat) : Metered w :=
  match fuel with
  | 0 => .exhausted
  | n+1 => match n with | 0 => .exhausted | m+1 => .finished (source x y) m

def fusedPair (x y : BitVec w) (k fuel : Nat) : Metered w :=
  if fuel < 2 then .exhausted else .finished (lowered x y k) (fuel-2)

theorem metering_preserved (hw : 1 < w) (x y : BitVec w) (k fuel : Nat) :
    fusedPair x y k fuel = originalPair x y fuel := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ m => simp [fusedPair, originalPair, lowering_correct hw]

theorem rounding_and_signbit_examples :
    magic 0xfffffffd#32 1 = 0xffffffff#32 ∧
    (0xfffffffd#32).sshiftRight 1 = 0xfffffffe#32 ∧
    magic 0x80000000#32 31 = 0xffffffff#32 ∧
    (0x80000000#32).sdiv (1#32 <<< 31) = 1#32 ∧
    source 0x80000000#32 0xffffffff#32 = .signedOverflow ∧
    source 0xffffffffffffffff#64 0#64 = .divideByZero := by decide

end SignedMagicDivProof
