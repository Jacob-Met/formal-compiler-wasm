import Init

/-! Canonical unsigned LEB128 for 32- and 64-bit words. The parser consumes
one item and preserves its suffix, as required in a stream of WASM operands.
An overlong representation of a small integer is rejected explicitly. -/
namespace Leb128
abbrev Byte := BitVec 8
private def byte (x : Nat) : Byte := BitVec.ofNat 8 x
theorem byte_nat (x : Nat) (h : x < 256) : (byte x).toNat = x := by
  change x % 256 = x
  exact Nat.mod_eq_of_lt h

theorem split_word {w : Nat} (x : BitVec w) (hm : (0x7F : BitVec w).toNat = 127) :
    (x &&& 0x7F).toNat + 128 * (x >>> (7 : Nat)).toNat = x.toNat := by
  rw [BitVec.toNat_and, hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change (x.toNat &&& (2^7-1)) + 2^7 * (x.toNat / 2^7) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_add_div]

theorem chunk32 (x : BitVec 32) :
    (x &&& 0x7F).toNat + 128 * (x >>> (7 : Nat)).toNat = x.toNat := split_word x rfl
theorem chunk64 (x : BitVec 64) :
    (x &&& 0x7F).toNat + 128 * (x >>> (7 : Nat)).toNat = x.toNat := split_word x rfl

inductive Fault | truncated | overflow | noncanonical | trailing
  deriving Repr, DecidableEq

def encodeFuel : Nat → Nat → List Byte
  | 0, _ => []
  | n+1, x => if x < 128 then [byte x]
              else byte (128+x%128) :: encodeFuel n (x/128)

def parse : Nat → Nat → List Byte → Except Fault (Nat × List Byte)
  | 0, _, _ => .error .overflow
  | _+1, _, [] => .error .truncated
  | n+1, limit, b::bs =>
      if b.toNat < 128 then
        if b.toNat ≤ limit then .ok (b.toNat, bs) else .error .overflow
      else match parse n (limit/128) bs with
        | .error e => .error e
        | .ok (q,rest) =>
          if q = 0 then .error .noncanonical
          else let x := b.toNat-128 + 128*q
               if x ≤ limit then .ok (x,rest) else .error .overflow

theorem parse_encode (n x limit : Nat) (tail : List Byte)
    (hn : 0 < n) (hfit : x < 128^n) (hlim : x ≤ limit) :
    parse n limit (encodeFuel n x ++ tail) = .ok (x,tail) := by
  induction n generalizing x limit with
  | zero => omega
  | succ n ih =>
    by_cases small : x < 128
    · have hb := byte_nat x (by omega)
      simp [encodeFuel, small, parse, hb, hlim]
    · have hb := byte_nat (128+x%128) (by omega)
      have more : 0 < n := by
        cases n with
        | zero => simp at hfit; omega
        | succ n => omega
      have fit : x/128 < 128^n := by rw [Nat.pow_succ] at hfit; omega
      have decoded := ih (x/128) (limit/128) more fit (by omega)
      have large : ¬ 128 + x%128 < 128 := by omega
      have qnz : x/128 ≠ 0 := by omega
      have join : 128 + x%128 - 128 + 128*(x/128) = x := by omega
      simp only [encodeFuel, small, ite_false, List.cons_append, parse, hb, large, decoded, qnz, join, hlim, ite_true]

def encode32 (x : BitVec 32) := encodeFuel 5 x.toNat
def encode64 (x : BitVec 64) := encodeFuel 10 x.toNat

theorem roundtrip32 (x : BitVec 32) (tail : List Byte) :
    parse 5 (2^32-1) (encode32 x ++ tail) = .ok (x.toNat,tail) := by
  have h := x.isLt
  exact parse_encode 5 _ _ _ (by decide) (by omega) (by omega)

theorem roundtrip64 (x : BitVec 64) (tail : List Byte) :
    parse 10 (2^64-1) (encode64 x ++ tail) = .ok (x.toNat,tail) := by
  have h := x.isLt
  exact parse_encode 10 _ _ _ (by decide) (by omega) (by omega)

theorem mask_bound (b lo hi : Byte) (k : Nat)
    (hl : lo.toNat = 2^k-1) (hall : hi ||| lo = BitVec.allOnes 8) (hz : lo &&& hi = 0) :
    b &&& hi = 0 ↔ b.toNat < 2^k := by
  have low : (b &&& lo).toNat = b.toNat % 2^k := by
    rw [BitVec.toNat_and, hl, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro high
    have parts : b &&& hi ||| (b &&& lo) = b := by
      rw [← BitVec.and_or_distrib_left, hall, BitVec.and_allOnes]
    rw [high] at parts
    change (0#8 ||| (b &&& lo)) = b at parts
    rw [BitVec.zero_or] at parts
    rw [parts] at low
    have smaller := Nat.mod_lt b.toNat (Nat.two_pow_pos k)
    omega
  · intro small
    have parts : b &&& lo = b := BitVec.eq_of_toNat_eq (low.trans (Nat.mod_eq_of_lt small))
    calc b &&& hi = (b &&& lo) &&& hi := congrArg (· &&& hi) parts.symm
         _ = 0 := by rw [BitVec.and_assoc, hz]; exact BitVec.and_zero

theorem fifth_mask (b : Byte) : b &&& 0xF0 = 0 ↔ b.toNat < 16 :=
  mask_bound b 15 240 4 rfl rfl rfl
theorem tenth_mask (b : Byte) : b &&& 0xFE = 0 ↔ b.toNat < 2 :=
  mask_bound b 1 254 1 rfl rfl rfl

theorem fifth_fits (lo : Nat) (b : Byte) (h : lo < 2^28) :
    lo + b.toNat * 2^28 < 2^32 ↔ b &&& 0xF0 = 0 := by
  rw [fifth_mask]; omega

theorem tenth_fits (lo : Nat) (b : Byte) (h : lo < 2^63) :
    lo + b.toNat * 2^63 < 2^64 ↔ b &&& 0xFE = 0 := by
  rw [tenth_mask]; omega

theorem byte_back (b : Byte) : byte b.toNat = b :=
  BitVec.eq_of_toNat_eq (byte_nat _ b.isLt)

theorem accepted_is_canonical (n limit : Nat) (input : List Byte) (x : Nat) (tail : List Byte)
    (ok : parse n limit input = .ok (x,tail)) : input = encodeFuel n x ++ tail := by
  induction n generalizing limit input x tail with
  | zero => simp [parse] at ok
  | succ n ih =>
    cases input with
    | nil => simp [parse] at ok
    | cons b bs =>
      by_cases small : b.toNat < 128
      · by_cases safe : b.toNat ≤ limit
        · simp [parse, small, safe] at ok
          obtain ⟨rfl,rfl⟩ := ok
          simp [encodeFuel, small, byte_back]
        · simp [parse, small, safe] at ok
      · cases sub : parse n (limit/128) bs with
        | error e => simp [parse, small, sub] at ok
        | ok pair =>
          obtain ⟨q,rest⟩ := pair
          by_cases z : q = 0
          · simp [parse, small, sub, z] at ok
          · by_cases valid : b.toNat-128+128*q ≤ limit
            · simp [parse, small, sub, z, valid] at ok
              obtain ⟨rfl,rfl⟩ := ok
              have bound := b.isLt
              have notSmall : ¬ b.toNat-128+128*q < 128 := by omega
              have quotient : (b.toNat-128+128*q)/128 = q := by omega
              have digit : 128+(b.toNat-128+128*q)%128 = b.toNat := by omega
              rw [encodeFuel, ite_eq_right notSmall, quotient, digit, byte_back, List.cons_append,
                  ← ih _ _ _ _ sub]
            · simp [parse, small, sub, z, valid] at ok

def exactValue (n limit : Nat) (xs : List Byte) : Except Fault Nat :=
  match parse n limit xs with
  | .error e => .error e
  | .ok (x,[]) => .ok x
  | .ok (_, _::_) => .error .trailing

theorem final32_rejects (b : Byte) (tail : List Byte) (bad : b &&& 0xF0 ≠ 0) :
    parse 1 15 (b::tail) = .error .overflow := by
  have high : ¬ b.toNat < 16 := fun h => bad ((fifth_mask b).mpr h)
  by_cases stop : b.toNat < 128
  · have over : ¬ b.toNat ≤ 15 := by omega
    simp [parse, stop, over]
  · simp [parse, stop]

-- Executable boundary controls for canonical unsigned LEB128.
example : exactValue 5 (2^32-1) [255,255,255,255,15] = .ok (2^32-1) := rfl
example : exactValue 10 (2^64-1) [255,255,255,255,255,255,255,255,255,1] = .ok (2^64-1) := rfl
example : exactValue 5 (2^32-1) [128,128,128,128,16] = .error .overflow := rfl
example : exactValue 10 (2^64-1) [128,128,128,128,128,128,128,128,128,2] = .error .overflow := rfl
example : exactValue 5 (2^32-1) [128,128] = .error .truncated := rfl
example : exactValue 5 (2^32-1) [128,128,128,128,128] = .error .overflow := rfl
example : exactValue 5 (2^32-1) [129,0] = .error .noncanonical := rfl
example : exactValue 5 (2^32-1) [1,2] = .error .trailing := rfl

end Leb128
#print axioms Leb128.byte_nat
#print axioms Leb128.split_word
#print axioms Leb128.parse_encode
#print axioms Leb128.mask_bound
#print axioms Leb128.byte_back
#print axioms Leb128.chunk32
#print axioms Leb128.chunk64
#print axioms Leb128.roundtrip32
#print axioms Leb128.roundtrip64
#print axioms Leb128.fifth_mask
#print axioms Leb128.tenth_mask
#print axioms Leb128.fifth_fits
#print axioms Leb128.tenth_fits
#print axioms Leb128.accepted_is_canonical
#print axioms Leb128.final32_rejects
