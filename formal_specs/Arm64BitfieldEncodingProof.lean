import Init.Data.BitVec.Lemmas

namespace Arm64BitfieldEncodingProof

abbrev Word := BitVec 32

/-- Logical right shift followed by the low-width mask (n-bit truncation). -/
def field (w : Word) (offset width : Nat) : BitVec width :=
  (w >>> offset).setWidth width

structure Shifted where
  sf : BitVec 1
  opc : BitVec 2
  shift : BitVec 2
  rm : BitVec 5
  imm6 : BitVec 6
  rn : BitVec 5
  rd : BitVec 5
  deriving DecidableEq

/-- ADD/ADDS/SUB/SUBS (shifted register). Bits 30:29 are op:S; bit 21
is fixed zero, and the fixed opcode in bits 28:24 is 01011. -/
def shiftBits (f : Shifted) (opClass : BitVec 5) (fixed21 : BitVec 1) : Word :=
  f.sf ++ f.opc ++ opClass ++ f.shift ++ fixed21 ++ f.rm ++ f.imm6 ++ f.rn ++ f.rd

def shiftFields (w : Word) : Shifted :=
  ⟨field w 31 1, field w 29 2, field w 22 2, field w 16 5,
   field w 10 6, field w 5 5, field w 0 5⟩

theorem shift_fields_roundtrip (f : Shifted) (tag : BitVec 5) (b : BitVec 1) :
    shiftFields (shiftBits f tag b) = f := by
  cases f; unfold shiftFields shiftBits
  simp (disch := decide) only [field, BitVec.setWidth_ushiftRight_eq_extractLsb,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
    Nat.reduceSub, BitVec.extractLsb'_eq_self]

theorem shift_fixed_roundtrip (f : Shifted) (tag : BitVec 5) (b : BitVec 1) :
    field (shiftBits f tag b) 24 5 = tag ∧ field (shiftBits f tag b) 21 1 = b := by
  unfold shiftBits; constructor <;>
    simp (disch := decide) only [field, BitVec.setWidth_ushiftRight_eq_extractLsb,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
    Nat.reduceSub, BitVec.extractLsb'_eq_self]

theorem shift_word_roundtrip (w : Word) :
    shiftBits (shiftFields w) (field w 24 5) (field w 21 1) = w := by
  unfold shiftBits shiftFields
  simp (disch := decide) only [field, BitVec.setWidth_ushiftRight_eq_extractLsb,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb', Nat.reduceAdd, BitVec.extractLsb'_eq_self]

/-- W forms forbid imm6[5]; ROR (shift=3) is reserved for this arithmetic
family. Register 31 is an encoded register and is not an out-of-range index. -/
def supportedShift (f : Shifted) : Bool :=
  decide (f.shift ≠ 3 ∧ (f.sf = 1 ∨ f.imm6.toNat < 32))

def encodeShift (f : Shifted) : Option Word :=
  if supportedShift f then some (shiftBits f 11 0) else none

def decodeShift (w : Word) : Option Shifted :=
  let f := shiftFields w
  if field w 24 5 = 11 ∧ field w 21 1 = 0 ∧ supportedShift f = true then some f else none

theorem shift_encode_decode (f : Shifted) (h : supportedShift f = true) :
    (encodeShift f).bind decodeShift = some f := by
  obtain ⟨hc,hb⟩ := shift_fixed_roundtrip f 11 0
  simp only [encodeShift, h, ite_true, Option.bind_some, decodeShift, hc, hb, shift_fields_roundtrip, and_self]

theorem shift_decode_encode (w : Word) (f : Shifted) (h : decodeShift w = some f) :
    encodeShift f = some w := by
  simp only [decodeShift] at h; split at h
  next valid =>
    obtain ⟨hc,hb,hf⟩ := valid
    have he : shiftFields w = f := Option.some.inj h
    subst f
    simpa [encodeShift, hf, hc, hb] using congrArg some (shift_word_roundtrip w)
  next => contradiction

structure Unscaled where
  wide : BitVec 1
  load : BitVec 1
  imm9 : BitVec 9
  rn : BitVec 5
  rt : BitVec 5
  deriving DecidableEq

/-- Integer W/X LDUR/STUR, with signed, unscaled byte displacement.
Size=1:wide, bits 29:23=1110000, bit22=load, bit21=0,
bits 11:10=00. Other load/store classes are outside this codec. -/
def memBits (f : Unscaled) (hi : BitVec 1) (tag : BitVec 7)
    (b : BitVec 1) (mode : BitVec 2) : Word :=
  hi ++ f.wide ++ tag ++ f.load ++ b ++ f.imm9 ++ mode ++ f.rn ++ f.rt

def memFields (w : Word) : Unscaled :=
  ⟨field w 30 1, field w 22 1, field w 12 9, field w 5 5, field w 0 5⟩

theorem mem_fields_roundtrip (f : Unscaled) (hi : BitVec 1) (tag : BitVec 7)
    (b : BitVec 1) (mode : BitVec 2) : memFields (memBits f hi tag b mode) = f := by
  cases f; unfold memFields memBits
  simp (disch := decide) only [field, BitVec.setWidth_ushiftRight_eq_extractLsb,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
    Nat.reduceSub, BitVec.extractLsb'_eq_self]

theorem mem_fixed_roundtrip (f : Unscaled) (hi : BitVec 1) (tag : BitVec 7)
    (b : BitVec 1) (mode : BitVec 2) :
    let w := memBits f hi tag b mode
    field w 31 1 = hi ∧ field w 23 7 = tag ∧ field w 21 1 = b ∧ field w 10 2 = mode := by
  dsimp only; unfold memBits; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [field, BitVec.setWidth_ushiftRight_eq_extractLsb,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
    Nat.reduceSub, BitVec.extractLsb'_eq_self]

theorem mem_word_roundtrip (w : Word) : memBits (memFields w) (field w 31 1)
    (field w 23 7) (field w 21 1) (field w 10 2) = w := by
  unfold memBits memFields
  simp (disch := decide) only [field, BitVec.setWidth_ushiftRight_eq_extractLsb,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb', Nat.reduceAdd, BitVec.extractLsb'_eq_self]

def encodeMem (f : Unscaled) : Word := memBits f 1 112 0 0

def decodeMem (w : Word) : Option Unscaled :=
  if field w 31 1 = 1 ∧ field w 23 7 = 112 ∧ field w 21 1 = 0 ∧ field w 10 2 = 0
  then some (memFields w) else none

theorem mem_encode_decode (f : Unscaled) : decodeMem (encodeMem f) = some f := by
  obtain ⟨ha,hb,hc,hd⟩ := mem_fixed_roundtrip f 1 112 0 0
  simp only [decodeMem, encodeMem, ha, hb, hc, hd, and_self, ite_true, mem_fields_roundtrip]

theorem mem_decode_encode (w : Word) (f : Unscaled) (h : decodeMem w = some f) :
    encodeMem f = w := by
  unfold decodeMem at h; split at h
  next valid =>
    obtain ⟨ha,hb,hc,hd⟩ := valid
    have he : memFields w = f := Option.some.inj h
    subst f
    simpa [encodeMem, ha, hb, hc, hd] using mem_word_roundtrip w
  next => contradiction

/-- The equivalent 32-bit shift/OR expression exposes the field offsets used
by fcmp_isel_arm64_alu::rr and its arithmetic/shift-add call sites. -/
theorem shift_runtime_word (f : Shifted) : shiftBits f 11 0 =
    (f.sf.setWidth 32 <<< 31) ||| (f.opc.setWidth 32 <<< 29) ||| 0x0b000000 |||
    (f.shift.setWidth 32 <<< 22) ||| (f.rm.setWidth 32 <<< 16) |||
    (f.imm6.setWidth 32 <<< 10) ||| (f.rn.setWidth 32 <<< 5) ||| f.rd.setWidth 32 := by
  rw [← BitVec.setWidth_eq (shiftBits f 11 0)]
  unfold shiftBits
  repeat rw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  repeat rw [BitVec.shiftLeft_or_distrib]
  repeat rw [← BitVec.shiftLeft_add]
  simp

theorem mem_runtime_word (f : Unscaled) : encodeMem f =
    0xb8000000 ||| (f.wide.setWidth 32 <<< 30) ||| (f.load.setWidth 32 <<< 22) |||
    (f.imm9.setWidth 32 <<< 12) ||| (f.rn.setWidth 32 <<< 5) ||| f.rt.setWidth 32 := by
  rw [← BitVec.setWidth_eq (encodeMem f)]
  unfold encodeMem memBits
  repeat rw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  repeat rw [BitVec.shiftLeft_or_distrib]
  repeat rw [← BitVec.shiftLeft_add]
  simp

  have reorder (x y z : Word) : x ||| y ||| z = x ||| z ||| y := by ac_rfl
  rw [reorder 0x80000000#32 _ 0x38000000#32]
  rfl

def displacement (n : Int) : Option (BitVec 9) :=
  if -256 ≤ n ∧ n ≤ 255 then some (BitVec.ofInt 9 n) else none

theorem signed_roundtrip (n : Int) (lo : -256 ≤ n) (hi : n ≤ 255) :
    (displacement n).map BitVec.toInt = some n := by
  have hn : (BitVec.ofInt 9 n).toInt = n := BitVec.toInt_ofInt_eq_self (by decide) lo (by omega)
  simp [displacement, lo, hi, hn]

theorem signed_range (b : BitVec 9) : -256 ≤ b.toInt ∧ b.toInt ≤ 255 := by
  have bounds (n : Nat) (hn : n < 512) :
      let z : Int := if 2*n < 512 then (n : Int) else (n : Int) - 512;
      -256 ≤ z ∧ z ≤ 255 := by
    by_cases h : 2*n < 512
    · simp only [h, ite_true]
      have hi : n ≤ 255 := by omega
      exact ⟨Int.le_trans (by decide : (-256:Int) ≤ 0) (Int.natCast_nonneg n), Int.ofNat_le.2 hi⟩
    · simp only [h, ite_false]
      have hnLow : 256 ≤ n := by omega
      have lo : (256:Int) ≤ n := Int.ofNat_le.2 hnLow
      have hi : (n:Int) ≤ 511 := Int.ofNat_le.2 (Nat.le_of_lt_succ hn)
      exact ⟨Int.sub_le_sub_right lo 512, Int.le_trans (Int.sub_le_sub_right hi 512) (by decide)⟩
  exact bounds b.toNat b.isLt

theorem signed_bits_roundtrip (b : BitVec 9) : BitVec.ofInt 9 b.toInt = b := by
  obtain ⟨lo,hi⟩ := signed_range b
  apply BitVec.eq_of_toInt_eq
  exact BitVec.toInt_ofInt_eq_self (by decide) lo (by omega)

theorem illegal_displacement (n : Int) (h : n < -256 ∨ 255 < n) : displacement n = none := by
  simp only [displacement, ite_eq_right_iff]; intro valid; omega

theorem displacement_of_signed_bits (b : BitVec 9) : displacement b.toInt = some b := by
  obtain ⟨lo,hi⟩ := signed_range b
  unfold displacement
  rw [ite_eq_left ⟨lo,hi⟩, signed_bits_roundtrip]

/-- Address generation uses a sign-extended byte offset on both W and X
transfers. The access width does not scale the nine-bit displacement. -/
theorem decoded_offset_value (f : Unscaled) :
    ((memFields (encodeMem f)).imm9.signExtend 64).toInt = f.imm9.toInt := by
  rw [encodeMem, mem_fields_roundtrip]
  obtain ⟨lo,hi⟩ := signed_range f.imm9
  change (BitVec.ofInt 64 f.imm9.toInt).toInt = _
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · change -9223372036854775808 ≤ _; omega
  · change _ < 9223372036854775808; omega

theorem reserved_shift_rejected (f : Shifted) (bad :
    f.shift = 3 ∨ (f.sf = 0 ∧ 32 ≤ f.imm6.toNat)) :
    encodeShift f = none ∧ decodeShift (shiftBits f 11 0) = none := by
  have h : supportedShift f = false := by
    rcases bad with h | ⟨hs,hi⟩
    · simp [supportedShift, h]
    · simp [supportedShift, hs, Nat.not_lt.mpr hi]
  obtain ⟨hc,hb⟩ := shift_fixed_roundtrip f 11 0
  simp only [encodeShift, decodeShift, hc, hb, shift_fields_roundtrip, h]
  simp

theorem other_shift_class (w : Word) (bad : field w 24 5 ≠ 11 ∨ field w 21 1 ≠ 0) :
    decodeShift w = none := by
  unfold decodeShift; dsimp only
  apply ite_eq_right
  intro ⟨hc,hb,_⟩
  exact bad.elim (fun h => h hc) (fun h => h hb)

theorem other_memory_class (w : Word) (bad : field w 31 1 ≠ 1 ∨ field w 23 7 ≠ 112 ∨
    field w 21 1 ≠ 0 ∨ field w 10 2 ≠ 0) : decodeMem w = none := by
  have hn : ¬(field w 31 1 = 1 ∧ field w 23 7 = 112 ∧ field w 21 1 = 0 ∧ field w 10 2 = 0) := by
    rintro ⟨ha,hb,hc,hd⟩
    rcases bad with a|b|c|d
    · exact a ha
    · exact b hb
    · exact c hc
    · exact d hd
  unfold decodeMem
  exact ite_eq_right hn

/-- Machine words from LLVM's AArch64 assembler: ADD W with LSL 31,
SUBS X with ASR 63, LDUR X at -256, and STUR W at +255. -/
theorem instruction_landmarks :
    encodeShift ⟨0,0,0,2,31,1,0⟩ = some 0x0b027c20 ∧
    encodeShift ⟨1,3,2,5,63,4,3⟩ = some 0xeb85fc83 ∧
    encodeMem ⟨1,1,256,31,0⟩ = 0xf85003e0 ∧
    encodeMem ⟨0,0,255,1,31⟩ = 0xb80ff03f ∧
    displacement (-257) = none ∧ displacement 256 = none := by decide

end Arm64BitfieldEncodingProof
