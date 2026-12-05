import Init

namespace IselAddressingAndFlagsProof

abbrev W := BitVec 64
abbrev D := BitVec 32
abbrev Reg := Fin 16

/-- Integer registers, the current four arithmetic flags, and byte memory.
Pure source operations use the wrapping arithmetic of fcmp_interp_alu. -/
structure State where
  regs : Reg → W
  flags : BitVec 4
  memory : W → BitVec 8

def write (s : State) (d : Reg) (x : W) : State :=
  { s with regs := fun r => if r = d then x else s.regs r }

theorem write_effect (s : State) (d r : Reg) (v : W) :
    (write s d v).regs r = (if r = d then v else s.regs r) ∧
    (write s d v).flags = s.flags ∧ (write s d v).memory = s.memory := by
  exact ⟨rfl, rfl, rfl⟩

/-- SSA SHL masks the count to six bits (wrapping_shl on the u64 lane).
The immediate here is the 64-bit SSA addend before displacement selection. -/
def ssaAddress (base idx count disp : W) : W :=
  base + ((idx <<< (count.toNat % 64)) + disp)

structure AddressMode where
  scale : Fin 4
  displacement : D

/-- Only a signed-32-bit displacement and one of the four SIB scales can
be encoded. RSP cannot supply the index of a 64-bit SIB addressing mode. -/
def selectAddress (index : Reg) (count disp : W) : Option AddressMode :=
  if h : count.toNat % 64 < 4 then
    let d := disp.setWidth 32
    if index.val ≠ 4 ∧ d.signExtend 64 = disp then
      some ⟨⟨count.toNat % 64, h⟩, d⟩
    else none
  else none

/-- x86-64 LEA computes an address without a load or arithmetic-flag update. -/
def lea (base idx : W) (am : AddressMode) : W :=
  (base + idx * BitVec.twoPow 64 am.scale.val) + BitVec.ofInt 64 am.displacement.toInt

theorem lea_selection (base idx count disp : W) (r : Reg) (am : AddressMode)
    (h : selectAddress r count disp = some am) :
    lea base idx am = ssaAddress base idx count disp := by
  unfold selectAddress at h
  split at h
  next small =>
    dsimp only at h
    split at h
    next enc =>
      cases h
      change (base + idx * BitVec.twoPow 64 (count.toNat % 64)) +
        (disp.setWidth 32).signExtend 64 = _
      rw [enc.2, BitVec.mul_twoPow_eq_shiftLeft, BitVec.add_assoc]
      rfl
    next => contradiction
  next => contradiction

theorem admitted_scale (r : Reg) (count disp : W) (hr : r.val ≠ 4)
    (hs : count.toNat % 64 < 4) (hd : (disp.setWidth 32).signExtend 64 = disp) :
    selectAddress r count disp =
      some ⟨⟨count.toNat % 64, hs⟩, disp.setWidth 32⟩ := by
  simp [selectAddress, hs, hr, hd]

def addressStep (s : State) (dest base idx : Reg) (count disp : W) : State :=
  match selectAddress idx count disp with
  | some am => write s dest (lea (s.regs base) (s.regs idx) am)
  | none => write s dest (ssaAddress (s.regs base) (s.regs idx) count disp)

/-- Equality of the complete state includes aliases of dest with either
input, every other register, flags and all memory observations. -/
theorem address_step_sound (s : State) (dest base idx : Reg) (count disp : W) :
    addressStep s dest base idx count disp =
      write s dest (ssaAddress (s.regs base) (s.regs idx) count disp) := by
  unfold addressStep; split
  next am h => rw [lea_selection _ _ _ _ _ _ h]
  next => rfl

def msub {w : Nat} (x q y : BitVec w) := x - q * y

theorem msub_reconstruction {w : Nat} (x q y : BitVec w) :
    q * y + msub x q y = x := by
  rw [BitVec.add_comm, msub, BitVec.sub_add_cancel]

theorem unsigned_msub {w : Nat} (x y : BitVec w) :
    msub x (x / y) y = x % y := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  have h := congrArg (BitVec.ofNat w) (Nat.mod_add_div x.toNat y.toNat)
  simpa only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, ← BitVec.umod_def,
    ← BitVec.udiv_def, BitVec.setWidth_eq, BitVec.mul_comm y] using h.symm

theorem signed_msub_machine {w : Nat} (x y : BitVec w) :
    msub x (x.sdiv y) y = x.srem y := by
  unfold msub
  rw [BitVec.sdiv_eq, BitVec.srem_eq]
  cases hx : x.msb <;> cases hy : y.msb
  · exact unsigned_msub x y
  · change x - -(x / -y) * y = x % -y
    rw [BitVec.neg_mul_comm]
    exact unsigned_msub x (-y)
  · have h := congrArg Neg.neg (unsigned_msub (-x) y)
    change x - (-((-x) / y)) * y = -((-x) % y)
    rw [BitVec.neg_mul, BitVec.sub_neg]
    simpa only [msub, BitVec.neg_sub, BitVec.neg_neg] using h
  · have h := congrArg Neg.neg (unsigned_msub (-x) (-y))
    change x - ((-x) / (-y)) * y = -((-x) % (-y))
    simp only [msub, BitVec.neg_sub, BitVec.neg_neg] at h
    rw [BitVec.mul_neg, BitVec.add_neg_eq_sub] at h
    exact h

inductive Signedness where | unsigned | signed
inductive Outcome (α : Type) where | divideByZero | returned (v : α)
  deriving DecidableEq

/-- Mirrors the source's zero-divisor trap and its wrapping signed remainder.
Unlike signed division, MIN rem -1 returns zero. -/
def sourceRem {w : Nat} (mode : Signedness) (x y : BitVec w) : Outcome (BitVec w) :=
  if y = 0 then .divideByZero else
    .returned (match mode with
      | .unsigned => x % y
      | .signed => x.srem y)

/-- The explicit guard precedes UDIV/SDIV; the quotient is private SSA
scratch. AArch64 MSUB reads its addend before the destination write. -/
def selectedRem {w : Nat} (mode : Signedness) (x y : BitVec w) : Outcome (BitVec w) :=
  if y = 0 then .divideByZero else
    let q := match mode with | .unsigned => x / y | .signed => x.sdiv y
    .returned (msub x q y)

theorem remainder_step_sound {w : Nat} (mode : Signedness) (x y : BitVec w) :
    selectedRem mode x y = sourceRem mode x y := by
  cases mode <;> simp [selectedRem, sourceRem, unsigned_msub, signed_msub_machine]

inductive Meter (w : Nat) where
  | exhausted
  | dividedByZero (remaining : Nat)
  | returned (bits : BitVec w) (remaining : Nat)
  deriving DecidableEq

def pay {w : Nat} (fuel : Nat) (next : Nat → Meter w) : Meter w :=
  match fuel with | 0 => .exhausted | n + 1 => next n

/-- Source fragment: local.get x; local.get y; rem; end. The scalar
interpreter charges each decoded instruction, including a trapping rem. -/
def remBytecode {w : Nat} (mode : Signedness) (x y : BitVec w) (fuel : Nat) : Meter w :=
  pay fuel fun a => pay a fun b => pay b fun c =>
    match sourceRem mode x y with
    | .divideByZero => .dividedByZero c
    | .returned v => pay c fun d => .returned v d

def meteredLowering {w : Nat} (mode : Signedness) (x y : BitVec w) (fuel : Nat) : Meter w :=
  if fuel < 3 then .exhausted else
    match selectedRem mode x y with
    | .divideByZero => .dividedByZero (fuel - 3)
    | .returned v => if fuel < 4 then .exhausted else .returned v (fuel - 4)

theorem remainder_fuel_and_trap {w : Nat} (mode : Signedness) (x y : BitVec w) (fuel : Nat) :
    meteredLowering mode x y fuel = remBytecode mode x y fuel := by
  cases fuel with
  | zero => rfl
  | succ a => cases a with
    | zero => rfl
    | succ b => cases b with
      | zero => rfl
      | succ c => cases c with
        | zero =>
          rw [meteredLowering, remainder_step_sound]
          cases h : sourceRem mode x y <;> simp [remBytecode, pay, h]
        | succ d =>
          rw [meteredLowering, remainder_step_sound]
          have h3 : ¬d+1+1+1+1 < 3 := by omega
          have h4 : ¬d+1+1+1+1 < 4 := by omega
          cases h : sourceRem mode x y <;> simp [remBytecode, pay, h, h3, h4]

/-- A physical quotient temporary may alias the result register, but neither
live dividend nor divisor. Only the temporary may be dead after the expansion. -/
def remainderRegs (s : State) (dest tmp rx ry : Reg) : Outcome State :=
  if s.regs ry = 0 then .divideByZero else
    let t := write s tmp (s.regs rx / s.regs ry)
    .returned (write t dest (msub (t.regs rx) (t.regs tmp) (t.regs ry)))

theorem quotient_temp_preserves_live (s : State) (dest tmp rx ry live : Reg)
    (hx : rx ≠ tmp) (hy : ry ≠ tmp) (hLive : live ≠ tmp ∨ live = dest)
    (hn : s.regs ry ≠ 0) :
    ∃ out, remainderRegs s dest tmp rx ry = .returned out ∧
      out.regs live = (write s dest (s.regs rx % s.regs ry)).regs live ∧
      out.flags = s.flags ∧ out.memory = s.memory := by
  unfold remainderRegs
  rw [ite_eq_right hn]
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  rcases hLive with h | h <;> simp [write, hx, hy, h, unsigned_msub]

def selectRemainderRegs (s : State) (dest tmp rx ry : Reg) : Option (Outcome State) :=
  if rx ≠ tmp ∧ ry ≠ tmp then some (remainderRegs s dest tmp rx ry) else none

theorem selected_scratch_sound (s : State) (dest tmp rx ry live : Reg) (out : State)
    (chosen : selectRemainderRegs s dest tmp rx ry = some (.returned out))
    (hLive : live ≠ tmp ∨ live = dest) :
    s.regs ry ≠ 0 ∧ out.regs live = (write s dest (s.regs rx % s.regs ry)).regs live ∧
    out.flags = s.flags ∧ out.memory = s.memory := by
  unfold selectRemainderRegs at chosen
  split at chosen
  next legal =>
    have e := Option.some.inj chosen
    by_cases zero : s.regs ry = 0
    · simp [remainderRegs, zero] at e
    · obtain ⟨actual, hactual, properties⟩ :=
        quotient_temp_preserves_live s dest tmp rx ry live legal.1 legal.2 hLive zero
      rw [e] at hactual
      cases hactual
      exact ⟨zero, properties⟩
  next => contradiction

/-- A W-register write discards its previous high half; it does not merge
the new low word into the old X register. -/
def writeW (s : State) (d : Reg) (v : D) : State := write s d (0#32 ++ v)

theorem word_result_zero_extended (v : D) : 0#32 ++ v = v.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append_eq_mul_add, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  simp

theorem word_write_step (s : State) (d : Reg) (v : D) :
    writeW s d v = write s d (v.zeroExtend 64) := by
  unfold writeW; rw [word_result_zero_extended]

/-- The x64 selector stages one same-width base and one scaled index in
RAX/RCX. For an i32 expression, LEA writes EAX after full address formation. -/
def ssaAddress32 (base idx count disp : D) : D :=
  base + ((idx <<< (count.toNat % 32)) + disp)

def selectScale32 (count : D) : Option (Fin 4) :=
  if h : count.toNat % 32 < 4 then some ⟨count.toNat % 32, h⟩ else none

theorem displacement_low_word (d : D) : (d.signExtend 64).setWidth 32 = d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.signExtend, BitVec.toNat_ofInt]
  have lim := d.isLt
  unfold BitVec.toInt
  split <;> omega

theorem staged_lea32 (base idx count disp : D) (k : Fin 4)
    (chosen : selectScale32 count = some k) :
    (lea (base.setWidth 64) (idx.setWidth 64) ⟨k,disp⟩).setWidth 32 =
      ssaAddress32 base idx count disp := by
  unfold selectScale32 at chosen
  split at chosen
  next ok =>
    cases chosen
    change (((base.setWidth 64) + (idx.setWidth 64) * BitVec.twoPow 64 (count.toNat % 32)) +
      disp.signExtend 64).setWidth 32 = _
    rw [BitVec.mul_twoPow_eq_shiftLeft]
    simp only [BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),
      BitVec.setWidth_shiftLeft_of_le (by decide : 32 ≤ 64),
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
      displacement_low_word, BitVec.add_assoc, ssaAddress32]
  next => contradiction

theorem staged_eax_write (s : State) (dst : Reg) (b i c d : D) (k : Fin 4)
    (h : selectScale32 c = some k) :
    writeW s dst ((lea (b.setWidth 64) (i.setWidth 64) ⟨k,d⟩).setWidth 32) =
      write s dst ((ssaAddress32 b i c d).zeroExtend 64) := by
  rw [staged_lea32 _ _ _ _ _ h, word_write_step]

/-- LinearMemory::address zero-extends base and unsigned offset separately.
Nat models the non-overflowing widened sum of two u32s. Bounds failure
occurs before dereferencing and includes accesses crossing the final byte. -/
def memory32Address (base offset : D) (bytes width : Nat) : Option Nat :=
  let start := base.toNat + offset.toNat
  if start > bytes ∨ width > bytes - start then none else some start

theorem staged_memory_observation (b i c d offset : D) (k : Fin 4)
    (bytes width : Nat) (h : selectScale32 c = some k) :
    memory32Address ((lea (b.setWidth 64) (i.setWidth 64) ⟨k,d⟩).setWidth 32) offset bytes width =
    memory32Address (ssaAddress32 b i c d) offset bytes width := by
  rw [staged_lea32 _ _ _ _ _ h]

theorem offset_fold_counterexample :
    memory32Address 0xffffffff#32 1#32 (2^32) 1 = none ∧
    memory32Address (0xffffffff#32 + 1#32) 0#32 (2^32) 1 = some 0 := by decide

/-- Rejected alternatives include an unencodable shift or unsigned disp32,
a missing trap, an incorrect MSUB operand order, and retaining stale high bits. -/
theorem negative_controls :
    selectAddress 1 4#64 0#64 = none ∧
    selectAddress 4 0#64 0#64 = none ∧
    selectAddress 1 0#64 0xffffffff#64 = none ∧
    ssaAddress 0#64 1#64 64#64 0#64 ≠ (1#64 <<< (64 : Nat)) ∧
    sourceRem .unsigned 7#64 0#64 ≠ .returned (msub 7#64 0#64 0#64) ∧
    msub 17#64 3#64 5#64 ≠ 3#64 * 5#64 - 17#64 ∧
    (0#32 ++ 0#32) ≠ (0xffffffff#32 ++ 0#32) := by decide

theorem signed_minimum_and_wrap :
    selectedRem .signed 0x8000000000000000#64 0xffffffffffffffff#64 = .returned 0#64 ∧
    ssaAddress 0xffffffffffffffff#64 1#64 65#64 0xffffffffffffffff#64 = 0#64 := by decide

end IselAddressingAndFlagsProof
