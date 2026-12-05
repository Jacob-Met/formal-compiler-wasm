import Init.Data.BitVec.Bitblast
import Init.Data.Int.DivMod.Lemmas
namespace InstCombineBitVecSoundness

theorem deMorgan_and (x y : BitVec w) : ~~~(x &&& y) = ~~~x ||| ~~~y := BitVec.not_and
theorem deMorgan_or (x y : BitVec w) : ~~~(x ||| y) = ~~~x &&& ~~~y := BitVec.not_or
theorem reassoc_wrapping (x a b : BitVec w) : x+a+b = x+(a+b) := BitVec.add_assoc _ _ _

theorem subtract_intersection (x y : BitVec w) : x-(x &&& y) = x &&& ~~~y := by
  have hz : (x &&& ~~~y) &&& (x &&& y) = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases x.getLsbD i <;> cases y.getLsbD i <;> simp
  have partition : (x &&& ~~~y) ||| (x &&& y) = x := by simp [← BitVec.and_or_distrib_left]
  have sum := (BitVec.add_eq_or_of_and_eq_zero _ _ hz).trans partition
  calc
    x-(x &&& y) = ((x &&& ~~~y)+(x &&& y))-(x &&& y) := congrArg (fun t => t-(x &&& y)) sum.symm
    _ = _ := BitVec.add_sub_cancel _ _

theorem rotate_in_range (x : BitVec w) (k : Nat) (h : k<w) :
    (x <<< k) ||| (x >>> (w-k)) = x.rotateLeft k := by
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h]

/-- Truncation toward zero is floor division after a sign-dependent bias. -/
theorem trunc_bias (a d : Int) (hd : 0 < d) :
    a.tdiv d = (a + (if a < 0 then d-1 else 0))/d := by
  by_cases ha : a < 0
  · rw [ite_eq_left ha]
    have hq : a.tdiv d = -((-a)/d) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg (a := -a) (by omega), Int.neg_tdiv, Int.neg_neg]
    rw [hq]; let q := (-a)/d
    have lower : q*d ≤ -a := (Int.le_ediv_iff_mul_le hd).mp (Int.le_refl _)
    have upper : -a < q*d+d := (Int.ediv_le_iff_le_mul hd).mp (Int.le_refl _)
    apply Int.le_antisymm
    · apply (Int.le_ediv_iff_mul_le hd).mpr; change (-q)*d ≤ _; rw [Int.neg_mul]; omega
    · apply (Int.ediv_le_iff_le_mul hd).mpr; change _ < (-q)*d+d; rw [Int.neg_mul]; omega
  · rw [ite_eq_right ha, Int.add_zero, Int.tdiv_eq_ediv_of_nonneg (by omega)]

/-- Addition of the bias uses the actual word-sized add. The signed pre-bias
sum fits because the positive divisor is at most the largest signed word. -/
def biasShift (x : BitVec w) (k : Nat) : BitVec w :=
  (x + (if x.toInt < 0 then BitVec.ofInt w ((2:Int)^k-1) else 0)).sshiftRight k

theorem sdiv_pow2 (x : BitVec w) (k : Nat) (hk : k+1<w) :
    x.sdiv (BitVec.ofInt w ((2:Int)^k)) = biasShift x k := by
  let d : Int := 2^k
  have hpos : 0 < d := Int.pow_pos (by decide : (0:Int)<2)
  have hbound : d < 2^(w-1) := by
    exact Int.pow_lt_pow_of_lt (by decide) (by omega)
  have hv : (BitVec.ofInt w d).toInt = d := BitVec.toInt_ofInt_eq_self (by omega) (by omega) hbound
  have hneg : BitVec.ofInt w d ≠ -1#w := by
    intro he; have eq := congrArg BitVec.toInt he
    rw [hv, BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes, ite_eq_left (by omega)] at eq; omega
  apply BitVec.eq_of_toInt_eq
  change (x.sdiv (BitVec.ofInt w d)).toInt = (biasShift x k).toInt
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr hneg), hv, biasShift, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, trunc_bias _ _ hpos]
  change _ = (x + (if x.toInt < 0 then BitVec.ofInt w (d-1) else 0)).toInt / d
  split
  next h =>
    have word : x + BitVec.ofInt w (d-1) = BitVec.ofInt w (x.toInt+(d-1)) := by
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
    rw [word, BitVec.toInt_ofInt_eq_self (by omega) (by have := BitVec.le_toInt x; omega) (by omega)]
  next h => simp

theorem sign_mask (x : BitVec w) (hw : 0<w) :
    x.sshiftRight (w-1) = if x.toInt<0 then BitVec.allOnes w else 0#w := by
  let d : Int := 2^(w-1)
  have hp : 0<d := Int.pow_pos (by decide : (0:Int)<2)
  have lo : -d ≤ x.toInt := BitVec.le_toInt x
  have hi : x.toInt < d := BitVec.toInt_lt
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; split
  next hx =>
    rw [BitVec.toInt_allOnes, ite_eq_left hw]
    change x.toInt/d = -1; apply Int.le_antisymm
    · apply (Int.ediv_le_iff_le_mul hp).mpr; simp only [Int.neg_one_mul]; omega
    · apply (Int.le_ediv_iff_mul_le hp).mpr; simpa using lo
  next hx =>
    rw [BitVec.toInt_zero]
    change x.toInt/d = 0; apply Int.le_antisymm
    · apply (Int.ediv_le_iff_le_mul hp).mpr; simpa using hi
    · apply (Int.le_ediv_iff_mul_le hp).mpr; simp; omega

theorem sign_mask_bias (x b : BitVec w) (hw : 0<w) :
    x.sshiftRight (w-1) &&& b = if x.toInt<0 then b else 0 := by
  rw [sign_mask x hw]; split <;> simp

structure KnownBits (w : Nat) where
  zero : BitVec w
  one : BitVec w
  deriving Repr

/-- Each set bit in a mask is a fact about the represented concrete word. -/
def KnownBits.contains (a : KnownBits w) (x : BitVec w) : Prop :=
  ∀ i, (a.zero.getLsbD i = true → x.getLsbD i = false) ∧
       (a.one.getLsbD i = true → x.getLsbD i = true)

def KnownBits.band (a b : KnownBits w) : KnownBits w :=
  ⟨a.zero ||| b.zero, a.one &&& b.one⟩
def KnownBits.bor (a b : KnownBits w) : KnownBits w :=
  ⟨a.zero &&& b.zero, a.one ||| b.one⟩
def KnownBits.bxor (a b : KnownBits w) : KnownBits w :=
  ⟨(a.zero &&& b.zero) ||| (a.one &&& b.one), (a.one &&& b.zero) ||| (a.zero &&& b.one)⟩

theorem known_and {a b : KnownBits w} (ha : a.contains x) (hb : b.contains y) :
    (KnownBits.band (w := w) a b).contains (x &&& y) := by
  intro i; obtain ⟨az,ao⟩ := ha i; obtain ⟨bz,bo⟩ := hb i
  simp only [KnownBits.band, BitVec.getLsbD_and, BitVec.getLsbD_or]; grind

theorem known_or {a b : KnownBits w} (ha : a.contains x) (hb : b.contains y) :
    (KnownBits.bor (w := w) a b).contains (x ||| y) := by
  intro i; obtain ⟨az,ao⟩ := ha i; obtain ⟨bz,bo⟩ := hb i
  simp only [KnownBits.bor, BitVec.getLsbD_and, BitVec.getLsbD_or]; grind

theorem known_xor {a b : KnownBits w} (ha : a.contains x) (hb : b.contains y) :
    (KnownBits.bxor (w := w) a b).contains (x ^^^ y) := by
  intro i; obtain ⟨az,ao⟩ := ha i; obtain ⟨bz,bo⟩ := hb i
  simp only [KnownBits.bxor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]; grind

inductive Fault | poison | divideByZero | signedOverflow deriving DecidableEq, Repr
inductive ShiftMode | wasm | strict deriving DecidableEq, Repr
inductive Binary | band | bor | bxor | add | sub | sdiv | addNsw deriving DecidableEq, Repr
inductive Shift | shl | lshr | ashr deriving DecidableEq, Repr
inductive IR (w : Nat) where
  | reg (i : Nat)
  | lit (v : BitVec w)
  | inv (e : IR w)
  | bin (op : Binary) (a b : IR w)
  | shift (op : Shift) (k : Nat) (a : IR w)
  | rotl (k : Nat) (a : IR w)
  deriving DecidableEq, Repr

def bin (op : Binary) (x y : BitVec w) : Except Fault (BitVec w) :=
  match op with
  | .band => .ok (x &&& y) | .bor => .ok (x ||| y) | .bxor => .ok (x ^^^ y)
  | .add => .ok (x+y) | .sub => .ok (x-y)
  | .addNsw => if x.saddOverflow y then .error .poison else .ok (x+y)
  | .sdiv => if y = 0 then .error .divideByZero else
      if x = BitVec.intMin w ∧ y = -1#w then .error .signedOverflow else .ok (x.sdiv y)

def shift (m : ShiftMode) (op : Shift) (k : Nat) (x : BitVec w) : Except Fault (BitVec w) :=
  if m = .strict ∧ w ≤ k then .error .poison else
  let n := k%w
  .ok (match op with | .shl => x <<< n | .lshr => x >>> n | .ashr => x.sshiftRight n)

theorem shift_valid (m : ShiftMode) (op : Shift) (h : k<w) (x : BitVec w) :
    shift m op k x = .ok (match op with | .shl => x <<< k | .lshr => x >>> k | .ashr => x.sshiftRight k) := by
  simp [shift, Nat.not_le.mpr h, Nat.mod_eq_of_lt h]

/-- Executable word operations agree with fcmp_interp_alu::evaluate for the
unflagged WebAssembly operators. Strict shifts and flagged adds also model
poison-producing IR for testing source-language preconditions. -/
def eval (mode : ShiftMode) (regs : Nat → BitVec w) : IR w → Except Fault (BitVec w)
  | .reg i => .ok (regs i)
  | .lit b => .ok b
  | .inv x => return ~~~(← eval mode regs x)
  | .bin op x y => do bin op (← eval mode regs x) (← eval mode regs y)
  | .shift op k x => do shift mode op k (← eval mode regs x)
  | .rotl k x => return (← eval mode regs x).rotateLeft k

inductive Rule (w : Nat) where
  | demAnd (i j : Nat) | demOr (i j : Nat)
  | assoc (i : Nat) (a b : BitVec w)
  | subMask (i j : Nat)
  | rotation (i k : Nat)
  | division (i k : Nat)
  deriving Repr

def source : Rule w → IR w
  | .demAnd i j => .inv (.bin .band (.reg i) (.reg j))
  | .demOr i j => .inv (.bin .bor (.reg i) (.reg j))
  | .assoc i a b => .bin .add (.bin .add (.reg i) (.lit a)) (.lit b)
  | .subMask i j => .bin .sub (.reg i) (.bin .band (.reg i) (.reg j))
  | .rotation i k => .bin .bor (.shift .shl k (.reg i)) (.shift .lshr (w-k) (.reg i))
  | .division i k => .bin .sdiv (.reg i) (.lit (BitVec.ofInt w ((2:Int)^k)))

def target (r : Rule w) : IR w :=
  match r with
  | .demAnd i j => .bin .bor (.inv (.reg i)) (.inv (.reg j))
  | .demOr i j => .bin .band (.inv (.reg i)) (.inv (.reg j))
  | .assoc i a b => .bin .add (.reg i) (.lit (a+b))
  | .subMask i j => .bin .band (.reg i) (.inv (.reg j))
  | .rotation i k => if 0<k ∧ k<w then .rotl k (.reg i) else source r
  | .division i k => if k+1<w then
      .shift .ashr k (.bin .add (.reg i) (.bin .band (.shift .ashr (w-1) (.reg i)) (.lit (BitVec.ofInt w ((2:Int)^k-1)))))
    else source r

theorem positive_pow_div (x : BitVec w) (hk : k+1<w) :
    bin .sdiv x (BitVec.ofInt w ((2:Int)^k)) = .ok (biasShift x k) := by
  let d := BitVec.ofInt w ((2:Int)^k)
  have hp : (0:Int)<2^k := Int.pow_pos (by decide)
  have hbound : (2:Int)^k < 2^(w-1) := Int.pow_lt_pow_of_lt (by decide) (by omega)
  have hv : d.toInt = (2:Int)^k := BitVec.toInt_ofInt_eq_self (by omega) (by omega) hbound
  have hn : d ≠ 0 := by intro h; have hz : (0 : BitVec w).toInt = 0 := BitVec.toInt_zero (w := w); rw [h, hz] at hv; omega
  have hm : d ≠ -1#w := by
    intro h; rw [h, BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes, ite_eq_left (by omega)] at hv; omega
  change (if d=0 then _ else if x=BitVec.intMin w ∧ d= -1#w then _ else _) = _
  rw [ite_eq_right hn, ite_eq_right (by simp [hm])]
  exact congrArg Except.ok (sdiv_pow2 x k hk)

theorem rewrite_preserves (m : ShiftMode) (env : Nat → BitVec w) (r : Rule w) :
    eval m env (source r) = eval m env (target r) := by
  cases r with
  | demAnd i j => exact congrArg Except.ok (deMorgan_and (env i) (env j))
  | demOr i j => exact congrArg Except.ok (deMorgan_or (env i) (env j))
  | assoc i a b => exact congrArg Except.ok (reassoc_wrapping (env i) a b)
  | subMask i j => exact congrArg Except.ok (subtract_intersection (env i) (env j))
  | rotation i k =>
    simp only [target]; split
    next h =>
      have complementary : w-k<w := by omega
      simp only [source, eval, shift_valid m .shl h.2, shift_valid m .lshr complementary]
      exact congrArg Except.ok (rotate_in_range (env i) k h.2)
    next => rfl
  | division i k =>
    simp only [target]; split
    next h =>
      have hr : k<w := by omega
      have hm : w-1<w := by omega
      simp only [source, eval, shift_valid m .ashr hm]
      change bin .sdiv _ _ = shift m .ashr k ((env i)+((env i).sshiftRight (w-1) &&& _))
      rw [positive_pow_div _ h, shift_valid m .ashr hr, sign_mask_bias _ _ (by omega)]; rfl
    next => rfl

/-- Recognize nodes over SSA registers. Structural comparison with the source
pattern enforces repeated-register, complementary-count, exact-power and
unflagged-operation constraints before replacing anything. -/
def recognize : IR w → Option (Rule w)
  | .inv (.bin .band (.reg i) (.reg j)) => some (.demAnd i j)
  | .inv (.bin .bor (.reg i) (.reg j)) => some (.demOr i j)
  | .bin .add (.bin .add (.reg i) (.lit a)) (.lit b) => some (.assoc i a b)
  | .bin .sub (.reg i) (.bin .band _ (.reg j)) => some (.subMask i j)
  | .bin .bor (.shift .shl k (.reg i)) (.shift .lshr _ _) => some (.rotation i k)
  | .bin .sdiv (.reg i) (.lit d) => some (.division i d.toNat.log2)
  | _ => none

def combine (e : IR w) : IR w :=
  match recognize e with
  | some r => if e = source r then target r else e
  | none => e

theorem optimizer_sound (m : ShiftMode) (env : Nat → BitVec w) (e : IR w) :
    eval m env e = eval m env (combine e) := by
  unfold combine; split
  next r _ =>
    split
    next h => rw [h]; exact rewrite_preserves m env r
    next => rfl
  next => rfl

/-- Emit executable scalar WebAssembly for the unflagged integer IR. Operands
are named SSA inputs. The output pair can be assembled with wat2wasm and
loaded by fcmp_ir_interp::Program::compile. Rewrites preserve values and
arithmetic traps given adequate fuel, but can change instruction counts. -/
private def emitExpr (ty : String) (arity : Nat) : IR w → Option String
  | .reg i => if i<arity then some s!"(local.get {i})" else none
  | .lit v => some s!"({ty}.const {v.toInt})"
  | .inv e => do return s!"({ty}.xor {← emitExpr ty arity e} ({ty}.const -1))"
  | .bin b x y => do
    let op ← match b with
      | .band => some "and" | .bor => some "or" | .bxor => some "xor"
      | .add => some "add" | .sub => some "sub" | .sdiv => some "div_s"
      | .addNsw => none
    return s!"({ty}.{op} {← emitExpr ty arity x} {← emitExpr ty arity y})"
  | .shift op k x => do
    let name := match op with | .shl => "shl" | .lshr => "shr_u" | .ashr => "shr_s"
    return s!"({ty}.{name} {← emitExpr ty arity x} ({ty}.const {k%w}))"
  | .rotl k x => do return s!"({ty}.rotl {← emitExpr ty arity x} ({ty}.const {k%w}))"

def emitPair (arity index : Nat) (e : IR w) : Option String := do
  let ty ← match w with | 32 => some "i32" | 64 => some "i64" | _ => none
  let params := String.join (List.replicate arity s!" (param {ty})")
  let before ← emitExpr ty arity e
  let after ← emitExpr ty arity (combine e)
  return s!"(func (export \"before{index}\"){params} (result {ty}) {before})\n(func (export \"after{index}\"){params} (result {ty}) {after})"

/-- The guarded matcher preserves the source's endpoint behavior under both
shift policies. For WebAssembly a width-sized shift masks to zero; the
strict IR's same shift poisons. -/
theorem rotation_zero_wasm (x : BitVec 32) :
    eval .wasm (fun _ => x) (source (.rotation 0 0)) = .ok x := by
  change Except.ok ((x <<< (0%32)) ||| (x >>> (32%32))) = _
  simp

theorem rotation_zero_strict (x : BitVec 32) :
    eval .strict (fun _ => x) (source (.rotation 0 0)) = .error .poison := rfl
theorem rotation_zero_strict64 (x : BitVec 64) :
    eval .strict (fun _ => x) (source (.rotation 0 0)) = .error .poison := rfl

theorem signed_shift_needs_bias :
    bin .sdiv ((-3) : BitVec 32) 2 = .ok (-1) ∧
    shift .wasm .ashr 1 ((-3) : BitVec 32) = .ok (-2) := ⟨rfl,rfl⟩

theorem signed_division_traps :
    bin .sdiv (BitVec.intMin 64) (-1) = .error .signedOverflow ∧
    bin .sdiv (9 : BitVec 32) 0 = .error .divideByZero := ⟨rfl,rfl⟩

theorem top_power_is_negative :
    bin .sdiv (BitVec.intMin 32) (BitVec.ofInt 32 ((2:Int)^31)) = .ok 1 ∧
    biasShift (BitVec.intMin 32) 31 = -1 := ⟨rfl,rfl⟩

theorem flagged_reassociation_changes_poison :
    eval .wasm (fun _ => (2147483647 : BitVec 32)) (.bin .addNsw (.bin .addNsw (.reg 0) (.lit 1)) (.lit (-1))) = .error .poison ∧
    eval .wasm (fun _ => (2147483647 : BitVec 32)) (.bin .addNsw (.reg 0) (.lit (1 + (-1)))) = .ok 2147483647 := ⟨rfl,rfl⟩

theorem mismatched_register_and_shift_are_rejected :
    let mask : IR 32 := .bin .sub (.reg 0) (.bin .band (.reg 1) (.reg 2))
    let rot : IR 64 := .bin .bor (.shift .shl 7 (.reg 0)) (.shift .lshr 58 (.reg 0))
    combine mask = mask ∧ combine rot = rot := ⟨rfl,rfl⟩

theorem actual_rewrites_fire :
    let rs : List (Rule 32) := [.demAnd 0 1,.demOr 0 1,.assoc 0 1 2,.subMask 0 1,.rotation 0 17,.division 0 4]
    rs.all (fun r => decide (combine (source r) = target r ∧ target r ≠ source r)) = true := by decide +kernel

theorem deMorgan_and32 (x y : BitVec 32) : ~~~(x &&& y) = ~~~x ||| ~~~y := deMorgan_and _ _
theorem deMorgan_or32 (x y : BitVec 32) : ~~~(x ||| y) = ~~~x &&& ~~~y := deMorgan_or _ _
theorem reassoc_wrapping32 (x a b : BitVec 32) : x+a+b = x+(a+b) := reassoc_wrapping _ _ _
theorem subtract_intersection32 (x y : BitVec 32) : x-(x &&& y) = x &&& ~~~y := subtract_intersection _ _
theorem rotate_in_range32 (x : BitVec 32) (k : Nat) (h : 0<k ∧ k<32) : (x <<< k) ||| (x >>> (32-k)) = x.rotateLeft k := rotate_in_range _ _ h.2
theorem sdiv_pow2_32 (x : BitVec 32) (k : Nat) (h : k+1<32) : x.sdiv (BitVec.ofInt 32 ((2:Int)^k)) = biasShift x k := sdiv_pow2 _ _ h
theorem known_and32 {a b : KnownBits 32} (ha : a.contains x) (hb : b.contains y) : (a.band b).contains (x &&& y) := known_and ha hb
theorem known_or32 {a b : KnownBits 32} (ha : a.contains x) (hb : b.contains y) : (a.bor b).contains (x ||| y) := known_or ha hb
theorem known_xor32 {a b : KnownBits 32} (ha : a.contains x) (hb : b.contains y) : (a.bxor b).contains (x ^^^ y) := known_xor ha hb
theorem deMorgan_and64 (x y : BitVec 64) : ~~~(x &&& y) = ~~~x ||| ~~~y := deMorgan_and _ _
theorem deMorgan_or64 (x y : BitVec 64) : ~~~(x ||| y) = ~~~x &&& ~~~y := deMorgan_or _ _
theorem reassoc_wrapping64 (x a b : BitVec 64) : x+a+b = x+(a+b) := reassoc_wrapping _ _ _
theorem subtract_intersection64 (x y : BitVec 64) : x-(x &&& y) = x &&& ~~~y := subtract_intersection _ _
theorem rotate_in_range64 (x : BitVec 64) (k : Nat) (h : 0<k ∧ k<64) : (x <<< k) ||| (x >>> (64-k)) = x.rotateLeft k := rotate_in_range _ _ h.2
theorem sdiv_pow2_64 (x : BitVec 64) (k : Nat) (h : k+1<64) : x.sdiv (BitVec.ofInt 64 ((2:Int)^k)) = biasShift x k := sdiv_pow2 _ _ h
theorem known_and64 {a b : KnownBits 64} (ha : a.contains x) (hb : b.contains y) : (a.band b).contains (x &&& y) := known_and ha hb
theorem known_or64 {a b : KnownBits 64} (ha : a.contains x) (hb : b.contains y) : (a.bor b).contains (x ||| y) := known_or ha hb
theorem known_xor64 {a b : KnownBits 64} (ha : a.contains x) (hb : b.contains y) : (a.bxor b).contains (x ^^^ y) := known_xor ha hb

#print axioms trunc_bias
#print axioms sign_mask_bias
#print axioms positive_pow_div
#print axioms deMorgan_and
#print axioms deMorgan_or
#print axioms reassoc_wrapping
#print axioms subtract_intersection
#print axioms rotate_in_range
#print axioms sdiv_pow2
#print axioms sign_mask
#print axioms known_and
#print axioms known_or
#print axioms known_xor
#print axioms shift_valid
#print axioms rewrite_preserves
#print axioms optimizer_sound
#print axioms rotation_zero_wasm
#print axioms rotation_zero_strict
#print axioms rotation_zero_strict64
#print axioms signed_shift_needs_bias
#print axioms signed_division_traps
#print axioms top_power_is_negative
#print axioms flagged_reassociation_changes_poison
#print axioms mismatched_register_and_shift_are_rejected
#print axioms actual_rewrites_fire
#print axioms deMorgan_and32
#print axioms deMorgan_or32
#print axioms reassoc_wrapping32
#print axioms subtract_intersection32
#print axioms rotate_in_range32
#print axioms sdiv_pow2_32
#print axioms known_and32
#print axioms known_or32
#print axioms known_xor32
#print axioms deMorgan_and64
#print axioms deMorgan_or64
#print axioms reassoc_wrapping64
#print axioms subtract_intersection64
#print axioms rotate_in_range64
#print axioms sdiv_pow2_64
#print axioms known_and64
#print axioms known_or64
#print axioms known_xor64
end InstCombineBitVecSoundness
