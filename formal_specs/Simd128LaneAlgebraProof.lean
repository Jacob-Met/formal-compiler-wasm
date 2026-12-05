import Init.Data.BitVec.Lemmas
import Init.Data.List.OfFn

namespace Simd128LaneAlgebraProof

abbrev V128 := BitVec 128
abbrev Byte := BitVec 8
abbrev Lane := Fin 16
/-- A validated i8x16.shuffle immediate has exactly sixteen selectors below 32. -/
abbrev Mask := Lane → Fin 32

/-- Opcode 0x52: operands in the same order as fcmp_instr_simd128/src/scalar.rs. -/
def bitselect (a b m : V128) : V128 := (a &&& m) ||| (b &&& ~~~m)

theorem bitselect_xor (a b m : BitVec 128) :
    (a &&& m) ||| (b &&& ~~~m) = b ^^^ ((a ^^^ b) &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl

/-- Pure SSA expressions for Wasm SIMD subopcodes 0x52, 0x51 and 0x4e.
    Register references let the xor lowering reuse its second operand. -/
inductive Expr where
  | reg (id : Nat)
  | select (a b m : Expr)
  | xor (a b : Expr)
  | and (a b : Expr)

def eval (env : Nat → V128) : Expr → V128
  | .reg i => env i
  | .select a b m => bitselect (eval env a) (eval env b) (eval env m)
  | .xor a b => eval env a ^^^ eval env b
  | .and a b => eval env a &&& eval env b

def lowerRoot : Expr → Expr
  | .select a b m => .xor b (.and (.xor a b) m)
  | op => op

theorem lower_bitselect_correct (env : Nat → V128) (e : Expr) :
    eval env e = eval env (lowerRoot e) := by
  cases e with
  | select a b m => exact bitselect_xor _ _ _
  | reg _ | xor _ _ | and _ _ => rfl

theorem mixed_mask_regression : bitselect 255 0 1 = 1 ∧ (1#8).msb = false := by decide

/-- Lane 0 occupies bits 0..7 of the little-endian u128. -/
def lane (v : V128) (i : Lane) : Byte := v.extractLsb' (8*i.val) 8

def pack (f : Lane → Byte) : V128 :=
  let bits := List.ofFn (fun k : Fin 128 =>
    (f ⟨k.val/8, by omega⟩).getLsbD (k.val%8))
  (BitVec.ofBoolListLE bits).cast (List.length_ofFn)

theorem lane_pack (f : Lane → Byte) (i : Lane) : lane (pack f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hh : 8 * i.val + j < 128 := by omega
  simp only [lane, pack, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hh)]
  simp only [Option.getD_some, List.getElem_ofFn]
  have hd : (8 * i.val + j) / 8 = i.val := by omega
  have hm : (8 * i.val + j) % 8 = j := by omega
  simp [hd, hm]

theorem pack_lane (v : V128) : pack (lane v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h : k % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hk)]
  simp only [List.getElem_ofFn, Option.getD_some, lane, BitVec.getLsbD_extractLsb', h, decide_true,
    Bool.true_and]
  rw [show 8*(k/8)+k%8=k by omega]

/-- The two 16-byte operands are concatenated in input order, with repetitions permitted. -/
def select {α : Type} (j : Fin 32) (a b : Lane → α) : α :=
  if h : j.val < 16 then a ⟨j.val,h⟩ else b ⟨j.val-16,by omega⟩

def shuffle (a b : V128) (m : Mask) : V128 := pack (fun i => select (m i) (lane a) (lane b))

theorem lane_shuffle (a b : V128) (m : Mask) (i : Lane) :
    lane (shuffle a b m) i = select (m i) (lane a) (lane b) := lane_pack _ _

def compose (p q r : Mask) : Mask := fun i => select (r i) p q

/-- Fuse two predecessor shuffles over the same inputs into one legal immediate. -/
theorem shuffle_composition (a b : V128) (p q r : Mask) :
    shuffle (shuffle a b p) (shuffle a b q) r = shuffle a b (compose p q r) := by
  unfold shuffle
  apply congrArg pack
  funext i
  simp only [compose,select]
  split <;> simp [lane_pack]

theorem compose_associative (a b p q r : Mask) :
    compose (compose a b p) (compose a b q) r = compose a b (compose p q r) := by
  funext i
  simp only [compose,select]
  split <;> rfl

/-- Splat and shuffle use the same low-to-high packing convention. -/
def splat (x : Byte) : V128 := x.replicate 16

/-- The same extraction law covers the four integer lane widths 8, 16, 32 and 64. -/
theorem extract_splat {w n : Nat} (x : BitVec w) (i : Fin n) :
    (x.replicate n).extractLsb' (w*i.val) w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have bound := Nat.mul_le_mul_left w (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at bound
  have h : w*i.val+j < w*n := by omega
  have hm : (w*i.val+j)%w=j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_replicate,hj,h,decide_true,
    Bool.true_and,hm]

theorem lane_splat (x : Byte) (i : Lane) : lane (splat x) i = x := extract_splat x i

theorem splat_from_shuffle (a : V128) (j : Lane) :
    shuffle a a (fun _ => ⟨j.val,by omega⟩) = splat (lane a j) := by
  rw [← pack_lane (splat _)]
  apply congrArg pack
  funext i
  simp [select, j.isLt, lane_splat]

/-- Repeated selectors and both cross-register boundaries, in little-endian byte order. -/
theorem boundary_selector_regression :
    let a : V128 := 0x4A000000000000000000000000000019
    let b : V128 := 0x8B000000000000000000000000000073
    let m : Mask := fun i => if i.val % 4 = 0 then 31 else if i.val % 4 = 1 then 0
                             else if i.val % 4 = 2 then 16 else 15
    let v := shuffle a b m
    lane v 0 = 0x8B ∧ lane v 4 = 0x8B ∧ lane v 5 = 0x19 ∧
      lane v 10 = 0x73 ∧ lane v 15 = 0x4A := by
  dsimp only
  simp only [lane_shuffle]
  decide

end Simd128LaneAlgebraProof
