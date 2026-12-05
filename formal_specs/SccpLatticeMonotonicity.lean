import Init

namespace SccpLatticeMonotonicity

/-- SCCP information loss order. Top means no observed value, Bot means overdefined. -/
inductive ValLat (α : Type u) where
  | Top
  | Const (value : α)
  | Bot
  deriving DecidableEq

open ValLat

def le : ValLat α → ValLat α → Prop
  | Top, _ => True
  | _, Bot => True
  | Const x, Const y => x = y
  | _, _ => False

instance : LE (ValLat α) := ⟨le⟩

theorem refl (x : ValLat α) : x ≤ x := by
  cases x <;> simp [LE.le, le]

theorem trans (x y z : ValLat α) : x ≤ y → y ≤ z → x ≤ z := by
  cases x <;> cases y <;> cases z <;> simp_all [LE.le, le]

theorem antisymm (x y : ValLat α) : x ≤ y → y ≤ x → x = y := by
  cases x <;> cases y <;> simp_all [LE.le, le]

instance : Std.IsPartialOrder (ValLat α) where
  le_refl := refl
  le_trans := trans
  le_antisymm := antisymm

theorem top_le (v : ValLat α) : Top ≤ v := by cases v <;> trivial
theorem le_bot (v : ValLat α) : v ≤ Bot := by cases v <;> trivial

/-- Conventional SCCP meet. It is a least upper bound in the declared order. -/
def meet [DecidableEq α] : ValLat α → ValLat α → ValLat α
  | Top, b => b
  | a, Top => a
  | Const x, Const y => if x = y then Const x else Bot
  | _, _ => Bot

theorem distinct_constants [DecidableEq α] (x y : α) (h : x ≠ y) :
    meet (Const x) (Const y) = Bot := by simp [meet, h]

theorem left_le_meet [DecidableEq α] (a b : ValLat α) : a ≤ meet a b := by
  cases a <;> cases b <;> simp [meet, top_le, le_bot]
  split <;> simp_all [le_bot]

theorem meet_comm [DecidableEq α] (a b : ValLat α) : meet a b = meet b a := by
  cases a <;> cases b <;> simp [meet, eq_comm]
  split <;> simp_all

theorem right_le_meet [DecidableEq α] (a b : ValLat α) : b ≤ meet a b := by
  rw [meet_comm]; exact left_le_meet _ _

theorem meet_le [DecidableEq α] (a b c : ValLat α) (ha : a ≤ c) (hb : b ≤ c) :
    meet a b ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all [LE.le, le, meet]
  split <;> trivial

theorem meet_idem [DecidableEq α] (a : ValLat α) : meet a a = a :=
  antisymm _ _ (meet_le _ _ _ (refl _) (refl _)) (left_le_meet _ _)

theorem meet_assoc [DecidableEq α] (a b c : ValLat α) :
    meet (meet a b) c = meet a (meet b c) := by
  apply antisymm
  · apply meet_le
    · exact meet_le _ _ _ (left_le_meet _ _)
        (trans _ _ _ (left_le_meet b c) (right_le_meet a (meet b c)))
    · exact trans _ _ _ (right_le_meet b c) (right_le_meet a (meet b c))
  · apply meet_le
    · exact trans _ _ _ (left_le_meet a b) (left_le_meet (meet a b) c)
    · exact meet_le _ _ _
        (trans _ _ _ (right_le_meet a b) (left_le_meet (meet a b) c)) (right_le_meet _ _)

def height : ValLat α → Nat
  | Top => 0
  | Const _ => 1
  | Bot => 2

theorem height_bounded (v : ValLat α) : height v ≤ 2 := by cases v <;> simp [height]

theorem strict_height (a b : ValLat α) (h : a ≤ b) (hne : a ≠ b) :
    height a < height b := by
  cases a <;> cases b <;> simp_all [LE.le, le, height]

theorem no_three_strict (a b c d : ValLat α) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) : False := by
  have h₁ := strict_height _ _ ab hab
  have h₂ := strict_height _ _ bc hbc
  have h₃ := strict_height _ _ cd hcd
  have h₄ := height_bounded d
  omega

inductive Outcome (α : Type u) where
  | value (v : α)
  | trap

def abstractOutcome : Outcome α → ValLat α
  | .value v => Const v
  | .trap => Bot

/-- Operand order matches the binary folder's left-to-right short circuit. -/
def transfer (op : α → β → Outcome γ) : ValLat α → ValLat β → ValLat γ
  | Top, _ => Top
  | Bot, _ => Bot
  | Const _, Top => Top
  | Const _, Bot => Bot
  | Const a, Const b => abstractOutcome (op a b)

theorem transfer_left (op : α → β → Outcome γ) (a a' : ValLat α) (b : ValLat β)
    (h : a ≤ a') : transfer op a b ≤ transfer op a' b := by
  cases a <;> cases a' <;> cases b <;> simp_all [LE.le, le, transfer]
  · exact refl _
  · exact le_bot _

theorem transfer_right (op : α → β → Outcome γ) (a : ValLat α) (b b' : ValLat β)
    (h : b ≤ b') : transfer op a b ≤ transfer op a b' := by
  cases a <;> cases b <;> cases b' <;> simp_all [LE.le, le, transfer]
  · exact refl _
  · exact le_bot _

theorem transfer_monotone (op : α → β → Outcome γ) (a a' : ValLat α) (b b' : ValLat β)
    (ha : a ≤ a') (hb : b ≤ b') : transfer op a b ≤ transfer op a' b' :=
  trans _ _ _ (transfer_left op a a' b ha) (transfer_right op a' b b' hb)

def represents : ValLat α → α → Prop
  | Top, _ => False
  | Const x, y => x = y
  | Bot, _ => True

def admits : ValLat α → Outcome α → Prop
  | Top, _ => False
  | Bot, _ => True
  | Const x, o => o = .value x

theorem represents_mono (a b : ValLat α) (v : α) (hab : a ≤ b) (h : represents a v) :
    represents b v := by cases a <;> cases b <;> simp_all [represents, LE.le, le]

theorem abstract_sound (o : Outcome α) : admits (abstractOutcome o) o := by
  cases o <;> simp [abstractOutcome, admits]

theorem transfer_sound (op : α → β → Outcome γ) (a : ValLat α) (b : ValLat β)
    (x : α) (y : β) (hx : represents a x) (hy : represents b y) :
    admits (transfer op a b) (op x y) := by
  cases a <;> cases b <;> simp_all [represents, transfer, admits]
  exact abstract_sound _

theorem const_rewrite_sound (op : α → β → Outcome γ) (a : ValLat α) (b : ValLat β)
    (x : α) (y : β) (c : γ) (hx : represents a x) (hy : represents b y)
    (h : transfer op a b = Const c) : op x y = .value c := by
  have ho := transfer_sound op a b x y hx hy
  rwa [h] at ho

/-- Reachability belongs to the edge and is independent of its operand lattice. -/
structure Edge (α : Type u) where
  executable : Bool
  operand : ValLat α

def joinEdges [DecidableEq α] : List (Edge α) → ValLat α
  | [] => Top
  | e :: rest => if e.executable then meet e.operand (joinEdges rest) else joinEdges rest

theorem live_operand_le [DecidableEq α] (es : List (Edge α)) (e : Edge α)
    (hm : e ∈ es) (hl : e.executable = true) : e.operand ≤ joinEdges es := by
  induction es with
  | nil => cases hm
  | cons f fs ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst f; simp [joinEdges, hl, left_le_meet]
    · cases hf : f.executable with
      | false => simpa [joinEdges, hf] using ih h
      | true =>
        simpa [joinEdges, hf] using (trans _ _ _ (ih h) (right_le_meet f.operand (joinEdges fs)))

theorem selected_edge_sound [DecidableEq α] (es : List (Edge α)) (e : Edge α) (v : α)
    (hm : e ∈ es) (hl : e.executable = true) (hv : represents e.operand v) :
    represents (joinEdges es) v := represents_mono _ _ _ (live_operand_le es e hm hl) hv

theorem dead_edge_ignored [DecidableEq α] (v : α) :
    joinEdges [⟨false, Bot⟩, ⟨true, Const v⟩] = Const v := rfl

/-- Successful evaluations in a value-flow graph. A phi step selects a concretely
taken edge; abstract executability is permitted to overapproximate this relation. -/
inductive Eval (seed : ι → α → Prop) (taken : ι → ι → Prop)
    (binary : ι → ι → ι → (α → α → Outcome α) → Prop) : ι → α → Prop where
  | input : seed n x → Eval seed taken binary n x
  | phi : taken p n → Eval seed taken binary p x → Eval seed taken binary n x
  | applyOp : binary p q n op → Eval seed taken binary p x → Eval seed taken binary q y →
      op x y = .value z → Eval seed taken binary n z

theorem postfixpoint_sound (state : ι → ValLat α) (enabled : ι → ι → Prop)
    (seed : ι → α → Prop) (taken : ι → ι → Prop)
    (binary : ι → ι → ι → (α → α → Outcome α) → Prop)
    (initial : ∀ n x, seed n x → represents (state n) x)
    (covered : ∀ p n, taken p n → enabled p n)
    (edgeClosed : ∀ p n, enabled p n → state p ≤ state n)
    (opClosed : ∀ p q n op, binary p q n op → transfer op (state p) (state q) ≤ state n)
    (ev : Eval seed taken binary n x) : represents (state n) x := by
  induction ev with
  | input h => exact initial _ _ h
  | phi e _ ih => exact represents_mono _ _ _ (edgeClosed _ _ (covered _ _ e)) ih
  | @applyOp p q n op x y z h _ _ result lhs rhs =>
    apply represents_mono _ _ _ (opClosed _ _ _ _ h)
    have ho := transfer_sound op _ _ _ _ lhs rhs
    rw [result] at ho
    generalize transfer op (state p) (state q) = v at ho ⊢
    cases v <;> simp_all [admits, represents]

end SccpLatticeMonotonicity
