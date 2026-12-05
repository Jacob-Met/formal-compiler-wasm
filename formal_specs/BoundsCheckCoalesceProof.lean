import Init

/-! Bounds-check coalescing for memory32. Offsets and SSA indices are unsigned
32-bit words; widen each operand before adding. A guard checks the exclusive
end, permitting an access ending exactly at the current byte length. -/
namespace BoundsCheckCoalesceProof

abbrev Index := BitVec 32
abbrev Size := BitVec 64
abbrev Byte := BitVec 8

def zext64 (x : Index) : Size := x.zeroExtend 64
def start (idx off : Index) : Size := zext64 idx + zext64 off
def exclusiveEnd (idx off : Index) (w : Size) : Size := start idx off + w
def extent (off : Index) (w : Size) : Size := zext64 off + w
def guard (idx off : Index) (w len : Size) : Bool := (exclusiveEnd idx off w).ule len
def wasmMax : Size := 4294967296

theorem zext_exact (x : Index) : (zext64 x).toNat = x.toNat :=
  BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)

theorem start_exact (idx off : Index) : (start idx off).toNat = idx.toNat + off.toNat := by
  have hi := idx.isLt
  have ho := off.isLt
  change idx.toNat < 4294967296 at hi
  change off.toNat < 4294967296 at ho
  unfold start
  rw [BitVec.toNat_add_of_lt, zext_exact, zext_exact]
  rw [zext_exact, zext_exact]
  change idx.toNat + off.toNat < 18446744073709551616
  omega

theorem extent_exact (off : Index) (w : Size) (hw : w.ule 16) :
    (extent off w).toNat = off.toNat + w.toNat := by
  have h := BitVec.ule_iff_toNat_le.mp hw
  change w.toNat ≤ 16 at h
  have ho := off.isLt
  change off.toNat < 4294967296 at ho
  unfold extent
  rw [BitVec.toNat_add_of_lt, zext_exact]
  rw [zext_exact]
  change off.toNat + w.toNat < 18446744073709551616
  omega

theorem exclusiveEnd_exact (idx off : Index) (w : Size) (hw : w.ule 16) :
    (exclusiveEnd idx off w).toNat = idx.toNat + off.toNat + w.toNat := by
  have h := BitVec.ule_iff_toNat_le.mp hw
  change w.toNat ≤ 16 at h
  have hi := idx.isLt
  have ho := off.isLt
  change idx.toNat < 4294967296 at hi
  change off.toNat < 4294967296 at ho
  unfold exclusiveEnd
  rw [BitVec.toNat_add_of_lt, start_exact]
  rw [start_exact]
  change idx.toNat + off.toNat + w.toNat < 18446744073709551616
  omega

/-- Width and monotone-growth assumptions are machine comparisons. This
stronger arithmetic result even works above the Wasm memory32 byte limit. -/
theorem subsume (idx off₁ off₂ : Index) (w₁ w₂ mem₁ mem₂ : Size)
    (hw₁ : w₁.ule 16) (hw₂ : w₂.ule 16)
    (first : (exclusiveEnd idx off₁ w₁).ule mem₁)
    (smaller : (extent off₂ w₂).ule (extent off₁ w₁))
    (grow : mem₁.ule mem₂) : (exclusiveEnd idx off₂ w₂).ule mem₂ := by
  have h₁ := BitVec.ule_iff_toNat_le.mp first
  have h₂ := BitVec.ule_iff_toNat_le.mp smaller
  have h₃ := BitVec.ule_iff_toNat_le.mp grow
  rw [exclusiveEnd_exact _ _ _ hw₁] at h₁
  rw [extent_exact _ _ hw₂, extent_exact _ _ hw₁] at h₂
  apply BitVec.ule_iff_toNat_le.mpr
  rw [exclusiveEnd_exact _ _ _ hw₂]
  omega

/-- The contract includes the physical cap and the no-wrap witnesses for *both* accesses. -/
theorem boundsCheckSubsumption (idx off₁ off₂ : Index) (w₁ w₂ mem₁ mem₂ : Size)
    (hw₁ : w₁.ule 16) (hw₂ : w₂.ule 16)
    (first : (exclusiveEnd idx off₁ w₁).ule mem₁)
    (smaller : (extent off₂ w₂).ule (extent off₁ w₁))
    (grow : mem₁.ule mem₂) (cap : mem₂.ule wasmMax) :
    (exclusiveEnd idx off₂ w₂).ule mem₂ ∧
    (exclusiveEnd idx off₁ w₁).toNat = idx.toNat + off₁.toNat + w₁.toNat ∧
    (exclusiveEnd idx off₂ w₂).toNat = idx.toNat + off₂.toNat + w₂.toNat ∧
    idx.toNat + off₂.toNat + w₂.toNat ≤ 4294967296 := by
  have ok := subsume idx off₁ off₂ w₁ w₂ mem₁ mem₂ hw₁ hw₂ first smaller grow
  refine ⟨ok, exclusiveEnd_exact _ _ _ hw₁, exclusiveEnd_exact _ _ _ hw₂, ?_⟩
  have h := BitVec.ule_iff_toNat_le.mp ok
  rw [exclusiveEnd_exact _ _ _ hw₂] at h
  exact Nat.le_trans h (BitVec.ule_iff_toNat_le.mp cap)

/-- Direct counterpart of fcmp_interp_mem::LinearMemory::address: short
circuit before unsigned subtraction, then compare width to remaining bytes. -/
def runtimeGuard (idx off : Index) (w len : Size) : Bool :=
  (start idx off).ule len && w.ule (len - start idx off)

theorem runtimeGuard_correct (idx off : Index) (w len : Size) (hw : w.ule 16) :
    runtimeGuard idx off w len = true ↔ guard idx off w len = true := by
  simp only [runtimeGuard, guard, Bool.and_eq_true, BitVec.ule_iff_toNat_le]
  rw [exclusiveEnd_exact _ _ _ hw]
  constructor
  · rintro ⟨hs, hr⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hs)] at hr
    rw [start_exact] at hs hr
    omega
  · intro h
    have hs : (start idx off).toNat ≤ len.toNat := by rw [start_exact]; omega
    refine ⟨hs, ?_⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hs), start_exact]
    omega

/-- Separate machine carry flags for all additions used by the comparison. -/
theorem noWrap (idx off : Index) (w : Size) (hw : w.ule 16) :
    (zext64 idx).uaddOverflow (zext64 off) = false ∧
    (start idx off).uaddOverflow w = false ∧ (zext64 off).uaddOverflow w = false := by
  have hi := idx.isLt
  have ho := off.isLt
  have h := BitVec.ule_iff_toNat_le.mp hw
  change idx.toNat < 4294967296 at hi
  change off.toNat < 4294967296 at ho
  change w.toNat ≤ 16 at h
  simp only [BitVec.uaddOverflow, zext_exact, start_exact, decide_eq_false_iff_not]
  change ¬ idx.toNat + off.toNat ≥ 18446744073709551616 ∧
    ¬ idx.toNat + off.toNat + w.toNat ≥ 18446744073709551616 ∧
    ¬ off.toNat + w.toNat ≥ 18446744073709551616
  omega

/-- The Rust interpreter stores page counts, returning the old count on success
and a failure sentinel without a length update on failure. -/
def growPages (pages delta maximum : Nat) : Nat :=
  if pages + delta ≤ maximum then pages + delta else pages
def byteLength (pages : Nat) : Size := BitVec.ofNat 64 (pages * 65536)

theorem grow_memory32 (pages delta maximum : Nat) (h : pages ≤ maximum) (cap : maximum ≤ 65536) :
    (byteLength pages).ule (byteLength (growPages pages delta maximum)) ∧
    (byteLength (growPages pages delta maximum)).ule wasmMax := by
  have limits : pages ≤ growPages pages delta maximum ∧ growPages pages delta maximum ≤ maximum := by
    unfold growPages; split <;> omega
  have exactBytes (n : Nat) (hn : n ≤ 65536) : (byteLength n).toNat = n * 65536 := by
    rw [byteLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    change n * 65536 < 18446744073709551616
    omega
  have hp := exactBytes pages (Nat.le_trans h cap)
  have hg := exactBytes (growPages pages delta maximum) (Nat.le_trans limits.2 cap)
  simp only [BitVec.ule_iff_toNat_le, hp, hg]
  change _ ∧ _ ≤ 4294967296
  omega

structure Site where
  memory : Nat
  ssa : Nat
  off : Index
  width : Size
  deriving DecidableEq

/-- Executable instruction selection. The caller supplies a fact only on the
normal-success edge of a dominating guard. Operand identity is an SSA value
number in one activation; memory is a linear-memory instance identity. -/
def mayReuse (a b : Site) : Bool :=
  decide (a.memory = b.memory) && decide (a.ssa = b.ssa) &&
    a.width.ule 16 && b.width.ule 16 && (extent b.off b.width).ule (extent a.off a.width)

inductive GuardOp | check | reuse deriving DecidableEq, Repr
def lower (incoming : Option Site) (site : Site) : GuardOp :=
  match incoming with
  | some old => if mayReuse old site then .reuse else .check
  | none => .check

structure Memory where
  len : Size
  byte : Nat → Byte

inductive Flow where
  | next (post : Memory)
  | trapped (reason : Nat) (post : Memory)
  | returned (value : Nat) (post : Memory)

inductive Result (α : Type) where
  | done (value : α) (post : Memory)
  | bounds (unchanged : Memory)
  | trapped (reason : Nat) (post : Memory)
  | returned (value : Nat) (post : Memory)

/-- A byte callback is evaluated only once the check has passed. These
callbacks preserve unmodified bytes and observe writes between the two guards. -/
def loadBytes (w : Size) (m : Memory) (p : Size) : Result (Fin w.toNat → Byte) :=
  .done (fun i => m.byte (p.toNat + i.val)) m

def storeBytes (w : Size) (payload : Nat → Byte) (m : Memory) (p : Size) : Result Unit :=
  .done () { m with byte := fun i =>
    if p.toNat ≤ i ∧ i - p.toNat < w.toNat then payload (i - p.toNat) else m.byte i }

def second (op : GuardOp) (idx : Index) (b : Site) (post : Memory)
    (act : Memory → Size → Result α) : Result α :=
  match op with
  | .reuse => act post (start idx b.off)
  | .check => if runtimeGuard idx b.off b.width post.len then act post (start idx b.off)
              else .bounds post

/-- The between continuation models all intervening effects, including early
returns and exceptions. Its body is reached only after the first check. -/
def execute (optimize : Bool) (values : Nat → Index) (a b : Site) (pre : Memory)
    (between : Memory → Flow) (act : Memory → Size → Result α) : Result α :=
  if runtimeGuard (values a.ssa) a.off a.width pre.len then
    match between pre with
    | .next post => second (if optimize then lower (some a) b else .check) (values b.ssa) b post act
    | .trapped why post => .trapped why post
    | .returned v post => .returned v post
  else .bounds pre

theorem lower_normal (values : Nat → Index) (a b : Site) (pre post : Memory)
    (passed : runtimeGuard (values a.ssa) a.off a.width pre.len)
    (grows : a.memory = b.memory → pre.len.ule post.len)
    (act : Memory → Size → Result α) :
    second (lower (some a) b) (values b.ssa) b post act =
    second .check (values b.ssa) b post act := by
  simp only [lower]
  split
  next h =>
    simp only [mayReuse, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hm, hv⟩, hw₁⟩, hw₂⟩, he⟩ := h
    have base := congrArg values hv
    have h₁ := (runtimeGuard_correct _ _ _ _ hw₁).mp passed
    rw [base] at h₁
    have ok := subsume (values b.ssa) a.off b.off a.width b.width pre.len post.len
      hw₁ hw₂ h₁ he (grows hm)
    have runs := (runtimeGuard_correct _ _ _ _ hw₂).mpr ok
    simp [second, runs]
  next => rfl

/-- Both the trap/return and the memory carried by each outcome are preserved.
The only semantic precondition is monotone byte length for the *same* memory
on normal successors. For WebAssembly growth it follows from grow_memory32. -/
theorem lowering_preserves_execution (values : Nat → Index) (a b : Site) (pre : Memory)
    (between : Memory → Flow) (act : Memory → Size → Result α)
    (monotone : ∀ post, between pre = .next post → a.memory = b.memory → pre.len.ule post.len) :
    execute true values a b pre between act = execute false values a b pre between act := by
  unfold execute
  split
  next h =>
    cases hs : between pre with
    | next post => exact lower_normal values a b pre post h (monotone post hs) act
    | trapped => rfl
    | returned => rfl
  next => rfl

/-- At a join, facts surviving both normal and exceptional predecessors must
agree. An absent, bypassed, or invalidated incoming fact retains the check. -/
def joinFacts (left right : Option Site) : Option Site :=
  if left = right then left else none

theorem joinFact_dominates {left right : Option Site} {a : Site}
    (h : joinFacts left right = some a) : left = some a ∧ right = some a := by
  unfold joinFacts at h
  split at h
  next same => exact ⟨h, same ▸ h⟩
  next => contradiction

/- Executable reference cases for assumptions at individual IR sites. No
native evaluation is used to discharge any proof. -/
namespace Examples
def mem (n : Size) : Memory := ⟨n, fun _ => 0⟩
def readByte (m : Memory) (p : Size) : Result Byte := .done (m.byte p.toNat) m
def observed : Result Byte → Option Byte
  | .done b _ => some b
  | _ => none
def status : Result Byte → Nat
  | .done _ _ => 0 | .bounds _ => 1 | .trapped _ _ => 2 | .returned _ _ => 3
def a : Site := ⟨0, 0, 0, 4⟩
def b : Site := ⟨0, 0, 1, 1⟩

theorem boundary_and_wrap :
    guard 0xffffffff 0 1 wasmMax = true ∧ guard 0xffffffff 0 2 wasmMax = false ∧
    guard 0xffffffff 1 0 wasmMax = true ∧ guard 0xffffffff 1 1 wasmMax = false ∧
    ((0xffffffff : Index) + 1) = 0 ∧ start 0xffffffff 1 = wasmMax := by decide

theorem unrestricted_width_wrap :
    exclusiveEnd 1 0 (0xffffffffffffffff : Size) = 0 ∧
    (start 1 0).uaddOverflow (0xffffffffffffffff : Size) = true := by decide

theorem normal_load_observes_write :
    observed (execute true (fun _ => 0) a b (mem 4)
      (fun m => match storeBytes 1 (fun _ => 0xab) m 1 with
        | .done _ post => .next post | _ => .trapped 7 m) readByte) = some 0xab := by decide

theorem bypass_keeps_check :
    lower (joinFacts (some a) none) b = .check ∧
    status (second (lower none b) 0 b (mem 0) readByte) = 1 ∧
    status (second .reuse 0 b (mem 0) readByte) = 0 := by decide

theorem exceptions_and_returns_propagate :
    status (execute true (fun _ => 0) a b (mem 4) (fun m => .trapped 7 m) readByte) = 2 ∧
    status (execute true (fun _ => 0) a b (mem 4) (fun m => .returned 9 m) readByte) = 3 ∧
    status (execute true (fun _ => 0) a b (mem 0) (fun _ => .next (mem 4)) readByte) = 1 := by decide

theorem changed_ssa_keeps_check :
    lower (some a) {b with ssa := 1} = .check ∧
    status (execute true (fun id => if id = 0 then 0 else 4) a {b with ssa := 1}
      (mem 4) Flow.next readByte) = 1 := by decide

theorem changed_memory_keeps_check :
    lower (some a) {b with memory := 1} = .check ∧
    status (execute true (fun _ => 0) a {b with memory := 1}
      (mem 4) (fun _ => .next (mem 0)) readByte) = 1 := by decide

/-- Deliberately violate monotonicity on an abstract byte store to exhibit the
necessity of the precondition. memory32.grow itself cannot produce this edge. -/
theorem stale_length_counterexample :
    status (execute true (fun _ => 0) a b (mem 4) (fun _ => .next (mem 0)) readByte) = 0 ∧
    status (execute false (fun _ => 0) a b (mem 4) (fun _ => .next (mem 0)) readByte) = 1 := by decide

end Examples

end BoundsCheckCoalesceProof
