import Init

namespace ParallelMoveCycleSoundness

universe u v
variable {Reg : Type u} {Val : Type v} [DecidableEq Reg]

abbrev State (Reg : Type u) (Val : Type v) := Reg → Val

structure Move (Reg : Type u) where
  dst : Reg
  src : Reg

def write (s : State Reg Val) (dst : Reg) (value : Val) : State Reg Val :=
  fun r => if r = dst then value else s r

/-- Machine copies read the current register file. -/
def execute (s : State Reg Val) : List (Move Reg) → State Reg Val
  | [] => s
  | m :: ms => execute (write s m.dst (s m.src)) ms

/-- Simultaneous copies read one pre-move register file. Every destination in
the cycles and leaves-first schedules below occurs once. -/
def parallel (s : State Reg Val) : List (Move Reg) → State Reg Val
  | [] => s
  | m :: ms => fun r => if r = m.dst then s m.src else parallel s ms r

/-- A leaves-first sequence may overwrite a destination once no pending copy
still needs to read it. It also has unique destinations. -/
def LeavesFirst : List (Move Reg) → Prop
  | [] => True
  | m :: ms => (∀ a ∈ ms, a.dst ≠ m.dst ∧ a.src ≠ m.dst) ∧ LeavesFirst ms

theorem execute_untouched (s : State Reg Val) (ms : List (Move Reg)) (r : Reg)
    (h : ∀ a ∈ ms, a.dst ≠ r) : execute s ms r = s r := by
  induction ms generalizing s with
  | nil => rfl
  | cons a ms ih =>
    have hne := h a (List.mem_cons_self ..)
    have htail : ∀ b ∈ ms, b.dst ≠ r := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [execute, ih _ htail]
    simp [write, Ne.symm hne]

theorem parallel_unread (s : State Reg Val) (ms : List (Move Reg)) (d r : Reg)
    (value : Val) (hr : r ≠ d) (h : ∀ a ∈ ms, a.src ≠ d) :
    parallel (write s d value) ms r = parallel s ms r := by
  induction ms with
  | nil => simp [parallel, write, hr]
  | cons a ms ih =>
    have hsrc := h a (List.mem_cons_self ..)
    have ht : ∀ b ∈ ms, b.src ≠ d := fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases hd : r = a.dst
    · simp [parallel, hd, write, hsrc]
    · simpa [parallel, hd] using ih ht

theorem leaves_first_sound (s : State Reg Val) (ms : List (Move Reg))
    (ordered : LeavesFirst ms) (r : Reg) : execute s ms r = parallel s ms r := by
  induction ms generalizing s with
  | nil => rfl
  | cons a ms ih =>
    obtain ⟨h, ht⟩ := ordered
    by_cases hd : r = a.dst
    · subst r
      rw [execute, execute_untouched _ _ _ (fun b hb => (h b hb).1)]
      simp [parallel, write]
    · rw [execute, ih _ ht]
      simpa [parallel, hd] using
        parallel_unread s ms a.dst r (s a.src) hd (fun b hb => (h b hb).2)

/-- Moves h ← next, ..., last ← terminal. An ordinary cycle uses h as
terminal. Its physical schedule substitutes the saved scratch register. -/
def chain (h : Reg) : List Reg → Reg → List (Move Reg)
  | [], terminal => [⟨h, terminal⟩]
  | n :: tail, terminal => ⟨h, n⟩ :: chain n tail terminal

omit [DecidableEq Reg] in
/-- Independent edge-list specification. Zip pairs each destination with the
next register, then closes the cycle using the supplied final source. -/
theorem chain_is_zip (h terminal : Reg) (tail : List Reg) :
    chain h tail terminal = List.zipWith Move.mk (h :: tail) (tail ++ [terminal]) := by
  induction tail generalizing h with
  | nil => rfl
  | cons n rest ih =>
    change (⟨h, n⟩ : Move Reg) :: chain n rest terminal =
      ⟨h, n⟩ :: List.zipWith Move.mk (n :: rest) (rest ++ [terminal])
    rw [ih]

omit [DecidableEq Reg] in
theorem chain_wires (h terminal : Reg) (tail : List Reg) (m : Move Reg)
    (hm : m ∈ chain h tail terminal) :
    m.dst ∈ h :: tail ∧ (m.src ∈ tail ∨ m.src = terminal) := by
  induction tail generalizing h with
  | nil =>
    simp only [chain, List.mem_singleton] at hm
    subst m
    simp
  | cons n tail ih =>
    simp only [chain, List.mem_cons] at hm
    rcases hm with heq | rest
    · subst m; simp
    · obtain ⟨hd,hs⟩ := ih n rest
      refine ⟨List.mem_cons_of_mem _ hd, ?_⟩
      exact hs.elim (fun t => Or.inl (List.mem_cons_of_mem _ t)) Or.inr

omit [DecidableEq Reg] in
theorem chain_leaves_first (h scratch : Reg) (tail : List Reg)
    (distinct : (h :: tail).Nodup) (fresh : scratch ∉ h :: tail) :
    LeavesFirst (chain h tail scratch) := by
  induction tail generalizing h with
  | nil => simp [chain, LeavesFirst]
  | cons n tail ih =>
    have hh := (List.nodup_cons.mp distinct).1
    have hn := (List.nodup_cons.mp distinct).2
    refine ⟨?_, ih n hn (fun t => fresh (List.mem_cons_of_mem _ t))⟩
    intro m hm
    obtain ⟨hd,hs⟩ := chain_wires n scratch tail m hm
    constructor
    · intro e
      change m.dst = h at e
      exact hh (e ▸ hd)
    · intro e
      change m.src = h at e
      rcases hs with inside | last
      · exact hh (List.mem_cons_of_mem _ (e ▸ inside))
      · exact fresh (List.mem_cons.mpr (Or.inl (last.symm.trans e)))

theorem saved_snapshot (s : State Reg Val) (first h scratch : Reg) (tail : List Reg)
    (fresh : scratch ∉ h :: tail) (r : Reg) :
    parallel (write s scratch (s first)) (chain h tail scratch) r =
      if r = scratch then s first else parallel s (chain h tail first) r := by
  induction tail generalizing h with
  | nil =>
    have hs : h ≠ scratch := fun e => fresh (List.mem_cons.mpr (Or.inl e.symm))
    by_cases hr : r = h
    · subst r; simp [chain, parallel, write, hs]
    · simp [chain, parallel, write, hr]
  | cons n tail ih =>
    have hs : h ≠ scratch := fun e => fresh (List.mem_cons.mpr (Or.inl e.symm))
    have ft : scratch ∉ n :: tail := fun t => fresh (List.mem_cons_of_mem _ t)
    have ns : n ≠ scratch := fun e => ft (List.mem_cons.mpr (Or.inl e.symm))
    by_cases hr : r = h
    · subst r; simp [chain, parallel, write, hs, ns]
    · simpa [chain, parallel, hr] using ih n ft

def cycle : List Reg → List (Move Reg)
  | [] => []
  | h :: tail => chain h tail h

omit [DecidableEq Reg] in
theorem cycle_is_simultaneous_rotation (h : Reg) (tail : List Reg) :
    cycle (h :: tail) = List.zipWith Move.mk (h :: tail) (tail ++ [h]) :=
  chain_is_zip h h tail

def sequentialize (scratch : Reg) : List Reg → List (Move Reg)
  | [] => []
  | h :: tail => ⟨scratch, h⟩ :: chain h tail scratch

/-- Exact final state, including the scratch clobber, for every nonempty cycle.
No finiteness, word-size, or two-register restriction is imposed. -/
theorem cycle_final_state (s : State Reg Val) (h scratch : Reg) (tail : List Reg)
    (distinct : (h :: tail).Nodup) (fresh : scratch ∉ h :: tail) (r : Reg) :
    execute s (sequentialize scratch (h :: tail)) r =
      if r = scratch then s h else parallel s (cycle (h :: tail)) r := by
  change execute (write s scratch (s h)) (chain h tail scratch) r = _
  rw [leaves_first_sound _ _ (chain_leaves_first h scratch tail distinct fresh)]
  exact saved_snapshot s h h scratch tail fresh r

theorem cycle_sound (s : State Reg Val) (registers : List Reg) (scratch r : Reg)
    (distinct : registers.Nodup) (fresh : scratch ∉ registers) (live : r ≠ scratch) :
    execute s (sequentialize scratch registers) r = parallel s (cycle registers) r := by
  cases registers with
  | nil => rfl
  | cons h tail => simpa [live] using cycle_final_state s h scratch tail distinct fresh r

theorem parallel_untouched (s : State Reg Val) (ms : List (Move Reg)) (r : Reg)
    (h : ∀ a ∈ ms, a.dst ≠ r) : parallel s ms r = s r := by
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    have hn := Ne.symm (h a (List.mem_cons_self ..))
    simpa [parallel, hn] using ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem cycle_preserves_scratch_in_spec (s : State Reg Val) (h scratch : Reg) (tail : List Reg)
    (fresh : scratch ∉ h :: tail) : parallel s (cycle (h :: tail)) scratch = s scratch := by
  apply parallel_untouched
  intro m hm e
  have hd := (chain_wires h h tail m hm).1
  exact fresh (e ▸ hd)

/-- Full register-file equivalence holds exactly when overwriting the dead
temporary happens to leave its previous value unchanged. -/
theorem full_agreement_iff (s : State Reg Val) (h scratch : Reg) (tail : List Reg)
    (distinct : (h :: tail).Nodup) (fresh : scratch ∉ h :: tail) :
    (∀ r, execute s (sequentialize scratch (h :: tail)) r =
      parallel s (cycle (h :: tail)) r) ↔ s h = s scratch := by
  have raw : execute s (sequentialize scratch (h :: tail)) scratch = s h := by
    simpa using cycle_final_state s h scratch tail distinct fresh scratch
  have spec := cycle_preserves_scratch_in_spec s h scratch tail fresh
  constructor
  · intro agree
    exact raw.symm.trans ((agree scratch).trans spec)
  · intro heq r
    by_cases hr : r = scratch
    · subst r; exact raw.trans (heq.trans spec.symm)
    · exact cycle_sound s (h :: tail) scratch r distinct fresh hr

/-- When an independently retained pre-move scratch value is restored, every
register, including scratch, has precisely the simultaneous result. -/
theorem restored_cycle_sound (s : State Reg Val) (h scratch r : Reg) (tail : List Reg)
    (distinct : (h :: tail).Nodup) (fresh : scratch ∉ h :: tail) :
    write (execute s (sequentialize scratch (h :: tail))) scratch (s scratch) r =
      parallel s (cycle (h :: tail)) r := by
  by_cases hr : r = scratch
  · subst r; simpa [write] using (cycle_preserves_scratch_in_spec s h scratch tail fresh).symm
  · simpa [write, hr] using cycle_sound s (h :: tail) scratch r distinct fresh hr

/-- A fresh scratch is not necessarily dead to an observer of every register. -/
theorem full_equality_counterexample :
    execute (fun r : Nat => r) (sequentialize 2 [0, 1]) 2 ≠
      parallel (fun r : Nat => r) (cycle [0, 1]) 2 := by decide

/-- Letting scratch overlap the cycle can corrupt even a non-scratch result. -/
theorem aliased_scratch_counterexample :
    execute (fun r : Nat => r) (sequentialize 1 [0, 1, 2]) 0 ≠
      parallel (fun r : Nat => r) (cycle [0, 1, 2]) 0 := by decide

end ParallelMoveCycleSoundness
