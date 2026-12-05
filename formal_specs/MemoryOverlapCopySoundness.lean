import Init.Data.List.Lemmas

namespace MemoryOverlapCopySoundness

abbrev Bytes := Nat → UInt8

def write (m : Bytes) (at_ : Nat) (v : UInt8) : Bytes :=
  fun p => if p = at_ then v else m p

/-- Read every source byte from the input memory before writing this interval.
This is the simultaneous specification and the effect of a scratch-buffer chunk. -/
def snapshot (m : Bytes) (d s n : Nat) : Bytes := fun p =>
  if d ≤ p ∧ p < d+n then m (s+(p-d)) else m p

theorem snapshot_at (m : Bytes) (d s n i : Nat) (hi : i < n) :
    snapshot m d s n (d+i) = m (s+i) := by
  simp [snapshot, Nat.add_lt_add_left hi]

theorem snapshot_inside (m : Bytes) (d s n p : Nat) (lo : d ≤ p) (hi : p < d+n) :
    snapshot m d s n p = m (s+(p-d)) := ite_eq_left ⟨lo,hi⟩

theorem snapshot_outside (m : Bytes) (d s n p : Nat) (out : p < d ∨ d+n ≤ p) :
    snapshot m d s n p = m p := by
  unfold snapshot
  split <;> first | rfl | omega

theorem snapshot_zero (m : Bytes) (d s : Nat) : snapshot m d s 0 = m := by
  funext p; exact snapshot_outside _ _ _ _ _ (by omega)

theorem snapshot_self (m : Bytes) (d n : Nat) : snapshot m d d n = m := by
  funext p; unfold snapshot; split
  next h => rw [Nat.add_sub_of_le h.1]
  next => rfl

theorem snapshot_byte (m : Bytes) (d s : Nat) : snapshot m d s 1 = write m d (m s) := by
  funext p
  if e : p=d then
    subst p
    rw [snapshot_inside _ _ _ _ _ (Nat.le_refl _) (by omega)]
    simp [write]
  else
    rw [snapshot_outside _ _ _ _ _ (by omega)]
    simp [write,e]

/-- The untouched source of the second chunk can be above the first write,
or fully below it when the complete intervals are disjoint. -/
theorem append_forward (m : Bytes) (d s a b : Nat) (safe : d ≤ s ∨ s+a+b ≤ d) :
    snapshot (snapshot m d s a) (d+a) (s+a) b = snapshot m d s (a+b) := by
  funext p
  rcases Nat.lt_or_ge p d with before | fromD
  · rw [snapshot_outside _ (d+a) _ _ _ (Or.inl (by omega)),
        snapshot_outside _ d s a _ (Or.inl before), snapshot_outside _ d s (a+b) _ (Or.inl before)]
  rcases Nat.lt_or_ge p (d+a) with left | fromA
  · rw [snapshot_outside _ (d+a) _ _ _ (Or.inl left), snapshot_inside _ _ _ _ _ fromD left,
        snapshot_inside _ _ _ _ _ fromD (by omega)]
  rcases Nat.lt_or_ge p (d+a+b) with right | after
  · have clear : s+a+(p-(d+a)) < d ∨ d+a ≤ s+a+(p-(d+a)) := by
      rcases safe with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    rw [snapshot_inside _ _ _ _ _ fromA right, snapshot_outside _ _ _ _ _ clear,
        snapshot_inside _ _ _ _ _ fromD (by omega)]
    exact congrArg m (by omega)
  · rw [snapshot_outside _ (d+a) _ _ _ (Or.inr after), snapshot_outside _ d s a _ (Or.inr fromA),
        snapshot_outside _ d s (a+b) _ (Or.inr (by omega))]

theorem prepend_backward (m : Bytes) (d s a b : Nat) (safe : s ≤ d) :
    snapshot (snapshot m (d+a) (s+a) b) d s a = snapshot m d s (a+b) := by
  funext p
  rcases Nat.lt_or_ge p d with before | fromD
  · rw [snapshot_outside _ d s a _ (Or.inl before), snapshot_outside _ (d+a) _ _ _ (Or.inl (by omega)),
        snapshot_outside _ d s (a+b) _ (Or.inl before)]
  rcases Nat.lt_or_ge p (d+a) with left | fromA
  · rw [snapshot_inside _ _ _ _ _ fromD left, snapshot_outside _ _ _ _ _ (Or.inl (by omega)),
        snapshot_inside _ _ _ _ _ fromD (by omega)]
  rcases Nat.lt_or_ge p (d+a+b) with right | after
  · rw [snapshot_outside _ d s a _ (Or.inr fromA), snapshot_inside _ _ _ _ _ fromA right,
        snapshot_inside _ d s (a+b) _ fromD (by omega)]
    exact congrArg m (by omega)
  · rw [snapshot_outside _ d s a _ (Or.inr fromA), snapshot_outside _ (d+a) _ _ _ (Or.inr after),
        snapshot_outside _ d s (a+b) _ (Or.inr (by omega))]

/-- A list gives chunk lengths in execution order. For backward copying,
the first chunk begins after all lengths still to be processed. -/
def forwardChunks (m : Bytes) (d s : Nat) : List Nat → Bytes
  | [] => m
  | k::ks => forwardChunks (snapshot m d s k) (d+k) (s+k) ks

def backwardChunks (m : Bytes) (d s : Nat) : List Nat → Bytes
  | [] => m
  | k::ks => backwardChunks (snapshot m (d+ks.sum) (s+ks.sum) k) d s ks

theorem forward_chunks_snapshot (m : Bytes) (d s : Nat) (ks : List Nat)
    (safe : d ≤ s ∨ s+ks.sum ≤ d) : forwardChunks m d s ks = snapshot m d s ks.sum := by
  induction ks generalizing m d s with
  | nil => exact (snapshot_zero m d s).symm
  | cons k ks ih =>
    simp only [List.sum_cons] at *
    unfold forwardChunks
    rw [ih _ _ _ (by omega), append_forward _ _ _ _ _ (by omega)]

theorem backward_chunks_snapshot (m : Bytes) (d s : Nat) (ks : List Nat)
    (safe : s ≤ d) : backwardChunks m d s ks = snapshot m d s ks.sum := by
  induction ks generalizing m with
  | nil => exact (snapshot_zero m d s).symm
  | cons k ks ih =>
    simp only [backwardChunks, List.sum_cons]
    rw [ih, prepend_backward _ _ _ _ _ safe, Nat.add_comm ks.sum k]

/-- Each byte step explicitly reads the current (possibly already modified)
memory. These functions do not read from a saved original array. -/
def ascending (m : Bytes) (d s : Nat) : Nat → Bytes
  | 0 => m
  | n+1 => ascending (write m d (m s)) (d+1) (s+1) n

def descending (m : Bytes) (d s : Nat) : Nat → Bytes
  | 0 => m
  | n+1 => descending (write m (d+n) (m (s+n))) d s n

theorem ascending_snapshot (m : Bytes) (d s n : Nat) (safe : d ≤ s) :
    ascending m d s n = snapshot m d s n := by
  induction n generalizing m d s with
  | zero => exact (snapshot_zero m d s).symm
  | succ n ih =>
    simp only [ascending]
    rw [ih _ _ _ (by omega), ← snapshot_byte, append_forward _ _ _ _ _ (Or.inl safe)]
    rw [Nat.add_comm 1 n]

theorem descending_snapshot (m : Bytes) (d s n : Nat) (safe : s ≤ d) :
    descending m d s n = snapshot m d s n := by
  induction n generalizing m with
  | zero => exact (snapshot_zero m d s).symm
  | succ n ih =>
    simp only [descending]
    rw [ih, ← snapshot_byte, prepend_backward _ _ _ _ _ safe]

/-- Each iteration of LinearMemory::copy snapshots min(remaining,4096)
bytes in a scratch array. Direction determines the offsets, not the lengths. -/
def blockLengths (n : Nat) : List Nat :=
  if _h : n = 0 then [] else min n 4096 :: blockLengths (n - min n 4096)
termination_by n
decreasing_by simp only [Nat.min_def]; split <;> omega

theorem blocks_sum (n : Nat) : (blockLengths n).sum = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [blockLengths]
    split
    next h => simp [h]
    next h =>
      have smaller : n - min n 4096 < n := by simp only [Nat.min_def]; split <;> omega
      simp only [List.sum_cons, ih _ smaller]
      exact Nat.add_sub_of_le (Nat.min_le_left _ _)

/-- The interpreter bypasses no-ops and only takes the backward branch when
the intervals actually overlap. Non-overlapping rightward moves run forward. -/
def runtimeCopy (m : Bytes) (d s n : Nat) : Bytes :=
  if d = s ∨ n = 0 then m
  else if s < d ∧ d < s+n then backwardChunks m d s (blockLengths n)
  else forwardChunks m d s (blockLengths n)

theorem runtime_snapshot (m : Bytes) (d s n : Nat) :
    runtimeCopy m d s n = snapshot m d s n := by
  unfold runtimeCopy
  split
  next h =>
    rcases h with h | h
    · subst s; exact (snapshot_self m d n).symm
    · subst n; exact (snapshot_zero m d s).symm
  next =>
    split
    next h => rw [backward_chunks_snapshot _ _ _ _ (Nat.le_of_lt h.1), blocks_sum]
    next h =>
      have safe : d ≤ s ∨ s+(blockLengths n).sum ≤ d := by
        rw [blocks_sum]
        rcases Nat.lt_or_ge s d with sd | ds
        · exact Or.inr (Nat.le_of_not_gt (fun overlap => h ⟨sd,overlap⟩))
        · exact Or.inl ds
      rw [forward_chunks_snapshot _ _ _ _ safe, blocks_sum]

inductive Status | success | outOfBounds deriving DecidableEq

/-- FCMP widens its Wasm32 operands before either range check. In particular,
an empty range may start one past the last byte, but never beyond that. The
memory paired with a trap is the pre-instruction memory. -/
def checked (capacity : Nat) (m : Bytes) (d s n : Nat) : Status × Bytes :=
  if d+n ≤ capacity ∧ s+n ≤ capacity then (.success, runtimeCopy m d s n)
  else (.outOfBounds,m)

def wasmCopy (capacity : Nat) (m : Bytes) (d s n : UInt32) :=
  checked capacity m d.toNat s.toNat n.toNat

theorem checked_ok (cap : Nat) (m : Bytes) (d s n : Nat)
    (dst : d+n ≤ cap) (src : s+n ≤ cap) :
    checked cap m d s n = (.success, snapshot m d s n) := by
  simp [checked, dst, src, runtime_snapshot]

theorem checked_trap (cap : Nat) (m : Bytes) (d s n : Nat)
    (bad : cap < d+n ∨ cap < s+n) : checked cap m d s n = (.outOfBounds,m) := by
  apply ite_eq_right
  intro fits
  rcases bad with dst | src
  · exact Nat.not_lt_of_ge fits.1 dst
  · exact Nat.not_lt_of_ge fits.2 src

theorem checked_success_iff (cap : Nat) (m : Bytes) (d s n : Nat) :
    (checked cap m d s n).1 = .success ↔ d+n ≤ cap ∧ s+n ≤ cap := by
  unfold checked; split <;> simp_all

theorem checked_byte (cap : Nat) (m : Bytes) (d s n i : Nat)
    (dst : d+n ≤ cap) (src : s+n ≤ cap) (hi : i < n) :
    (checked cap m d s n).2 (d+i) = m (s+i) := by
  rw [checked_ok _ _ _ _ _ dst src]; exact snapshot_at _ _ _ _ _ hi

theorem checked_frame (cap : Nat) (m : Bytes) (d s n p : Nat) (out : p < d ∨ d+n ≤ p) :
    (checked cap m d s n).2 p = m p := by
  unfold checked
  split
  next => simp only [runtime_snapshot]; exact snapshot_outside _ _ _ _ _ out
  next => rfl

theorem zero_length (cap : Nat) (m : Bytes) (d s : Nat) :
    checked cap m d s 0 = (if d ≤ cap ∧ s ≤ cap then .success else .outOfBounds,m) := by
  simp only [checked, Nat.add_zero, runtime_snapshot, snapshot_zero]
  split <;> rfl

theorem wasm32_last_byte (m : Bytes) :
    (wasmCopy (2^32) m 0xffffffff 0 1).1 = .success ∧
    wasmCopy (2^32) m 0xffffffff 0 2 = (.outOfBounds,m) ∧
    wasmCopy (2^32) m 0 0xffffffff 2 = (.outOfBounds,m) := by
  exact ⟨(checked_success_iff _ _ _ _ _).mpr (by decide),
    checked_trap _ _ _ _ _ (by decide), checked_trap _ _ _ _ _ (by decide)⟩

/-- Even a two-byte overlap distinguishes each unsafe direction from a snapshot. -/
theorem direction_counterexamples :
    ascending UInt8.ofNat 1 0 2 2 ≠ snapshot UInt8.ofNat 1 0 2 2 ∧
    descending UInt8.ofNat 0 1 2 0 ≠ snapshot UInt8.ofNat 0 1 2 0 := by decide

end MemoryOverlapCopySoundness
