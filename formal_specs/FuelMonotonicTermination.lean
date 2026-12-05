import Init

/-! Fuel is charged on entry, before evaluating a block. The cost comes from
the source and survives optimization. A rejected entry raises fuel exhaustion
with no work performed. Every accepted entry, even a trapping or terminal
one, counts once. The straight-line Rust ScalarFunction::execute specializes
this convention to a unit block per decoded instruction, including 0x0b.
The model covers validated i32 const/add/drop/div_u and end in that subset.
Conditional edges and repeated entries extend the model to block graphs.
Rust's current straight-line ALU does not implement those edges. -/
namespace FuelMonotonicTermination

abbrev Word := BitVec 32
abbrev Stack := List Word

inductive Pure where
  | lit (v : Word) | add | drop
  deriving Repr

def evalPure : List Pure → Stack → Option Stack
  | [], s => some s
  | .lit v :: xs, s => evalPure xs (v :: s)
  | .add :: xs, b :: a :: s => evalPure xs ((a + b) :: s)
  | .drop :: xs, _ :: s => evalPure xs s
  | _, _ => none

inductive Exit where
  | jump (target : Nat) | brIf (yes no : Nat) | finish | divU (target : Nat) | invalidPc

structure Block where
  /-- A source block costing c ≥ 1 stores c - 1. -/
  extra : Nat
  body : List Pure
  exit : Exit

abbrev Program := Nat → Block

inductive Stop where
  | values (stack : Stack) | divideByZero | exhausted | invalidStack | invalidPc
  deriving DecidableEq, Repr

inductive Action where
  | goto (pc : Nat) (stack : Stack) | stop (reason : Stop)
  deriving Repr

def enter (b : Block) (s : Stack) : Action :=
  match evalPure b.body s, b.exit with
  | _, .invalidPc => .stop .invalidPc
  | none, _ => .stop .invalidStack
  | some t, .jump pc => .goto pc t
  | some t, .finish => .stop (.values t)
  | some (v :: t), .brIf yes no => .goto (if v = 0 then no else yes) t
  | some (v :: u :: t), .divU pc =>
    if v = 0 then .stop .divideByZero else .goto pc (u.udiv v :: t)
  | _, _ => .stop .invalidStack

structure Result where
  reason : Stop
  remaining : Nat
  entries : Nat
  deriving DecidableEq, Repr

def counted (r : Result) : Result := {r with entries := r.entries + 1}

/-- A total interpreter. The only recursive call follows a paid control edge. -/
def run (p : Program) (fuel pc : Nat) (s : Stack) : Result :=
  if _h : (p pc).extra + 1 ≤ fuel then
    match enter (p pc) s with
    | .stop why => ⟨why, fuel - ((p pc).extra + 1), 1⟩
    | .goto next t => counted (run p (fuel - ((p pc).extra + 1)) next t)
  else ⟨.exhausted, 0, 0⟩
termination_by fuel
decreasing_by omega

/-- Even all-back-edge and empty-body graphs terminate. Paid entries plus
unspent fuel never exceed the initial budget. -/
theorem blockEntryBound (p : Program) (fuel pc : Nat) (s : Stack) :
    (run p fuel pc s).entries + (run p fuel pc s).remaining ≤ fuel := by
  induction fuel using Nat.strongRecOn generalizing pc s with
  | ind fuel ih =>
    rw [run]
    split
    · next paid =>
        split
        · simp only; omega
        · next next t _ =>
            have smaller : fuel - ((p pc).extra + 1) < fuel := by omega
            have bound := ih _ smaller next t
            simp only [counted]
            omega
    · simp

/-- A local pure replacement may change instruction count but must compute
the same stack on all inputs (including partial-stack behavior). -/
def rewrite (f : List Pure → List Pure) (p : Program) : Program :=
  fun pc => {p pc with body := f (p pc).body}

theorem rewriteExact (f : List Pure → List Pure)
    (sem : ∀ xs s, evalPure (f xs) s = evalPure xs s)
    (p : Program) (fuel pc : Nat) (s : Stack) :
    run (rewrite f p) fuel pc s = run p fuel pc s := by
  induction fuel using Nat.strongRecOn generalizing pc s with
  | ind fuel ih =>
    rw [run.eq_def (rewrite f p) fuel pc s, run.eq_def p fuel pc s]
    simp only [rewrite, enter, sem]
    split
    · next paid =>
        split
        · rfl
        · next next t _ =>
            exact congrArg counted (ih _ (by omega) next t)
    · rfl

/-- Fold the leading Wasm i32.const, i32.const, i32.add sequence using
the same modulo-2^32 addition as the source. -/
def foldHead : List Pure → List Pure
  | .lit a :: .lit b :: .add :: rest => .lit (a + b) :: rest
  | xs => xs

theorem foldHeadSound (xs : List Pure) (s : Stack) :
    evalPure (foldHead xs) s = evalPure xs s := by
  fun_cases foldHead xs <;> rfl

theorem foldedRemainingFuel (p : Program) (fuel pc : Nat) (s : Stack) :
    (run (rewrite foldHead p) fuel pc s).remaining = (run p fuel pc s).remaining := by
  rw [rewriteExact foldHead foldHeadSound]

/-- Each decoded ALU instruction has one entry. In particular, end must be paid. -/
inductive Decoded where
  | pure (op : Pure) | divU | finish

def scalar (ops : List Decoded) : Program := fun pc =>
  match ops[pc]? with
  | some (.pure op) => ⟨0, [op], .jump (pc + 1)⟩
  | some .divU => ⟨0, [], .divU (pc + 1)⟩
  | some .finish => ⟨0, [], .finish⟩
  | none => ⟨0, [], .invalidPc⟩

def addExample : Program := scalar [
  .pure (.lit 0xffffffff), .pure (.lit 1), .pure .add, .finish]

def trapExample : Program := scalar [
  .pure (.lit 19), .pure (.lit 0), .divU, .finish]

#guard run addExample 0 0 [] == ⟨.exhausted, 0, 0⟩
#guard run (scalar [.pure (.lit 19), .pure (.lit 2), .divU, .finish]) 5 0 [] ==
  ⟨.values [9], 1, 4⟩
#guard run (scalar [.pure (.lit 37), .pure .drop, .finish]) 3 0 [] ==
  ⟨.values [], 0, 3⟩
#guard run addExample 3 0 [] == ⟨.exhausted, 0, 3⟩
#guard run addExample 4 0 [] == ⟨.values [0], 0, 4⟩
#guard run addExample 9 0 [] == ⟨.values [0], 5, 4⟩
#guard run trapExample 2 0 [] == ⟨.exhausted, 0, 2⟩
#guard run trapExample 3 0 [] == ⟨.divideByZero, 0, 3⟩
#guard run trapExample 9 0 [] == ⟨.divideByZero, 6, 3⟩

def emptyLoop : Program := fun _ => ⟨2, [], .jump 0⟩
#guard run emptyLoop 0 0 [] == ⟨.exhausted, 0, 0⟩
#guard run emptyLoop 2 0 [] == ⟨.exhausted, 0, 0⟩
#guard run emptyLoop 6 0 [] == ⟨.exhausted, 0, 2⟩
#guard run emptyLoop 7 0 [] == ⟨.exhausted, 0, 2⟩

/-- The transformed branch has one pure operation but still costs four.
The wrapping sum selects the second target, which costs two. -/
def foldBranch : Program
  | 0 => ⟨3, [.lit 0xffffffff, .lit 1, .add], .brIf 1 2⟩
  | 1 => ⟨0, [], .jump 1⟩
  | _ => ⟨1, [], .finish⟩

#guard run (rewrite foldHead foldBranch) 5 0 [] == ⟨.exhausted, 0, 1⟩
#guard run (rewrite foldHead foldBranch) 7 0 [] == ⟨.values [], 1, 2⟩

end FuelMonotonicTermination
