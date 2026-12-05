import Init

/-! Type safety for an executable Wasm integer/SIMD control fragment.
Operands are listed top first. Every block or loop has zero inputs and any
list of result tags. A block label expects its result types. A loop label
expects its input types (empty here). A frame saves the operand prefix below
its floor. Branches may discard operands and unwind any number of frames.

The runtime is untyped: malformed states can reach explicit machine faults.
The typing judgment also checks code following an unconditional trap, with
an existentially typed stack at its frame floor (stack polymorphism).
The machine represents decoded instructions, not byte parsing or validation.
Covered operations: i32/i64/v128 constants, i32/i64.add, v128.xor, drop,
block, loop, br_if, unreachable, and implicit end. Other instructions,
block parameters, functions/calls, locals/globals, modules/linking, memory,
tables/references, host effects, fuel and floating point are outside the model.
The opcode correspondence is i32.const=0x41, i64.const=0x42,
v128.const=0xfd/12, i32.add=0x6a, i64.add=0x7c, v128.xor=0xfd/81,
drop=0x1a, block=0x02, loop=0x03, br_if=0x0d, end=0x0b, unreachable=0x00.
These are the operations decoded by fcmp_module_sections and checked in
fcmp_instr_scalar's control/operand stacks. Its frame height corresponds to
the split between this machine's active operands and Frame.saved. The claim
is about step below; byte-to-AST translation and the Rust implementation
itself are outside the proof. Single-step progress permits nontermination. -/
namespace WasmStackTypeSafety

inductive Ty | i32 | i64 | v128 deriving DecidableEq, Repr
inductive Value
  | i32 (bits : BitVec 32) | i64 (bits : BitVec 64) | v128 (bits : BitVec 128)
  deriving DecidableEq, Repr
def Value.tag : Value → Ty
  | .i32 _ => .i32 | .i64 _ => .i64 | .v128 _ => .v128
abbrev Tags := List Ty
abbrev Stack := List Value
def tags (s : Stack) : Tags := s.map Value.tag

inductive Instr
  | const (v : Value) | bin (kind : Ty) | drop
  | block (results : Tags) (body : List Instr)
  | loop (results : Tags) (body : List Instr)
  | brIf (depth : Nat) | unreachable
abbrev Code := List Instr

def binary : Ty → Value → Value → Option Value
  | .i32, .i32 b, .i32 a => some (.i32 (a + b))
  | .i64, .i64 b, .i64 a => some (.i64 (a + b))
  | .v128, .v128 b, .v128 a => some (.v128 (a ^^^ b))
  | _, _, _ => none

inductive Frame
  | block (results : Tags) (saved : Stack) (after : Code)
  | loop (results : Tags) (saved : Stack) (after body : Code)
def Frame.label : Frame → Tags | .block r _ _ => r | .loop .. => []
def labels (fs : List Frame) : List Tags := fs.map Frame.label

structure Machine where
  stack : Stack
  code : Code
  frames : List Frame
inductive TrapReason | unreachableExecuted deriving DecidableEq, Repr
inductive Fault | badStack | badLabel | badEnd deriving DecidableEq, Repr
inductive Outcome
  | values (vs : Stack) | next (m : Machine)
  | trap (reason : TrapReason) | fault (reason : Fault)

def jump : Nat → List Frame → Stack → Outcome
  | _, [], _ => .fault .badLabel
  | n+1, _::fs, vs => jump n fs vs
  | 0, .block r saved after :: fs, vs =>
      let args := vs.take r.length
      if tags args = r then .next ⟨args ++ saved, after, fs⟩ else .fault .badStack
  | 0, f@(.loop _ _ _ body) :: fs, _ => .next ⟨[], body, f::fs⟩

def step : Machine → Outcome
  | ⟨vs, [], []⟩ => .values vs
  | ⟨vs, [], .block r saved after :: fs⟩
  | ⟨vs, [], .loop r saved after _ :: fs⟩ =>
      if tags vs = r then .next ⟨vs ++ saved, after, fs⟩ else .fault .badEnd
  | ⟨vs, .const v :: k, fs⟩ => .next ⟨v::vs,k,fs⟩
  | ⟨b::a::vs, .bin t :: k, fs⟩ =>
      match binary t b a with
      | some v => .next ⟨v::vs,k,fs⟩ | none => .fault .badStack
  | ⟨_, .bin _ :: _, _⟩ => .fault .badStack
  | ⟨_::vs, .drop :: k, fs⟩ => .next ⟨vs,k,fs⟩
  | ⟨[], .drop :: _, _⟩ => .fault .badStack
  | ⟨vs, .block r body :: k, fs⟩ => .next ⟨[],body,.block r vs k :: fs⟩
  | ⟨vs, .loop r body :: k, fs⟩ => .next ⟨[],body,.loop r vs k body :: fs⟩
  | ⟨.i32 c :: vs, .brIf d :: k, fs⟩ =>
      if c = 0 then .next ⟨vs,k,fs⟩ else jump d fs vs
  | ⟨_, .brIf _ :: _, _⟩ => .fault .badStack
  | ⟨_, .unreachable :: _, _⟩ => .trap .unreachableExecuted

/-- Stack effects of decoded code; inputs/results and labels are top-first. -/
inductive CodeOK : List Tags → Tags → Code → Tags → Prop
  | done : CodeOK ls r [] r
  | const : CodeOK ls (v.tag :: s) k out → CodeOK ls s (.const v :: k) out
  | bin : CodeOK ls (t :: s) k out → CodeOK ls (t :: t :: s) (.bin t :: k) out
  | drop : CodeOK ls s k out → CodeOK ls (t :: s) (.drop :: k) out
  | block : CodeOK (r::ls) [] body r → CodeOK ls (r++s) k out →
      CodeOK ls s (.block r body :: k) out
  | loop : CodeOK ([]::ls) [] body r → CodeOK ls (r++s) k out →
      CodeOK ls s (.loop r body :: k) out
  | brIf : ls[d]? = some args → CodeOK ls (args ++ extra) k out →
      CodeOK ls (.i32 :: (args ++ extra)) (.brIf d :: k) out
  | unreachable : CodeOK ls phantom k out → CodeOK ls s (.unreachable :: k) out

/-- A suspended continuation specifies its own verified stack floor and return type. -/
inductive FramesOK : List Frame → Tags → Tags → Prop
  | top (r : Tags) : FramesOK [] r r
  | block {fs goal r answer saved after}
      (outer : FramesOK fs goal answer)
      (rest : CodeOK (labels fs) (r ++ tags saved) after goal) :
      FramesOK (.block r saved after :: fs) r answer
  | loop {fs goal r answer saved after body}
      (outer : FramesOK fs goal answer)
      (rest : CodeOK (labels fs) (r ++ tags saved) after goal)
      (repeatBody : CodeOK ([] :: labels fs) [] body r) :
      FramesOK (.loop r saved after body :: fs) r answer

def Typed (m : Machine) (answer : Tags) : Prop :=
  ∃ r, CodeOK (labels m.frames) (tags m.stack) m.code r ∧ FramesOK m.frames r answer

def Post (answer : Tags) : Outcome → Prop
  | .next m => Typed m answer | .values vs => tags vs = answer
  | .trap _ => True | .fault _ => False

theorem typed_of_shape {vs fs code r answer want} (shape : tags vs = want)
    (codeOK : CodeOK (labels fs) want code r) (frames : FramesOK fs r answer) :
    Typed ⟨vs, code, fs⟩ answer := by
  exact ⟨r, shape.symm ▸ codeOK, frames⟩

theorem binary_total {t b a} (hb : Value.tag b = t) (ha : Value.tag a = t) :
    ∃ v, binary t b a = some v ∧ v.tag = t := by
  cases t <;> cases b <;> cases a <;> simp_all [Value.tag, binary]

theorem capture_tags {vs : Stack} {args extra : Tags} (h : tags vs = args ++ extra) :
    tags (vs.take args.length) = args := by
  unfold tags at *
  rw [List.map_take, h, List.take_left]

theorem branch_preserves {fs r answer n args extra vs}
    (frames : FramesOK fs r answer) (found : (labels fs)[n]? = some args)
    (shape : tags vs = args ++ extra) : Post answer (jump n fs vs) := by
  induction frames generalizing n args with
  | top => simp [labels] at found
  | @block fs goal r answer saved after outer rest ih =>
    cases n with
    | zero =>
      simp [labels, Frame.label] at found
      subst args
      have cap := capture_tags shape
      simp only [jump, cap, ite_true, Post]
      apply typed_of_shape _ rest outer
      simpa [tags, List.map_append] using congrArg (· ++ tags saved) cap
    | succ n => exact ih (by simpa [labels] using found) shape
  | @loop fs goal r answer saved after body outer rest repeatBody ih =>
    cases n with
    | zero =>
      exact typed_of_shape rfl repeatBody (.loop outer rest repeatBody)
    | succ n => exact ih (by simpa [labels] using found) shape

theorem safe_code {fs vs input code out answer}
    (h : CodeOK (labels fs) input code out) (shape : tags vs = input)
    (frames : FramesOK fs out answer) : Post answer (step ⟨vs,code,fs⟩) := by
  cases h with
  | done =>
    cases frames with
    | top => exact shape
    | block outer rest =>
      simp only [step, shape, ite_true, Post]
      apply typed_of_shape _ rest outer
      simpa [tags, List.map_append] using shape
    | loop outer rest _ =>
      simp only [step, shape, ite_true, Post]
      apply typed_of_shape _ rest outer
      simpa [tags, List.map_append] using shape
  | const tail =>
    exact typed_of_shape (by simp [tags] at shape ⊢; rw [shape]) tail frames
  | bin tail =>
    cases vs with
    | nil => simp [tags] at shape
    | cons b vs =>
      cases vs with
      | nil => simp [tags] at shape
      | cons a vs =>
        simp only [tags, List.map_cons, List.cons.injEq] at shape
        obtain ⟨v,hv,ht⟩ := binary_total shape.1 shape.2.1
        simp only [step, hv, Post]
        exact typed_of_shape (by simp [tags, ht, shape.2.2]) tail frames
  | drop tail =>
    cases vs with
    | nil => simp [tags] at shape
    | cons v vs =>
      simp only [tags, List.map_cons, List.cons.injEq] at shape
      exact typed_of_shape shape.2 tail frames
  | block body tail =>
    subst input
    exact typed_of_shape rfl body (.block frames tail)
  | loop body tail =>
    subst input
    exact typed_of_shape rfl body (.loop frames tail body)
  | brIf found tail =>
    cases vs with
    | nil => simp [tags] at shape
    | cons v vs =>
      cases v with
      | i64 _ | v128 _ => simp [tags,Value.tag] at shape
      | i32 c =>
        simp [tags, Value.tag] at shape
        simp only [step]
        split
        · exact typed_of_shape shape tail frames
        · exact branch_preserves frames found shape
  | unreachable => trivial

theorem step_safe {m answer} (h : Typed m answer) : Post answer (step m) := by
  obtain ⟨vs,code,fs⟩ := m
  obtain ⟨r,ok,k⟩ := h
  exact safe_code ok rfl k

theorem preservation {m next answer} (h : Typed m answer) (move : step m = .next next) :
    Typed next answer := by simpa [move, Post] using step_safe h

theorem progress {m answer} (h : Typed m answer) :
    (∃ vs, step m = .values vs ∧ tags vs = answer) ∨
    (∃ next, step m = .next next) ∨ step m = .trap .unreachableExecuted := by
  have safe := step_safe h
  cases e : step m with
  | values vs => exact Or.inl ⟨vs, rfl, by simpa [e,Post] using safe⟩
  | next s => exact Or.inr (Or.inl ⟨s,rfl⟩)
  | trap t => cases t; exact Or.inr (Or.inr rfl)
  | fault f => simp [e,Post] at safe

theorem no_machine_fault {m answer} (h : Typed m answer) (f : Fault) :
    step m ≠ .fault f := by
  intro eqn
  simpa [eqn,Post] using step_safe h


/-- A bounded driver reports budget exhaustion separately from architectural traps. -/
inductive RunResult
  | values (vs : Stack) | trap (why : TrapReason) | fault (why : Fault) | budget
  deriving DecidableEq, Repr

def run : Nat → Machine → RunResult
  | 0, _ => .budget
  | fuel+1, m =>
    match step m with
    | .values vs => .values vs | .trap t => .trap t | .fault f => .fault f
    | .next m' => run fuel m'

def Completed (answer : Tags) : RunResult → Prop
  | .values vs => tags vs = answer | .fault _ => False | _ => True

theorem run_safe {m answer} (h : Typed m answer) (fuel : Nat) :
    Completed answer (run fuel m) := by
  induction fuel generalizing m with
  | zero => trivial
  | succ fuel ih =>
    have safe := step_safe h
    cases e : step m with
    | next m' => simpa [run,e] using ih (preservation h e)
    | values vs => simpa [run,e,Completed,Post] using (show tags vs = answer by simpa [e,Post] using safe)
    | trap t => simp [run,e,Completed]
    | fault f => exact False.elim (no_machine_fault h f e)

def entry (code : Code) : Machine := ⟨[],code,[]⟩

theorem entry_typed {code out} (h : CodeOK [] [] code out) : Typed (entry code) out :=
  ⟨out,h,.top _⟩

/-- The inner block can transfer an i32 to a non-local label. The discarded
v128 and the intervening frame's saved i64 are both above the target floor. -/
def nested (condition : BitVec 32) (argument : BitVec 32) : Code := [
  .const (.i64 99),
  .block [.i32] [
    .const (.i64 17),
    .block [] [.const (.v128 72), .const (.i32 argument), .const (.i32 condition),
               .brIf 1, .drop, .drop],
    .drop, .const (.i32 9)]]

theorem nested_typed (c a : BitVec 32) :
    CodeOK [] [] (nested c a) [.i32,.i64] := by
  unfold nested
  apply CodeOK.const
  apply CodeOK.block
  · apply CodeOK.const
    apply CodeOK.block
    · apply CodeOK.const
      apply CodeOK.const
      apply CodeOK.const
      exact CodeOK.brIf (args := [.i32]) (extra := [.v128]) rfl (.drop (.drop .done))
    · exact .drop (.const .done)
  · exact .done

example : run 22 (entry (nested 1 42)) = .values [.i32 42,.i64 99] := rfl
example : run 22 (entry (nested 0 42)) = .values [.i32 9,.i64 99] := rfl

def repeatLoop : Code := [.loop [] [.const (.i32 1), .brIf 0]]
theorem repeatLoop_typed : CodeOK [] [] repeatLoop [] :=
  .loop (.const (.brIf (args := []) (extra := []) rfl .done)) .done
example : run 12 (entry repeatLoop) = .budget := rfl

theorem polymorphic_trap : CodeOK [] [] [.unreachable,.bin .i64] [.i64] :=
  .unreachable (.bin .done)
example : run 2 (entry [.unreachable,.bin .i64]) = .trap .unreachableExecuted := rfl

theorem incompatible_dead_result :
    ¬ CodeOK [] [] [.unreachable,.const (.i64 1)] [.i32] := by
  intro h
  cases h with | unreachable suffix =>
    cases suffix with | const endCode => cases endCode

example : step ⟨[], [.bin .i64], [.block [] [.i64 1,.i64 2] []]⟩ = .fault .badStack := rfl
example : step (entry [.const (.i32 1)]) = .next ⟨[.i32 1],[],[]⟩ := rfl
example : step ⟨[.i64 1], [.brIf 0], []⟩ = .fault .badStack := rfl
example : step ⟨[.i32 1], [.brIf 2], []⟩ = .fault .badLabel := rfl
example : run 5 (entry [.const (.i32 0xffffffff),.const (.i32 1),.bin .i32]) = .values [.i32 0] := rfl
example : run 5 (entry [.const (.v128 255),.const (.v128 15),.bin .v128]) = .values [.v128 240] := rfl

end WasmStackTypeSafety
#print axioms WasmStackTypeSafety.branch_preserves
#print axioms WasmStackTypeSafety.progress
#print axioms WasmStackTypeSafety.preservation
#print axioms WasmStackTypeSafety.no_machine_fault

#print axioms WasmStackTypeSafety.run_safe
#print axioms WasmStackTypeSafety.nested_typed
#print axioms WasmStackTypeSafety.incompatible_dead_result
