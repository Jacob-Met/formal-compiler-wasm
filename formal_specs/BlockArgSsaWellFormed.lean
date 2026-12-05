import Init

/-! The operand/edge projection of fcmp_critical_edge::Function. ValueId is the
sparse Rust Value index. A block's final reads are return operands or its
branch/table discriminator. Each successor occurrence has its own argument
vector. Numeric operations may trap after their operands are read. The choice
function ranges over branch policies, including repeated table destinations.
Opcode arithmetic, memory effects, fuel accounting and construction of the
Rust dominance tree are outside this lookup-preservation theorem. -/
namespace BlockArgSsaWellFormed
abbrev Id := Nat
abbrev Env := Id → Option Nat
abbrev Scope := Id → Prop
def Present (e : Env) (x : Id) := ∃ v, e x = some v
def Covers (s : Scope) (e : Env) := ∀ x, s x → Present e x
def put (e : Env) (x v : Nat) : Env := fun y => if y = x then some v else e y
def readAll (e : Env) : List Id → Option (List Nat)
  | [] => some []
  | x :: xs => do let v ← e x; let vs ← readAll e xs; return v :: vs

theorem read_defined {e : Env} {xs : List Id} (h : ∀ x ∈ xs, Present e x) :
    ∃ vs, readAll e xs = some vs ∧ vs.length = xs.length := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨v, hx⟩ := h x (by simp)
    obtain ⟨vs, hv, hl⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨v :: vs, by simp [readAll, hx, hv], by simp [hl]⟩

/-- Snapshot is gathered before any writes, then destination parameters are
assigned from the resulting values, just as the interpreter consumes incoming. -/
def bind (e : Env) : List Id → List Nat → Option Env
  | [], [] => some e
  | x :: xs, v :: vs => bind (put e x v) xs vs
  | _, _ => none

theorem put_keeps {e : Env} {x y v : Nat} (h : Present e y) : Present (put e x v) y := by
  by_cases q : y = x
  · exact ⟨v, by simp [put, q]⟩
  · simpa [Present, put, q] using h

theorem bind_defined (e : Env) (xs vs : List Nat) (hlen : xs.length = vs.length) :
    ∃ e', bind e xs vs = some e' ∧ (∀ y, Present e y → Present e' y) ∧
      (∀ y ∈ xs, Present e' y) := by
  induction xs generalizing e vs with
  | nil => cases vs <;> simp_all [bind]
  | cons x xs ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      obtain ⟨e', he, keep, covered⟩ := ih (put e x v) vs (by simpa using hlen)
      refine ⟨e', he, fun y hy => keep y (put_keeps hy), ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact keep _ ⟨v, by simp [put]⟩
      · exact covered _ h

structure Inst where
  tag : Nat
  args : List Id
  dst : Option Id
structure Edge where
  target : Nat
  args : List Id
  deriving DecidableEq, Repr
structure Block where
  params : List Id
  ops : List Inst
  finalReads : List Id
  edges : List Edge
abbrev Program := Nat → Block
abbrev Meaning := Nat → List Nat → Option Nat
def plus (s : Scope) (i : Inst) : Scope := fun x => s x ∨ i.dst = some x
def after (s : Scope) : List Inst → Scope
  | [] => s
  | i :: is => after (plus s i) is
def LocalOK (s : Scope) : List Inst → Prop
  | [] => True
  | i :: is => (∀ x ∈ i.args, s x) ∧ LocalOK (plus s i) is
def defs (b : Block) := after (fun x => x ∈ b.params) b.ops
theorem after_mono {s t : Scope} (h : ∀ x, s x → t x) (is : List Inst) :
    ∀ x, after s is x → after t is x := by
  induction is generalizing s t with
  | nil => exact h
  | cons i is ih => exact ih (fun x hx => hx.elim (fun hs => Or.inl (h x hs)) Or.inr)
theorem after_old {s : Scope} {x : Id} (h : s x) (is : List Inst) : after s is x := by
  induction is generalizing s with
  | nil => exact h
  | cons i is ih => exact ih (s := plus s i) (Or.inl h)

inductive Path (p : Program) (entry : Nat) : Nat → List Nat → Prop where
  | root : Path p entry entry [entry]
  | next {b hist} (h : Path p entry b hist) (edge : Edge) (he : edge ∈ (p b).edges) :
    Path p entry edge.target (edge.target :: hist)
def Dominates (p : Program) (entry d b : Nat) := ∀ hist, Path p entry b hist → d ∈ hist
def incoming (p : Program) (entry b : Nat) : Scope := fun x =>
  x ∈ (p b).params ∨ ∃ d, d ≠ b ∧ Dominates p entry d b ∧ defs (p d) x

structure WellFormed (p : Program) (entry : Nat) (ty : Id → Nat) : Prop where
  /-- Unique SSA definition sites across blocks and within each block. -/
  uniqueBlocks : ∀ a b x, defs (p a) x → defs (p b) x → a = b
  uniqueLocal : ∀ b, ((p b).params ++ (p b).ops.filterMap Inst.dst).Nodup
  operands : ∀ b, LocalOK (incoming p entry b) (p b).ops
  terminator : ∀ b x, x ∈ (p b).finalReads → after (incoming p entry b) (p b).ops x
  edges : ∀ b edge, edge ∈ (p b).edges →
    (edge.args.map ty = (p edge.target).params.map ty) ∧
    (∀ x ∈ edge.args, after (incoming p entry b) (p b).ops x)

/-- none is an unbound operand. some none is an ordinary guest trap. -/
def execOps (sem : Meaning) (e : Env) : List Inst → Option (Option Env)
  | [] => some (some e)
  | i :: is => do
    let xs ← readAll e i.args
    match sem i.tag xs with
    | none => return none
    | some v => execOps sem (match i.dst with | none => e | some d => put e d v) is

theorem ops_safe (sem : Meaning) (s : Scope) (e : Env) (is : List Inst)
    (ok : LocalOK s is) (cov : Covers s e) :
    execOps sem e is = some none ∨ ∃ f, execOps sem e is = some (some f) ∧ Covers (after s is) f := by
  induction is generalizing s e with
  | nil => exact Or.inr ⟨e,rfl,cov⟩
  | cons i is ih =>
    obtain ⟨xs,hxs,_⟩ := read_defined (fun x hx => cov x (ok.1 x hx))
    cases hsem : sem i.tag xs with
    | none => exact Or.inl (by simp [execOps,hxs,hsem])
    | some v =>
      let f := match i.dst with | none => e | some d => put e d v
      have hcov : Covers (plus s i) f := by
        intro y hy
        cases hd : i.dst with
        | none => exact (by simpa [f,hd] using cov y (hy.resolve_right (by simp [hd])))
        | some d =>
          rcases hy with old | new
          · simpa [f,hd] using (put_keeps (x:=d) (v:=v) (cov y old))
          · have eq : d = y := Option.some.inj (hd.symm.trans new)
            exact ⟨v,by simp [f,hd,put,eq]⟩
      simpa [execOps,hxs,hsem,f,after] using ih (plus s i) f ok.2 hcov

def transfer (e : Env) (params args : List Id) : Option Env := do
  let values ← readAll e args
  bind e params values

theorem incoming_preserved (p : Program) (entry b : Nat) (ty : Id → Nat)
    (w : WellFormed p entry ty) (edge : Edge) (he : edge ∈ (p b).edges)
    (e : Env) (cov : Covers (after (incoming p entry b) (p b).ops) e) :
    ∃ f, transfer e (p edge.target).params edge.args = some f ∧ Covers (incoming p entry edge.target) f := by
  obtain ⟨types, uses⟩ := w.edges b edge he
  obtain ⟨vs,readEq,len⟩ := read_defined (fun x hx => cov x (uses x hx))
  have arity : (p edge.target).params.length = vs.length := by
    have h := congrArg List.length types
    simpa [len] using h.symm
  obtain ⟨f,hf,keep,params⟩ := bind_defined e _ _ arity
  refine ⟨f,by simp [transfer,readEq,hf],?_⟩
  intro x hx
  rcases hx with param | ⟨d,ne,dom,hdef⟩
  · exact params x param
  · apply keep x
    apply cov
    by_cases same : d = b
    · subst d
      exact after_mono (fun y hy => (Or.inl hy : incoming p entry b y)) (p b).ops x hdef
    · apply after_old
      refine Or.inr ⟨d,same,?_,hdef⟩
      intro hist path
      exact (List.mem_cons.mp (dom _ (Path.next path edge he))).resolve_left ne

inductive Outcome where
  | timeout | trap | missing | returned (values : List Nat)
  deriving DecidableEq, Repr
/-- The policy selects one successor *occurrence* after reading the terminator.
No selected edge denotes a return; division or memory traps come from sem. -/
abbrev Choose := Nat → List Nat → Option Nat
def run (p : Program) (sem : Meaning) (choose : Choose) : Nat → Nat → Env → Outcome
  | 0, _, _ => .timeout
  | fuel+1, b, e =>
    match execOps sem e (p b).ops with
    | none => .missing
    | some none => .trap
    | some (some done) => match readAll done (p b).finalReads with
      | none => .missing
      | some vs => match (choose b vs).bind (fun idx => (p b).edges[idx]?) with
        | none => .returned vs
        | some edge => match transfer done (p edge.target).params edge.args with
          | none => .missing
          | some next => run p sem choose fuel edge.target next

theorem run_safe (p : Program) (entry : Nat) (ty : Id → Nat) (w : WellFormed p entry ty)
    (sem : Meaning) (choose : Choose) (fuel b : Nat) (e : Env) (h : Covers (incoming p entry b) e) :
    run p sem choose fuel b e ≠ .missing := by
  induction fuel generalizing b e with
  | zero => simp [run]
  | succ fuel ih =>
    rcases ops_safe sem _ _ _ (w.operands b) h with trap | ⟨done,body,cov⟩
    · simp [run,trap]
    · obtain ⟨vs,reads,_⟩ := read_defined (fun x hx => cov x (w.terminator b x hx))
      cases hc : choose b vs with
      | none => simp [run,body,reads,hc]
      | some idx =>
        cases he : (p b).edges[idx]? with
        | none => simp [run,body,reads,hc,he]
        | some edge =>
          have mem := List.mem_of_getElem? he
          obtain ⟨f,transferEq,covered⟩ := incoming_preserved p entry b ty w edge mem done cov
          simpa [run,body,reads,hc,he,transferEq] using ih _ f covered

/-- Entry receives only the actual function arguments; predecessor environments
and the eventual execution result are not assumed. -/
theorem entry_safe (p : Program) (entry : Nat) (ty : Id → Nat) (w : WellFormed p entry ty)
    (sem : Meaning) (choose : Choose) (fuel : Nat) (args : List Nat)
    (arity : (p entry).params.length = args.length) :
    ∃ e, bind (fun _ => none) (p entry).params args = some e ∧ run p sem choose fuel entry e ≠ .missing := by
  obtain ⟨e,he,_,hp⟩ := bind_defined (fun _ => none) _ _ arity
  refine ⟨e,he,run_safe p entry ty w sem choose fuel entry e ?_⟩
  intro x hx
  rcases hx with param | ⟨d,ne,dom,_⟩
  · exact hp x param
  · have mem := dom _ (Path.root (p:=p) (entry:=entry))
    simp at mem
    exact False.elim (ne mem)

theorem bind_untouched {e f : Env} {ps vs : List Nat} {x : Nat}
    (h : bind e ps vs = some f) (fresh : x ∉ ps) : f x = e x := by
  induction ps generalizing e vs with
  | nil => cases vs <;> simp_all [bind]
  | cons p ps ih =>
    cases vs with
    | nil => simp [bind] at h
    | cons v vs =>
      have htail := ih (e := put e p v) (vs := vs) h (fun hx => fresh (by simp [hx]))
      have ne : x ≠ p := fun hx => fresh (by simp [hx])
      simpa [put,ne] using htail

theorem bind_readback {e f : Env} {ps vs : List Nat}
    (distinct : ps.Nodup) (h : bind e ps vs = some f) : readAll f ps = some vs := by
  induction ps generalizing e vs with
  | nil => cases vs <;> simp_all [bind,readAll]
  | cons p ps ih =>
    cases vs with
    | nil => simp [bind] at h
    | cons v vs =>
      obtain ⟨fresh,dist⟩ := List.nodup_cons.mp distinct
      have head := bind_untouched (e := put e p v) (x := p) (ps := ps) (vs := vs) h fresh
      have tail := ih (e := put e p v) (vs := vs) dist h
      simp [readAll,head,put,tail]

theorem simultaneous_arguments {e f : Env} {ps xs : List Nat} (distinct : ps.Nodup)
    (h : transfer e ps xs = some f) : readAll f ps = readAll e xs := by
  cases hg : readAll e xs with
  | none => simp [transfer,hg] at h
  | some vs =>
    have hb : bind e ps vs = some f := by simpa [transfer,hg] using h
    exact bind_readback distinct hb

/-- split_critical_edges inserts a parameterless, operationless relay before
the original edge, retaining its argument occurrences and their order. -/
theorem split_relay_transfer (e : Env) (ps xs : List Id) :
    ((transfer e [] []).bind (fun relay => transfer relay ps xs)) = transfer e ps xs := rfl

def pull (r : Id → Id) (e : Env) : Env := fun x => e (r x)
def renameInst (r : Id → Id) (i : Inst) : Inst := ⟨i.tag,i.args.map r,i.dst.map r⟩
def renameEdge (r blocks : Nat → Nat) (edge : Edge) : Edge := ⟨blocks edge.target,edge.args.map r⟩
def renameBlock (r blocks : Nat → Nat) (b : Block) : Block :=
  ⟨b.params.map r,b.ops.map (renameInst r),b.finalReads.map r,b.edges.map (renameEdge r blocks)⟩

theorem read_pull (r : Id → Id) (e : Env) (xs : List Id) :
    readAll e (xs.map r) = readAll (pull r e) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [readAll,pull,ih]

theorem put_pull (r : Id → Id) (inj : ∀ a b, r a = r b → a = b) (e : Env) (x v : Nat) :
    pull r (put e (r x) v) = put (pull r e) x v := by
  funext y
  by_cases eq : y = x
  · simp [pull,put,eq]
  · have ne : r y ≠ r x := fun h => eq (inj y x h)
    simp [pull,put,eq,ne]

theorem bind_pull (r : Id → Id) (inj : ∀ a b, r a = r b → a = b) (e : Env) (ps vs : List Nat) :
    (bind e (ps.map r) vs).map (pull r) = bind (pull r e) ps vs := by
  induction ps generalizing e vs with
  | nil => cases vs <;> rfl
  | cons p ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs => simpa [bind,put_pull r inj] using ih (put e (r p) v) vs

theorem transfer_pull (r : Id → Id) (inj : ∀ a b, r a = r b → a = b) (e : Env) (ps xs : List Nat) :
    (transfer e (ps.map r) (xs.map r)).map (pull r) = transfer (pull r e) ps xs := by
  cases h : readAll (pull r e) xs with
  | none => simp [transfer,read_pull,h]
  | some vs => simpa [transfer,read_pull,h] using bind_pull r inj e ps vs

theorem ops_pull (r : Id → Id) (inj : ∀ a b, r a = r b → a = b)
    (sem : Meaning) (e : Env) (ops : List Inst) :
    (execOps sem e (ops.map (renameInst r))).map (Option.map (pull r)) = execOps sem (pull r e) ops := by
  induction ops generalizing e with
  | nil => rfl
  | cons i ops ih =>
    cases h : readAll (pull r e) i.args with
    | none => simp [execOps,renameInst,read_pull,h]
    | some xs =>
      cases hv : sem i.tag xs with
      | none => simp [execOps,renameInst,read_pull,h,hv]
      | some v =>
        cases hd : i.dst with
        | none => simpa [execOps,renameInst,read_pull,h,hv,hd] using ih e
        | some d => simpa [execOps,renameInst,read_pull,h,hv,hd,put_pull r inj] using ih (put e (r d) v)

/-- All control choices, results, traps, and failed lookups are preserved by
injective value renumbering and consistent target renumbering. The hypothesis
specifies a syntactic transformation of blocks, never equality of evaluations. -/
theorem run_renamed (p q : Program) (r blocks : Nat → Nat) (inj : ∀ a b, r a = r b → a = b)
    (shape : ∀ b, q (blocks b) = renameBlock r blocks (p b)) (sem : Meaning) (choose choose' : Choose)
    (policy : ∀ b xs, choose' (blocks b) xs = choose b xs) (fuel b : Nat) (e : Env) :
    run q sem choose' fuel (blocks b) e = run p sem choose fuel b (pull r e) := by
  induction fuel generalizing b e with
  | zero => rfl
  | succ fuel ih =>
    simp only [run,shape,renameBlock,← ops_pull r inj]
    cases h : execOps sem e ((p b).ops.map (renameInst r)) with
    | none => rfl
    | some result =>
      cases result with
      | none => rfl
      | some env =>
        simp only [Option.map_some, read_pull,policy]
        cases readAll (pull r env) (p b).finalReads with
        | none => rfl
        | some vs =>
          simp only
          cases choose b vs with
          | none => rfl
          | some idx =>
            simp only [Option.bind_some,List.getElem?_map]
            cases he : (p b).edges[idx]? with
            | none => rfl
            | some edge =>
              simp only [Option.map_some,renameEdge,shape,renameBlock,← transfer_pull r inj]
              cases transfer env ((p edge.target).params.map r) (edge.args.map r) with
              | none => rfl
              | some next => exact ih edge.target next


def emptyBlock : Block := ⟨[],[],[],[]⟩
def emptyEnv : Env := fun _ => none
def entered (p : Program) (entry : Nat) (sem : Meaning) (choose : Choose) (fuel : Nat) (args : List Nat) : Outcome :=
  match bind emptyEnv (p entry).params args with
  | none => .missing
  | some e => run p sem choose fuel entry e

/-- Same three branch occurrences as repeated_table_destinations_keep_distinct_phi_vectors. -/
def tableDemo : Program
  | 0 => ⟨[7,9,11],[],[11],[⟨1,[7,9]⟩,⟨1,[9,7]⟩,⟨1,[7,7]⟩]⟩
  | 1 => ⟨[24,25],[],[24,25],[]⟩
  | _ => emptyBlock
def tableChoice : Choose := fun b vs => if b == 0 then some (min (vs.headD 0) 2) else none
def noOp : Meaning := fun _ _ => none

theorem table_wellformed : WellFormed tableDemo 0 (fun _ => 0) := by
  constructor
  · intro a b x ha hb
    rcases a with _|(_|a) <;> rcases b with _|(_|b) <;>
      simp_all [defs,after,tableDemo,emptyBlock] <;> grind
  · intro b
    rcases b with _|(_|b) <;> simp [tableDemo,emptyBlock]
  · intro b
    rcases b with _|(_|b) <;> trivial
  · intro b x hx
    rcases b with _|(_|b)
    · exact Or.inl (by simp [tableDemo] at hx ⊢; exact Or.inr (Or.inr hx))
    · exact Or.inl hx
    · simp [tableDemo,emptyBlock] at hx
  · intro b edge he
    rcases b with _|(_|b)
    · simp [tableDemo] at he
      rcases he with rfl | rfl | rfl <;> constructor
      all_goals first | rfl | (intro x hx; apply Or.inl; simp_all [tableDemo] <;> grind)
    · simp [tableDemo] at he
    · simp [tableDemo,emptyBlock] at he

#guard entered tableDemo 0 noOp tableChoice 2 [42,93,0] == .returned [42,93]
#guard entered tableDemo 0 noOp tableChoice 2 [42,93,1] == .returned [93,42]
#guard entered tableDemo 0 noOp tableChoice 2 [42,93,4294967295] == .returned [42,42]

/-- The sparse-ID loop in fcmp_critical_edge/tests/edges.rs decrements the
counter and swaps parameters on each taken backedge. -/
def swapDemo : Program
  | 2 => ⟨[199,91,1400],[⟨0,[],some 900⟩,⟨1,[1400,900],some 602⟩],
      [1400],[⟨2,[91,199,602]⟩,⟨1,[199,91]⟩]⟩
  | 1 => ⟨[700,110],[],[700,110],[]⟩
  | _ => emptyBlock
def swapOps : Meaning
  | 0, [] => some 1
  | 1, [a,b] => some ((a.toUInt32 - b.toUInt32).toNat)
  | _, _ => none
def swapChoice : Choose := fun b values =>
  if b == 2 then some (if values.headD 0 == 0 then 1 else 0) else none
#guard (List.range 24).all fun n =>
  entered swapDemo 2 swapOps swapChoice 80 [11,17,n] ==
    .returned (if n%2 == 0 then [11,17] else [17,11])
#guard entered swapDemo 2 swapOps swapChoice 0 [11,17,1] == .timeout

/-- Reading one source after writing another loses the old x in a swap. -/
def wrongSequential (e : Env) : List Id → List Id → Option Env
  | [], [] => some e
  | p::ps, x::xs => do let v ← e x; wrongSequential (put e p v) ps xs
  | _, _ => none
def pair : Env := put (put emptyEnv 7 42) 9 93
#guard ((transfer pair [7,9] [9,7]).bind (fun e => readAll e [7,9])) == some [93,42]
#guard ((wrongSequential pair [7,9] [9,7]).bind (fun e => readAll e [7,9])) == some [93,93]
#guard transfer pair [24,25] [7] |>.isNone
#guard transfer pair [24,25] [7,888] |>.isNone

/-- The branch skipping the defining block corresponds to Rust's rejected
invalid_dominance_and_unmetered_cycles_fail_closed fixture. -/
def diamond : Program
  | 0 => ⟨[0],[],[0],[⟨1,[]⟩,⟨2,[]⟩]⟩
  | 1 => ⟨[],[⟨0,[],some 1⟩],[],[⟨2,[]⟩]⟩
  | 2 => ⟨[],[],[1],[]⟩
  | _ => emptyBlock
theorem sibling_does_not_dominate : ¬ Dominates diamond 0 1 2 := by
  intro h
  have path : Path diamond 0 2 [2,0] := Path.next Path.root ⟨2,[]⟩ (by decide)
  have bad := h _ path
  simp at bad
#guard entered diamond 0 swapOps (fun b vs => if b == 0 then some (vs.headD 0) else some 0) 4 [1] == .missing
#guard entered diamond 0 swapOps (fun b vs => if b == 0 then some (vs.headD 0) else some 0) 4 [0] == .returned [1]

theorem typed_edge_snapshot {p : Program} {entry : Nat} {ty : Id → Nat}
    (w : WellFormed p entry ty) {b : Nat} {edge : Edge} (he : edge ∈ (p b).edges)
    {source target : Env} (h : transfer source (p edge.target).params edge.args = some target) :
    readAll target (p edge.target).params = readAll source edge.args ∧
      edge.args.map ty = (p edge.target).params.map ty := by
  exact ⟨simultaneous_arguments (List.nodup_append.mp (w.uniqueLocal edge.target)).1 h,
    (w.edges b edge he).1⟩

end BlockArgSsaWellFormed
