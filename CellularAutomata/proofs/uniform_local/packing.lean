import CellularAutomata.proofs.uniform_local.scan
import CellularAutomata.proofs.uniform_local.volume
import CellularAutomata.proofs.constructions.trace_kx
import CellularAutomata.proofs.advice_theory.local_horizon.fusion.async_full_line

/-!
# Compiling a packed transition

Work over the same free terms used for the lower bound, now with register
holes. Each control value chooses a finite term. The terms exist only at
compile time: the program uses just embedding, registers and transitions.
-/

namespace CellularAutomata.UniformLocal

variable {α β ι context : Type}

namespace Term

def plug (C : CellAutomaton α β) (values : ι → C.Q) : Term (α ⊕ ι) → C.Q
  | .leaf (.inl a) => C.embed a
  | .leaf (.inr i) => values i
  | .node l c r => C.δ (plug C values l) (plug C values c) (plug C values r)

def literal : Term α → Term (α ⊕ ι)
  | .leaf a => .leaf (.inl a)
  | .node l c r => .node l.literal c.literal r.literal

theorem plug_literal (C : CellAutomaton α β) (values : ι → C.Q) (t : Term α) :
    plug C values t.literal = t.eval C := by
  induction t with
  | leaf => rfl
  | node l c r hl hc hr => rw [literal, plug, hl, hc, hr, eval]

private def expr : Term (α ⊕ ι) → StateExpr α β ι context
  | .leaf (.inl a) => .embed (.read fun _ => a)
  | .leaf (.inr i) => .register i
  | .node l c r => .transition l.expr c.expr r.expr

private theorem eval_expr (C : CellAutomaton α β) (values : ι → C.Q) (env : context)
    (t : Term (α ⊕ ι)) : t.expr.eval C values env = plug C values t := by
  induction t with
  | leaf a => cases a <;> rfl
  | node l c r hl hc hr => rw [expr, StateExpr.eval, hl, hc, hr, plug]

noncomputable def table [Alphabet context] (entries : context → Term (α ⊕ ι)) :
    StateExpr α β ι context :=
  let index := Fintype.equivFin context
  .select index fun i => (entries (index.symm i)).expr

theorem eval_table [Alphabet context] (entries : context → Term (α ⊕ ι))
    (C : CellAutomaton α β) (values : ι → C.Q) (env : context) :
    (table entries).eval C values env = plug C values (entries env) := by
  simp only [table, StateExpr.eval_select, Equiv.symm_apply_apply, eval_expr]

end Term

namespace Packet

variable {q : ℕ} [NeZero q] {X Y : Type}

abbrev Block (q : ℕ) (X : Type) := Fin q → Fin (q+1) → X
abbrev Frame (q : ℕ) (X : Type) := AsyncHalfLine.State (Block q X)

def mapBlock (f : X → Y) (v : Block q X) : Block q Y := fun i => f ∘ v i

def mapFrame (f : X → Y) (s : Frame q X) : Frame q Y :=
  s.map fun (k,a,b) => (k, mapBlock f a, mapBlock f b)

private theorem map_read {U V : Type} (f : U → V) (k : Fin 3) (s : AsyncHalfLine.State U) :
    AsyncHalfLine.read k (s.map fun (i,a,b) => (i, f a, f b)) =
      (AsyncHalfLine.read k s).map f := by
  cases s with
  | none => rfl
  | some frame =>
    rcases frame with ⟨i,a,b⟩
    simp only [Option.map_some, AsyncHalfLine.read]
    split_ifs <;> rfl

omit [NeZero q] in
theorem map_step (f : X → Y)
    (step : Block q X → Block q X → Block q X → Block q X)
    (next : Block q Y → Block q Y → Block q Y → Block q Y)
    (commute : ∀ a b c, mapBlock f (step a b c) =
      next (mapBlock f a) (mapBlock f b) (mapBlock f c))
    (event : Option (Block q X)) (l c r : Frame q X) :
    mapFrame f (AsyncFullLine.step step event l c r) =
      AsyncFullLine.step next (event.map (mapBlock f)) (mapFrame f l) (mapFrame f c)
        (mapFrame f r) := by
  cases c with
  | none => cases event <;> rfl
  | some frame =>
    rcases frame with ⟨k,a,b⟩
    simp only [mapFrame, Option.map_some, AsyncFullLine.step, map_read]
    cases AsyncHalfLine.read k l <;> cases AsyncHalfLine.read k r <;> simp [commute]

variable [Alphabet α] [Alphabet β] (C : CellAutomaton α β)

private def packed (q : ℕ) [NeZero q] (C : CellAutomaton α β) : SpeedupAndTraceKx :=
  { k := q, α := α, β := β, C_orig := C }

-- Only these representation lemmas need the internals of the packed CA.
attribute [local semireducible] SpeedupAndTraceKx.C TraceKx.C

def machine (q : ℕ) [NeZero q] (C : CellAutomaton α β) :
    CellAutomaton (Fin q → α) (Fin q → β) where
  Q := Block q C.Q
  δ := (packed q C).C.δ
  embed := (packed q C).C.embed
  project v i := C.project (v 0 i.castSucc)

theorem sample (input : Config α) (k : ℕ) (i : Fin q) :
    (machine q C).trace (SpeedupKx.compress q input) (k+1) i =
      C.trace input (q*k + i.val) :=
  (packed q C).spec1 (c := input) (t1 := k) (t2 := i)

def initial (input : Fin q → α) : Block q (Term (α ⊕ ι)) :=
  fun i _ => .leaf (.inl (input i))

theorem map_initial (values : ι → C.Q) (input : Fin q → α) :
    mapBlock (Term.plug C values) (initial input) = (machine q C).embed input := rfl

private def history (patch : Config (Fin (q+1) → Term X)) :
    ℕ → Config (Fin (q+1) → Term X)
  | 0 => patch
  | t+1 => fun p =>
    let row := history patch t
    let last := Fin.last q
    Fin.snoc (Fin.tail (row p))
      (.node (row (p-1) last) (row p last) (row (p+1) last))

private def traceMachine (q : ℕ) [NeZero q] : TraceKx :=
  { k := q, α := α, β := β, C_orig := C }

private theorem map_history (values : ι → C.Q)
    (patch : Config (Fin (q+1) → Term (α ⊕ ι))) (t : ℕ) (p : ℤ) :
    Term.plug C values ∘ history patch t p =
      (traceMachine C q).C.nextt (fun z => Term.plug C values ∘ patch z) t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [history, Fin.comp_snoc, CellAutomaton.nextt_succ, CellAutomaton.next_apply,
      ← ih (p-1), ← ih p, ← ih (p+1)]
    rfl

/-- Unroll `q` steps on the three adjacent blocks, shifting the history
of each lane along with the actual CA update. -/
def transition (l c r : Block q (Term X)) : Block q (Term X) :=
  let patch := fun p : ℤ =>
    if p ≤ -(q : ℤ) then l (Fin.intCast 0) else
    if p < 0 then l (Fin.intCast (p+q)) else
    if p < q then c (Fin.intCast p) else r (Fin.intCast (p-q))
  fun i => history patch q i

theorem map_transition (values : ι → C.Q) (l c r : Block q (Term (α ⊕ ι))) :
    let interpret := mapBlock (q := q) (Term.plug C values)
    interpret (transition l c r) =
      (machine q C).δ (interpret l) (interpret c) (interpret r) := by
  let sp : SpeedupKx :=
    { k := q, α := α, β := Fin (q+1) → Option β, C_orig := (traceMachine C q).C }
  intro interpret
  funext i
  change (Term.plug C values ∘ history _ q (i : ℤ)) =
    (traceMachine C q).C.nextt (sp.local_config (interpret l) (interpret c) (interpret r))
      q (i : ℤ)
  rw [map_history]
  apply congrArg (fun config => (traceMachine C q).C.nextt config q (i : ℤ))
  funext p
  dsimp only [SpeedupKx.local_config, sp]
  split_ifs <;> rfl

end Packet
end CellularAutomata.UniformLocal
