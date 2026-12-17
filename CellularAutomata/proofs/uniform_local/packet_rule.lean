import CellularAutomata.proofs.uniform_local.packing
import CellularAutomata.proofs.advice_theory.marked_prefix.eventual_acceptance

/-!
# An opaque-register local rule for packet producers

The fixed control runs the producer, a phase counter, a bounded input buffer,
and the ghost/modulo-three tag. The only target-dependent data are two
`q × (q+1)` arrays: the current and previous packed generations.
-/

namespace CellularAutomata.UniformLocal.Packet

open CellAutomaton
open scoped Fin.CommRing

variable {α Γ β X Y ι : Type} {q n : ℕ} [NeZero q]

private abbrev Window (α : Type) (N : ℕ) := {w : Word α // w.length < N+1}

private noncomputable instance [Alphabet α] (N : ℕ) : Alphabet (Window α N) := by
  letI : Fintype (Window α N) := (MarkedPrefix.finite_short_words (α := α) (N+1)).fintype
  letI : Inhabited (Window α N) := ⟨⟨[], by simp⟩⟩
  exact ⟨⟩

private def cap (N : ℕ) (w : Word α) : Window α N :=
  ⟨w.take N, Nat.lt_succ_of_le (List.length_take_le _ _)⟩

noncomputable def clock (α : Type) [Alphabet α] (q κ N : ℕ) [NeZero q] :
    CellAutomaton (Option α) (Word α × Fin q) where
  Q := Option α × Window α N × Fin q
  embed a := (a, cap N a.toList, 0)
  δ _ c r := (c.1, cap N (c.1.toList ++ r.2.1.val), c.2.2 + 1)
  project c := (c.2.1.val, c.2.2 - ↑κ)

private theorem cap_append (N : ℕ) (l r : Word α) :
    cap N (l ++ (cap N r).val) = cap N (l ++ r) := by
  apply Subtype.ext
  simp only [cap, List.take_append, List.take_take, Nat.min_eq_left (Nat.sub_le ..)]

variable [Alphabet α] (κ N : ℕ)

private theorem clock_state (w : Word α) (t p : ℕ) :
    (clock α q κ N).nextt w t p =
      (w[p]?, cap N ((w.drop p).take (t+1)), (↑t : Fin q)) := by
  induction t generalizing p with
  | zero =>
    have letter : word_to_config w p = w[p]? := by
      by_cases inside : p < w.length
      · rw [word_to_config_natcast_eq inside, List.getElem?_eq_getElem inside]
      · rw [word_to_config_apply, dif_neg (by omega), List.getElem?_eq_none (by omega)]
    rw [List.take_one, List.head?_drop]
    change (clock α q κ N).embed (word_to_config w p) = _
    rw [letter]
    rfl
  | succ t ih =>
    rw [nextt_succ, next_apply, ih p, ← Nat.cast_add_one, ih (p+1)]
    change (w[p]?, cap N (w[p]?.toList ++ (cap N ((w.drop (p+1)).take (t+1))).val),
      (↑t : Fin q)+1) = _
    rw [cap_append, show (w.drop p).take (t+1+1) =
        w[p]?.toList ++ (w.drop (p+1)).take (t+1) by
      rw [Nat.add_comm (t+1), List.take_add, List.take_one, List.head?_drop, List.drop_drop]]
    simp only [Nat.cast_succ]

theorem clock_final (w : Word α) :
    (clock α q κ N).trace w (w.length-1 + (κ+q)) =
      (w.take N, (↑(w.length-1) : Fin q)) := by
  unfold CellAutomaton.trace
  rw [comp_apply, ← Int.natCast_zero, clock_state, List.drop_zero,
    List.take_of_length_le (by omega)]
  simp [clock, cap]

abbrev Slot (q : ℕ) := Bool × Fin q × Fin (q+1)

def load (tag : Option (Fin 3)) (slots : Slot q → X) : Frame q X :=
  tag.map fun k => (k, (fun i j => slots (true,i,j)), fun i j => slots (false,i,j))

def store (dummy : X) (frame : Frame q X) (slot : Slot q) : X :=
  match frame with
  | none => dummy
  | some (_,a,b) => (if slot.1 then a else b) slot.2.1 slot.2.2

omit [NeZero q] in
private theorem load_store (f : X → Y) (dummy : X) (frame : Frame q X) :
    load (frame.map Prod.fst) (f ∘ store dummy frame) = mapFrame f frame := by
  cases frame <;> rfl

omit [NeZero q] in
private theorem map_load (f : X → Y) (tag : Option (Fin 3)) (slots : Slot q → X) :
    mapFrame f (load tag slots) = load tag (f ∘ slots) := by
  cases tag <;> rfl

variable (number : Slot q ≃ Fin n)

noncomputable def write [Alphabet X]
    (frames : X → Frame q (Term (Option Γ ⊕ ι))) (i : Fin n) :
    StateExpr (Option Γ) β ι X :=
  Term.table fun env => store (.leaf (.inl none)) (frames env) (number.symm i)

omit [NeZero q] in
private theorem eval_write [Alphabet X] (frames : X → Frame q (Term (Option Γ ⊕ ι)))
    (C : CellAutomaton (Option Γ) β) (values : ι → C.Q) (env : X) :
    load ((frames env).map Prod.fst)
        (fun s => (write number frames (number s)).eval C values env) =
      mapFrame (Term.plug C values) (frames env) := by
  simp only [write, Term.eval_table, Equiv.symm_apply_apply]
  exact load_store _ _ _

variable (source : CellAutomaton (Option α) (Option (Fin q → Option Γ)))

def start (a : Option α) : Frame q (Term (Option Γ ⊕ Empty)) :=
  (source.project (source.embed a)).map fun input => (0, initial input, initial input)

def advance {aux : Type}
    (env : Fin 3 → source.Q × aux × Option (Fin 3)) :
    Frame q (Term (Option Γ ⊕ (Fin 3 × Fin n))) :=
  let producer := source.δ (env 0).1 (env 1).1 (env 2).1
  let old := fun i => load (env i).2.2 fun s => Term.leaf (.inr (i, number s))
  AsyncFullLine.step transition ((source.project producer).map initial)
    (old 0) (old 1) (old 2)

variable (A : Advice α Γ)

/-- A short input selects its entire finite endpoint term. Otherwise select
the lane-zero state at the requested time within the current packet. -/
def result (reading : Word α × Fin q) : Term (Option Γ ⊕ Fin n) :=
  if reading.1.length < N then (root (A reading.1)).literal
  else .leaf (.inr (number (true, 0, reading.2.castSucc)))

noncomputable abbrev Control := source.Q × (clock α q κ N).Q × Option (Fin 3)

noncomputable def boot (a : Option α) : Control κ N source :=
  (source.embed a, (clock α q κ N).embed a, (start source a).map Prod.fst)

noncomputable def update (env : Fin 3 → Control κ N source) : Control κ N source :=
  (source.δ (env 0).1 (env 1).1 (env 2).1,
    (clock α q κ N).δ (env 0).2.1 (env 1).2.1 (env 2).2.1,
    (advance number source env).map Prod.fst)

noncomputable def rule (β : Type) : LocalRule (Option α) (Option Γ) β where
  Control := Control κ N source
  registers := n
  initialControl := boot κ N source
  initialState := write number (start source)
  nextControl := .read (update κ N number source)
  nextState := write number (advance number source)
  project := .project (Term.table fun env =>
    result N number A ((clock α q κ N).project env.2.1))

variable [Alphabet Γ] [Alphabet β] (C : CellAutomaton (Option Γ) β)

noncomputable abbrev sim := (rule κ N number source A β).compile C

def decode (cell : (sim κ N number source A C).Q) : Frame q C.Q :=
  load cell.1.2.2 (cell.2 ∘ number)

theorem decode_embed (a : Option α) :
    decode κ N number source A C ((sim κ N number source A C).embed a) =
      (source.project (source.embed a)).map fun input =>
        (0, (machine q C).embed input, (machine q C).embed input) := by
  change load ((start source a).map Prod.fst)
    (fun s => (write number (start source) (number s)).eval C Empty.elim a) = _
  rw [eval_write]
  simp only [start, mapFrame, Option.map_map, Function.comp_def, map_initial]

omit [Alphabet α] in
private theorem eval_advance {aux : Type} (env : Fin 3 → source.Q × aux × Option (Fin 3))
    (values : Fin 3 × Fin n → C.Q) :
    let old := fun i => load (env i).2.2 fun s => values (i, number s)
    let producer := source.δ (env 0).1 (env 1).1 (env 2).1
    mapFrame (Term.plug C values) (advance number source env) =
      AsyncFullLine.step (machine q C).δ ((source.project producer).map (machine q C).embed)
        (old 0) (old 1) (old 2) := by
  unfold advance
  rw [map_step _ _ _ (map_transition C values), map_load, map_load, map_load,
    Option.map_map, show mapBlock (Term.plug C values) ∘ initial = (machine q C).embed
      from funext (map_initial C values)]
  rfl

theorem decode_step (l c r : (sim κ N number source A C).Q) :
    decode κ N number source A C ((sim κ N number source A C).δ l c r) =
      AsyncFullLine.step (machine q C).δ
        ((source.project (source.δ l.1.1 c.1.1 r.1.1)).map (machine q C).embed)
        (decode κ N number source A C l) (decode κ N number source A C c)
        (decode κ N number source A C r) := by
  let cells := fun i : Fin 3 => if i.val = 0 then l else if i.val = 1 then c else r
  let env := fun i => (cells i).1
  let values := fun i : Fin 3 × Fin n => (cells i.1).2 i.2
  change load ((advance number source env).map Prod.fst)
    (fun s => (write number (advance number source) (number s)).eval C values env) = _
  rw [eval_write, eval_advance]
  rfl

omit [Alphabet Γ] [Alphabet β] in
theorem project_short (cell : (sim κ N number source A C).Q) (w : Word α) (i : Fin q)
    (reading : (clock α q κ N).project cell.1.2.1 = (w,i)) (short : w.length < N) :
    (sim κ N number source A C).project cell = C.project ((root (A w)).eval C) := by
  simp only [sim, rule, LocalRule.compile, ValueExpr.eval, Term.eval_table, reading,
    result, short, if_true, Term.plug_literal]

theorem project_long (cell : (sim κ N number source A C).Q) (w : Word α) (i : Fin q)
    (reading : (clock α q κ N).project cell.1.2.1 = (w,i)) (large : N ≤ w.length)
    (k : Fin 3) (current previous : Block q C.Q)
    (stored : decode κ N number source A C cell = some (k,current,previous)) :
    (sim κ N number source A C).project cell = (machine q C).project current i := by
  have active : (fun a b => cell.2 (number (true,a,b))) = current := by
    unfold decode load at stored
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp stored
    exact congrArg (fun frame => frame.2.1) eq
  simp only [sim, rule, LocalRule.compile, ValueExpr.eval, Term.eval_table, reading,
    result, Nat.not_lt.mpr large, if_false, Term.plug]
  rw [← active]
  rfl

end CellularAutomata.UniformLocal.Packet
