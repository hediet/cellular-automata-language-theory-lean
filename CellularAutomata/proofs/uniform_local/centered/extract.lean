import CellularAutomata.proofs.uniform_local.centered.words
import CellularAutomata.proofs.advice_theory.chunks.collapse

/-!
# Extracting the backward scan

Log the finite controls and rightmost leaves seen by each transition.
The scan starts with a request for the result. It then requests at most
one slot per tick. Following a literal ends the scan, even when there is
input left. No target-state register is part of the log alphabet.
-/

namespace CellularAutomata.UniformLocal

variable {α Γ R S : Type}

theorem Term.fill_twice (t : Term (α ⊕ R)) (f : R → Term (α ⊕ S))
    (g : S → Term (α ⊕ Empty)) :
    (t.fill f).fill g = t.fill (fun i => (f i).fill g) := by
  induction t with
  | leaf x => cases x <;> rfl
  | node l m r hl hm hr => rw [Term.fill,Term.fill,hl,hm,hr,Term.fill]

namespace Table

open Flat (near)

variable (T : Table (Option α) (Option Γ))

abbrev Event := Option α ⊕ (Fin 3 → T.Cell (Option Γ))

def summary : T.Symbolic Empty → T.Cell (Option Γ) :=
  T.map fun t => t.close.last

private def reduce : T.Event → T.Cell (Option Γ)
  | .inl a => T.summary (T.beginCell a)
  | .inr row =>
    T.map (Term.edge (fun i => (row i.1).2 i.2)) (T.step fun i => (row i).1)

private theorem next_summary (row : Fin 3 → T.Symbolic Empty) :
    T.reduce (.inr (T.summary ∘ row)) = T.summary (T.advance row) := by
  refine Prod.ext rfl ?_
  funext i
  exact (Term.edge_fill _ _).symm

variable [Alphabet α] [Alphabet Γ]

set_option synthInstance.maxSize 256 in
instance : Alphabet T.Event where
  inh := ⟨.inl none⟩

def logCA : CArtTransducer α T.Event where
  Q := T.Event
  embed := Sum.inl
  δ l m r := .inr (T.reduce ∘ near l m r)
  project := id

private theorem summary_at (w : Word α) (t : ℕ) (p : ℤ) :
    T.reduce (T.logCA.nextt w t p) = T.summary (T.run w t p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [run,← next_summary,CellAutomaton.nextt_succ,CellAutomaton.next_apply]
    apply congrArg T.reduce
    change Sum.inr (T.reduce ∘ near _ _ _) = Sum.inr (T.summary ∘ near _ _ _)
    congr 1
    funext i
    simp only [Function.comp_apply,near]
    split_ifs <;> apply ih

theorem log_succ (w : Word α) (t : ℕ) (p : ℤ) :
    T.logCA.comp w (t+1) p =
      .inr (T.summary ∘ near (T.run w t (p-1)) (T.run w t p) (T.run w t (p+1))) := by
  rw [CellAutomaton.comp_apply,CellAutomaton.nextt_succ,
    CellAutomaton.next_apply]
  change Sum.inr (T.reduce ∘ near _ _ _) = Sum.inr (T.summary ∘ near _ _ _)
  congr 1
  funext i
  simp only [Function.comp_apply,near]
  split_ifs <;> apply summary_at

/-- `none` is halted; `some none` asks for the final readout. -/
abbrev Request := Option (Option T.Slot)

def plan (s : T.Symbolic R) : T.Request → Term (Option Γ ⊕ R)
  | none => .leaf (.inl none)
  | some none => T.finish s
  | some (some i) => s.2 i

private def value (s : T.Symbolic Empty) (i : T.Request) := (T.plan s i).close.spine

def instruction (i : T.Request) : T.Event → Option (Fin 3 × T.Slot) × Word Γ
  | .inl a => (none,T.value (T.beginCell a) i)
  | .inr row =>
    let t := T.plan (T.step fun j => (row j).1) i
    t.command fun j => (row j.1).2 j.2

private def instr (i : T.Request) (a : T.Event) : T.Request × Word Γ :=
  let c := T.instruction i a
  (c.1.map (fun j => some j.2),c.2)

def live (P : T.Slot → Prop) : T.Request → Prop
  | some (some i) => P i
  | _ => True

omit [Alphabet α] [Alphabet Γ] in
theorem planned {P} (h : T.Tracks P) (d : Fin 3 → T.Control) (i : T.Request)
    (hi : T.live P i) :
    (T.plan (T.step d) i).follows (fun j => j.1 = 1 ∧ P j.2) := by
  rcases i with _|(_|i)
  · trivial
  · exact Term.follows_fill (h.read _) (h.step d)
  · exact h.step _ _ hi

omit [Alphabet α] [Alphabet Γ] in
theorem plan_advance (row : Fin 3 → T.Symbolic Empty) (i : T.Request) :
    let c := T.instruction i (.inr (T.summary ∘ row))
    (T.plan (T.advance row) i).close.spine =
      (c.1.elim [] fun j => ((row j.1).2 j.2).close.spine) ++ c.2 := by
  let d := fun j => (row j).1
  let t := T.plan (T.step d) i
  let f := fun j : Fin 3 × T.Slot => (row j.1).2 j.2
  have sub : T.plan (T.advance row) i = t.fill f := by
    rcases i with _|(_|i)
    · rfl
    · exact (Term.fill_twice (T.read (T.step d).1) (T.step d).2 f).symm
    · rfl
  rw [sub]
  exact Term.spine_fill f t

omit [Alphabet α] [Alphabet Γ] in
private theorem backward {P} (h : T.Tracks P) (row : Fin 3 → T.Symbolic Empty)
    (i : T.Request) (hi : T.live P i) :
    let c := T.instr i (.inr (T.summary ∘ row))
    T.live P c.1 ∧ T.value (T.advance row) i = T.value (row 1) c.1 ++ c.2 := by
  simp only [instr,value,plan_advance]
  cases eq : (T.instruction i (.inr (T.summary ∘ row))).1 with
  | none => exact ⟨trivial,rfl⟩
  | some j =>
    have ok := Term.parent (T.planned h (fun j => (row j).1) i hi)
      (fun j => (T.summary (row j.1)).2 j.2) eq
    rcases j with ⟨dir,j⟩
    change dir = 1 ∧ P j at ok
    obtain ⟨rfl,hj⟩ := ok
    exact ⟨hj,rfl⟩

private def scan : FiniteStateTransducer T.Event (T.Request × T.Event) where
  Q := T.Request × (T.Request × T.Event)
  q0 := (some none,default)
  δ s a := ((T.instr s.1 a).1,s.1,a)
  f := Prod.snd

private def emit (z : T.Request × T.Event) := (T.instr z.1 z.2).2

private theorem scanned {P} (h : T.Tracks P) (w : Word α)
    (t : ℕ) (s : T.scan.Q) (hs : T.live P s.1) :
    (T.scan.scanr_q s ((List.range (t+1)).map (T.logCA.trace w))).flatMap T.emit =
      T.value (T.run w t 0) s.1 := by
  induction t generalizing s with
  | zero => exact List.append_nil _
  | succ t ih =>
    let row := near (T.run w t (0-1)) (T.run w t 0) (T.run w t (0+1))
    let a : T.Event := .inr (T.summary ∘ row)
    have step := T.backward h row s.1 hs
    rw [List.range_succ,List.map_append,List.map_singleton,CellAutomaton.trace_eq_comp T.logCA _ (t+1),
      log_succ,
      FiniteStateTransducer.scanr_q_append,List.flatMap_append,ih _ step.1]
    change T.value (row 1) (T.instr s.1 a).1 ++ ((T.instr s.1 a).2 ++ []) = _
    rw [List.append_nil]
    exact step.2.symm

/-- The plain Boolean endpoint contract suffices. Retention of input
and correctness for other lifts are conclusions, not hypotheses. -/
theorem Centered.chunked {T : Table (Option α) (Option Γ)} (h : T.Centered)
    {A : Advice α Γ}
    (ok : CellAutomaton.PreservesRtEndpointOn A (fun _ => True) (T.compile (β := Bool))) :
    A.IsChunked := by
  obtain ⟨P,h⟩ := h
  let B : TwoStageAdvice α (T.Request × T.Event) := ⟨_,T.logCA,T.scan⟩
  refine ⟨_,_,B,T.emit,?_⟩
  intro w
  by_cases ne : w = []
  · simp [ne]
  have nonempty : A w ≠ [] :=
    List.ne_nil_of_length_pos (by simpa using List.length_pos_of_ne_nil ne)
  have spec := T.scanned h w (w.length-1) T.scan.q0 trivial
  rw [Nat.sub_add_cancel (List.length_pos_of_ne_nil ne)] at spec
  refine spec.trans ?_
  change (T.finish (T.run w (w.length-1) 0)).close.spine = _
  rw [T.exact_term w ok ne,Term.spine_root _ nonempty]

end Table
end CellularAutomata.UniformLocal
