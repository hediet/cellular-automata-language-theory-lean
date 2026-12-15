import CellularAutomata.proofs.uniform_local.correctness
import CellularAutomata.proofs.advice_theory.compose_trace_rt.compose_two_stage

/-!
# Right-to-left finite scans are uniformly locally simulatable

The control transports one input symbol. An opaque register for each scan
state speculates about the unknown right boundary of the current cone.
At the RT endpoint the symbol in control is the last input letter, so the
correct register can be selected without looking inside any target state.
-/

namespace CellularAutomata.UniformLocal

open CellAutomaton FiniteStateTransducer

namespace StateExpr

variable {input output registers context : Type} {n : ℕ} [NeZero n]

/-- Compile a finite control-dependent choice into ordinary branches. -/
def select (index : context → Fin n) (entry : Fin n → StateExpr input output registers context) :
    StateExpr input output registers context :=
  (List.finRange n).foldr (fun i rest =>
    .branch (.read fun c => index c == i) (entry i) rest) (entry 0)

theorem eval_select (index : context → Fin n)
    (entry : Fin n → StateExpr input output registers context)
    (C : CellAutomaton input output) (values : registers → C.Q) (c : context) :
    (select index entry).eval C values c = (entry (index c)).eval C values c := by
  let choose := fun i rest => StateExpr.branch
    (.read fun env => index env == i) (entry i) rest
  suffices correct : ∀ indices : List (Fin n), index c ∈ indices →
      (indices.foldr choose (entry 0)).eval C values c = (entry (index c)).eval C values c from
    correct _ (List.mem_finRange _)
  intro indices
  induction indices with
  | nil => simp
  | cons i indices ih =>
    intro mem
    simp only [List.foldr_cons, choose, StateExpr.eval, ValueExpr.eval]
    by_cases here : index c = i
    · simp [here]
    · rw [if_neg (by simpa using here)]
      exact ih ((List.mem_cons.mp mem).resolve_left here)

end StateExpr

namespace Scan

variable {α β output : Type} [Alphabet α] [Alphabet β] [Alphabet output]
  {n : ℕ} [NeZero n] (M : FiniteStateTransducer α β) (number : M.Q ≃ Fin n)

def rule (output : Type) : LocalRule (Option α) (Option β) output where
  Control := Option α
  registers := n
  initialControl := id
  initialState i := .embed (.read fun letter => letter.map (fun _ => M.f (number.symm i)))
  nextControl := .read fun letters => letters 2
  nextState i :=
    let center := fun letters : Fin 3 → Option α => M.δ? (number.symm i) (letters 1)
    let left := fun letters => M.δ? (center letters) (letters 0)
    .transition
      (.select (number ∘ left) fun j => .register (0, j))
      (.select (number ∘ center) fun j => .register (1, j))
      (.register (2, i))
  project := .project (.select (fun letter => number (M.δ? M.q0 letter)) .register)

variable (target : CellAutomaton (Option β) output)

/-- Decode only in the proof, to reuse the backwards FSM invariant. -/
private def decode (cell : Option α × (Fin n → target.Q)) :
    Option α × (M.Q → target.Q) :=
  (cell.1, cell.2 ∘ number)

private theorem initial (letter : Option α) :
    decode M number target (((rule M number output).compile target).embed letter) =
      (backwards_fsm.C' ⟨M, target⟩).embed letter := by
  cases letter <;> simp [decode, rule, LocalRule.compile, StateExpr.eval, ValueExpr.eval,
    backwards_fsm.C', Function.comp_def]

private theorem step (l c r : Option α × (Fin n → target.Q)) :
    decode M number target (((rule M number output).compile target).δ l c r) =
      (backwards_fsm.C' ⟨M, target⟩).δ
        (decode M number target l) (decode M number target c) (decode M number target r) := by
  refine Prod.ext rfl ?_
  funext q
  simp [decode, rule, LocalRule.compile, StateExpr.eval, ValueExpr.eval,
    StateExpr.eval_select, backwards_fsm.C']

private theorem run (w : Word α) (t : ℕ) (p : ℤ) :
    decode M number target (((rule M number output).compile target).nextt w t p) =
      (backwards_fsm.C' ⟨M, target⟩).nextt w t p := by
  induction t generalizing p with
  | zero => exact initial M number target (word_to_config w p)
  | succ t ih =>
    rw [nextt_succ, next_apply, step, ih, ih, ih, nextt_succ, next_apply]

private theorem finish (e : backwards_fsm.Params) (w : Word e.α) :
    let t := w.length-1
    let cell := (backwards_fsm.C' e).nextt w t 0
    cell.2 (e.M.δ? e.M.q0 cell.1) = e.C.nextt (e.M.scanr w) t 0 := by
  intro t cell
  have beyond : w.length ≤ (0 + (t : ℤ) + 1).toNat := by unfold t; omega
  have suffix := e.M.scanr_reduce'? w (0 + (t : ℤ))
  rw [List.drop_eq_nil_of_le beyond, scanr_reduce_empty] at suffix
  unfold cell
  rw [(backwards_fsm.inv e w t 0).2, ← suffix]
  exact (backwards_fsm.inv e w t 0).1

theorem endpoint (output : Type) [Alphabet output] :
    PreservesRtEndpointOn M.advice (fun _ => True) (rule M number output).compile := by
  intro target w _ _
  let t := w.length-1
  let cell := ((rule M number output).compile target).nextt w t 0
  let table := decode M number target cell
  calc
    ((rule M number output).compile target).trace w t =
        target.project (table.2 (M.δ? M.q0 table.1)) := by
      change ((rule M number output).compile target).project cell = _
      simp only [table, decode, rule, LocalRule.compile, ValueExpr.eval, StateExpr.eval_select,
        StateExpr.eval, Function.comp_apply]
    _ = target.trace (M.advice w) t := by
      unfold table cell
      rw [run]
      exact congrArg target.project (finish ⟨M, target⟩ w)

end Scan

/-- Pair the scan with identity after relabelling, so the target receives
the entire lifted input alongside the scan output. -/
theorem scan_simulatable {α β : Type} [Alphabet α] [Alphabet β]
    (M : FiniteStateTransducer α β) : M.advice.IsUniformlyLocallySimulatable := by
  intro σ _ π output _
  let paired := M_id σ ⨂₂ (M ⊚ M_map π)
  have eq : paired.advice = (M.advice.lift π).retainInput := by
    apply advice_eq_iff
    funext w
    rw [Advice.retainInput_apply]
    simp [paired, FiniteStateTransducer.advice, Advice.lift]
  rw [← eq]
  let number := Fintype.equivFin paired.Q
  exact ⟨.localRule (Scan.rule paired number output), Scan.endpoint paired number output⟩

end CellularAutomata.UniformLocal
