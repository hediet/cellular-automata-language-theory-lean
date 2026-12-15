import CslibFrontier.Computability.Automata.Cellular
import CellularAutomata.proofs.constructions.linear_time_speedup

/-!
# Agreement with CSLib Frontier's cellular automata

Frontier requires a quiescent blank and an injective input map. Both can be
arranged without spending a round. We first compare the models at the same
clock, then use linear speedup to match the two conventions for linear time.
-/

namespace CellularAutomata.Frontier

open Cslib.Automata.CA

variable {α : Type}

private theorem initial_eq (A : Recognizer α) (w : Word α) :
    A.initial w = fun i => (word_to_config w i).elim A.blank A.input := by
  funext i
  cases i with
  | negSucc n =>
    show A.blank = (word_to_config w (.negSucc n)).elim A.blank A.input
    simp [word_to_config]
  | ofNat i =>
    show w[i]?.elim A.blank A.input = (word_to_config w i).elim A.blank A.input
    simp [word_to_config, getElem?_def]

-- A Frontier recognizer already has the required dynamics; only the readout changes.
private theorem ofRecognizer (A : Recognizer α) (time : ℕ → ℕ) :
    ∃ C : tCellAutomaton ⟨time, fun _ => 0⟩ α, A.accepts time = C.L := by
  classical
  let C : tCellAutomaton ⟨time, fun _ => 0⟩ α :=
    { Q := A.State
      alphabetQ := { fin := Fintype.ofFinite A.State, inh := ⟨A.blank⟩ }
      δ := A.rule
      embed letter := letter.elim A.blank A.input
      project q := decide (q ∈ A.accept) }
  refine ⟨C, ?_⟩
  ext w
  rw [A.mem_accepts, initial_eq, tCellAutomaton.elem_L_iff]
  exact decide_eq_true_iff.symm

variable [Alphabet α]

-- The tag distinguishes letters even when their embedded states coincide.
-- Acceptance ignores it at round zero, and the first update erases it.
private def tagged (C : LCellAutomaton α) (h : C.quiescent C.border) : Recognizer α where
  State := C.Q × Option α
  input := ⟨fun a => (C.inner a, some a), fun _ _ e => Option.some.inj (congrArg Prod.snd e)⟩
  blank := (C.border, none)
  rule l c r := (C.δ l.1 c.1 r.1, none)
  quiescent := Prod.ext (C.quiescent_iff.mp h) rfl
  accept := {q | C.project q.1 = true}

private theorem tagged_spec (C : LCellAutomaton α) (h : C.quiescent C.border)
    (time : ℕ → ℕ) (w : Word α) :
    w ∈ (tagged C h).accepts time ↔ C.comp w (time w.length) 0 = true := by
  let A := tagged C h
  let forget : (ℤ → A.State) → Config C.Q := fun row i => (row i).1
  have initial : forget (A.initial w) = CellAutomaton.embed_config (C := C) (word_to_config w) := by
    rw [initial_eq]
    funext i
    show ((word_to_config w i).elim A.blank A.input).1 = C.embed (word_to_config w i)
    cases word_to_config w i <;> rfl
  have step : Function.Semiconj forget A.step C.next := fun _ => rfl
  rw [Recognizer.mem_accepts]
  show C.project (forget (A.step^[time w.length] (A.initial w)) 0) = true ↔ _
  rw [step.iterate_right _ _, initial]
  rfl

-- Every nonempty word's forward cone contains the origin. On empty input
-- the two borders already project to the same answer at time zero.
private theorem normalized_origin (C : LCellAutomaton α) (time : ℕ → ℕ) (h0 : time 0 = 0)
    (w : Word α) :
    (QuiescentBorder.mk C).C.comp w (time w.length) 0 = C.comp w (time w.length) 0 := by
  by_cases hw : w = []
  · subst w
    rw [List.length_nil, h0]
    show C.project C.border = C.project C.border
    rfl
  · have positive := List.length_pos_iff.mpr hw
    have inside : (0 : ℤ) ∈ WordCone w (time w.length) := by
      rw [WordCone_mem]
      omega
    exact ((QuiescentBorder.mk C).spec w positive _ 0).trans (ite_eq_left inside)

/-- The models agree at every origin-reading clock that reads `[]` at round zero. -/
theorem languagesAt_eq (α : Type) [Alphabet α] (time : ℕ → ℕ) (h0 : time 0 = 0) :
    Cslib.Automata.CA.languagesAt α time = ℒ (tCellAutomaton ⟨time, fun _ => 0⟩ α) := by
  ext L
  constructor
  · rintro ⟨A, rfl⟩
    show ∃ C : tCellAutomaton ⟨time, fun _ => 0⟩ α, A.accepts time = C.L
    exact ofRecognizer A time
  · rintro ⟨C, rfl⟩
    show ∃ A : Recognizer α, A.accepts time = C.L
    let normalized := QuiescentBorder.mk C.toCellAutomaton
    refine ⟨tagged normalized.C normalized.C_border_quiescent, ?_⟩
    ext w
    rw [tagged_spec, normalized_origin C.toCellAutomaton time h0]
    rfl

/-- Both real-time classes observe the origin at `n - 1`. -/
theorem realTime_eq (α : Type) [Alphabet α] :
    Cslib.Automata.CA.realTime α = ℒ (CA_rt α) :=
  languagesAt_eq α (fun n => n - 1) rfl

/-- Frontier's exact `2n` clock agrees with allowing an arbitrary fixed `c(n - 1)`. -/
theorem linearTime_eq (α : Type) [Alphabet α] :
    Cslib.Automata.CA.linearTime α = ℒ (CA_lt α) := by
  calc
    Cslib.Automata.CA.linearTime α = ℒ (CA_2n_proper α) :=
      languagesAt_eq α (fun n => 2 * n) rfl
    _ = ℒ (CA_2n α) := ca_2n_eq_ca_2n_proper.symm
    _ = ℒ (CA_lt α) := ca_2n_eq_ca_lt

end CellularAutomata.Frontier
