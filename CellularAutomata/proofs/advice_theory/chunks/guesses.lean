import CellularAutomata.proofs.advice_theory.chunks.balance
import CellularAutomata.proofs.advice_theory.chunks.collapse
import CellularAutomata.proofs.advice_theory.packet_restarts.choice

/-!
# A finite cover by unchecked chunks

A failed guess can have any length. Test its length on its two-stage
word and replace unbalanced guesses by blanks. The graph test can then
select among honest length-preserving candidates.
-/

namespace CellularAutomata.Chunks

open Fractional

variable {α Γ X ι : Type} [Alphabet α] [Alphabet Γ] [Alphabet X]

def Guess (g : Word α → Word Γ) : Prop :=
  ∃ (X : Type) (_ : Alphabet X) (T : TwoStageAdvice α X) (f : X → Word Γ),
    ∀ w, (T.advice w).flatMap f = g w

private def emit (f : X → Word Γ) (a : X × Bool) : Word Γ :=
  if a.2 then f a.1 else [default]

omit [Alphabet X] in
private theorem expand (f : X → Word Γ) (w : Word X) (b : Bool) :
    (w ⨂ List.replicate w.length b).flatMap (emit f) =
      if b then w.flatMap f else List.replicate w.length default := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons,List.replicate_succ,List.zip_cons_cons,List.flatMap_cons,ih]
    cases b <;> simp [emit,List.replicate_succ]

theorem Guess.repair {g : Word α → Word Γ} (h : Guess g) :
    ∃ B : Advice α Γ, WithRestarts B ∧ ∀ w, (g w).length = w.length → B w = g w := by
  classical
  obtain ⟨X,inst,T,f,eq⟩ := h
  let good : Language X := {v | (v.flatMap f).length = v.length}
  let signal := Advice.broadcastLanguage_two_stage_of_language_rt good (Balance.length_rt f)
  let U := zip_two_stage T (compose_two_stage signal.witness T)
  let B : Advice α Γ :=
    ⟨fun w => if (g w).length = w.length then g w else List.replicate w.length default,
      fun w => by split <;> simp_all only [List.length_replicate]⟩
  refine ⟨B,restartable_iff_chunked.mpr ⟨_,_,U,emit f,?_⟩,fun w balanced =>
    ite_eq_left balanced⟩
  intro w
  rw [zip_spec,compose_two_stage_spec,Function.comp_apply,signal.spec]
  change (T.advice w ⨂ List.replicate (T.advice w).length (decide (T.advice w ∈ good))).flatMap
    (emit f) = _
  rw [expand]
  have test : T.advice w ∈ good ↔ (g w).length = w.length := by
    change ((T.advice w).flatMap f).length = (T.advice w).length ↔ _
    rw [eq,advice_len]
  simp only [decide_eq_true_eq,test,eq,advice_len]
  rfl

theorem of_guesses [Fintype ι] {A : Advice α Γ}
    (graph : A.graph_language ∈ ℒ (CA_rt (α × Γ)))
    (g : ι → Word α → Word Γ) (compute : ∀ i, Guess (g i))
    (hit : ∀ w, w ≠ [] → ∃ i, g i w = A w) : WithRestarts A := by
  choose B hB agrees using fun i => (compute i).repair
  apply restartable_of_cover graph B hB
  intro w ne
  obtain ⟨i,eq⟩ := hit w ne
  exact ⟨i,(agrees i w (by rw [eq,advice_len])).trans eq⟩

end CellularAutomata.Chunks
