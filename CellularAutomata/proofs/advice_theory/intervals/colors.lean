import CellularAutomata.proofs.advice_theory.intervals.closure

namespace CellularAutomata.Intervals

open UniformLocal

variable {σ α Γ : Type} [Alphabet σ] [Alphabet α] [Alphabet Γ] {k : ℕ}

/-- Store a separate output at each color, even where jobs overlap. -/
def layers (A : Fin k → Advice σ Γ) : Advice σ (Fin k → Γ) where
  f w := List.ofFn fun i : Fin w.length => fun j => (A j w)[i.val]'(by simp)
  len _ := List.length_ofFn

theorem layers_closed (A : Fin k → Advice σ Γ) (h : ∀ j, Nonempty (A j).rt_closed) :
    Nonempty (layers A).rt_closed := by
  induction k with
  | zero =>
    let empty : σ → Fin 0 → Γ := fun _ => Fin.elim0
    have eq : layers A = (⟨fun w => w.map empty,by simp⟩ : Advice σ (Fin 0 → Γ)) := by
      apply advice_eq_iff
      funext w
      apply List.ext_getElem (by simp)
      intro i _ _
      funext j; exact Fin.elim0 j
    rw [eq]
    exact ⟨(letterwise_simulatable empty).toRtClosed⟩
  | succ k ih =>
    let tail := layers (fun j : Fin k => A j.succ)
    let join : Γ × (Fin k → Γ) → Fin (k+1) → Γ := fun x => Fin.cons x.1 x.2
    let post : Advice (Γ × (Fin k → Γ)) (Fin (k+1) → Γ) := ⟨fun w => w.map join,by simp⟩
    have eq : layers A = ((A 0).zip tail).compose post := by
      apply advice_eq_iff
      funext w
      apply List.ext_getElem (by simp)
      intro i _ _
      funext j
      cases j using Fin.cases <;> simp [layers,tail,Advice.zip,Advice.compose,post,join]
    rw [eq]
    obtain ⟨ht⟩ := ih (fun j => A j.succ) (fun j => h j.succ)
    exact ⟨Advice.rt_closed_compose_rt_closed _ _
      (Advice.rt_closed_zip _ _ (h 0).some ht) (letterwise_simulatable join).toRtClosed⟩

/-- Overlap between colors is unrestricted. The coloring must be obtainable
by the preparations, not supplied to the consumer as extra advice. -/
theorem colored {A : Fin k → Advice σ Γ} {prep : Fin k → Advice σ (Letter α)}
    {F : Fin k → Advice α Γ} {blank : Fin k → Γ} {D K : Fin k → ℕ}
    (jobs : ∀ j, (F j).IsLtAdvice) (prepare : ∀ j, (prep j).rt_closed)
    (plan : ∀ j w, Plan (D j) (K j) (F j) (blank j) (prep j w) (A j w)) :
    Nonempty (layers A).retainInput.rt_closed := by
  obtain ⟨h⟩ := layers_closed A (fun j => closed (jobs j) (prepare j) (plan j))
  exact ⟨Advice.rt_closed_retainInput _ h⟩

end CellularAutomata.Intervals
