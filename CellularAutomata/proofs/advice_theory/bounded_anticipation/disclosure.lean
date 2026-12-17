import CellularAutomata.proofs.advice_theory.bounded_anticipation.diary_decode

namespace CellularAutomata

namespace BoundedAnticipation

open FiniteStateTransducer

variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

/-- At position `i` the state holds the diary entries at `i..i+a`, with
missing entries beyond the right edge. Use the same decoder as the delayed CA. -/
private def scan (a : ℕ) (Γ : Type) [Alphabet Γ] :
    FiniteStateTransducer (Fin (a+1) → Option Γ) Γ where
  Q := Fin (a+1) → Option (Fin (a+1) → Option Γ)
  q0 := fun _ => none
  δ s x := Fin.cases (some x) (fun j => s j.castSucc)
  f s := decode fun j => some ((s j).getD default, (s j).isNone)

private theorem window (a : ℕ) (v : Word (Fin (a+1) → Option Γ)) (j : Fin (a+1)) :
    (scan a Γ).scanr_reduce v j = v[j.val]? := by
  induction v generalizing j with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scanr_reduce_cons]
    refine Fin.cases rfl (fun l => ?_) j
    exact ih l.castSucc

/-- No closure hypothesis is needed for the advised probe itself. -/
def disclosure (A : Advice α Γ) (a : ℕ) (ha : A.HasAnticipation a) :
    A.finite_rt_disclosure where
  Δ := Fin (a+1) → Option Γ
  probe := probe A a
  M := scan a Γ
  spec w := by
    let v := (probe A a).disclosure w
    have len : v.length = w.length := by simp [v, Advice.RtProbe.disclosure]
    apply List.ext_getElem (by simp)
    intro i h _
    have hv : i < v.length := by simpa [v] using h
    have hi : i < w.length := by omega
    let values := fun j : Fin (a+1) =>
      if i+j.val < w.length then (probe A a).value (w.take (i+j.val+1)) else default
    have read := scanr_get'_eq2 (M := scan a Γ) v ⟨i,hv⟩
    simp only [Fin.getElem_fin] at read
    let state := (scan a Γ).scanr_reduce (v.drop i)
    have samples : (fun j => some ((state j).getD default, (state j).isNone)) =
        fun j : Fin (a+1) => some (values j, decide (w.length ≤ i+j.val)) := by
      funext j
      unfold state
      rw [window, List.getElem?_drop]
      by_cases inside : i+j.val < v.length
      · rw [List.getElem?_eq_getElem inside]
        simp [v, Advice.RtProbe.disclosure, Advice.FreeProbe.disclosure_getElem, values,
          show i+j.val < w.length by omega, show ¬w.length ≤ i+j.val by omega]
      · rw [List.getElem?_eq_none (by omega)]
        simp [values, show w.length ≤ i+j.val by omega, show ¬i+j.val < w.length by omega]
    refine read.trans ?_
    change decode (fun j => some ((state j).getD default, (state j).isNone)) = _
    rw [samples, decode_samples a w.length i hi]
    unfold values
    rw [ite_eq_left (by dsimp [selectedSlot]; omega), latest_probe_symbol A a ha w i hi,
      List.getElem?_eq_getElem (by simpa)]
    rfl

end BoundedAnticipation

theorem Advice.BoundedAnticipation.disclosure {α Γ : Type} [Alphabet α] [Alphabet Γ]
    {A : Advice α Γ} (h : A.BoundedAnticipation) : Nonempty A.finite_rt_disclosure := by
  obtain ⟨a,ha⟩ := h
  exact ⟨CellularAutomata.BoundedAnticipation.disclosure A a ha⟩

theorem Advice.BoundedAnticipation.weak_iff_twoStage {α Γ : Type} [Alphabet α] [Alphabet Γ]
    {A : Advice α Γ} (h : A.BoundedAnticipation) :
    Nonempty A.weak_rt_closed ↔ Nonempty A.IsTwoStageAdvice := by
  rw [← weak_rt_closed_and_finite_rt_disclosure_iff_two_stage]
  exact ⟨fun cl => ⟨cl, h.disclosure⟩, And.left⟩

end CellularAutomata
