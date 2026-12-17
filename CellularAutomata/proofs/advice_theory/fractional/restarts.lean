import CellularAutomata.proofs.advice_theory.fields.prefix
import CellularAutomata.proofs.advice_theory.bounded_anticipation.disclosure

/-!
# Finite fractional pipelines with field restarts

Only a padded fractional prefix job is restarted, not an arbitrary pipeline.
The syntax tree is finite; the number of fields in one application need not be.
-/

namespace CellularAutomata.Fractional

inductive WithRestarts : {α Γ : Type} → [Alphabet α] → [Alphabet Γ] → Advice α Γ → Prop
  | old {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}
      (h : A ∈ finiteStageAdvices α Γ) : WithRestarts A
  | restart {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ} {b : Band}
      (h : A ∈ prefixLTAdvices b α Γ) : WithRestarts (Fields.each A)
  | comp {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]
      {A : Advice α β} {B : Advice β Γ} (a : WithRestarts A) (b : WithRestarts B) :
      WithRestarts (A.compose B)
  | zip {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]
      {A : Advice α β} {B : Advice α Γ} (a : WithRestarts A) (b : WithRestarts B) :
      WithRestarts (A.zip B)

def restartableAdvices (α Γ : Type) [Alphabet α] [Alphabet Γ] : Set (Advice α Γ) :=
  {A | WithRestarts A}

variable {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ] {A : Advice α Γ}

theorem WithRestarts.twoStage (h : A.IsTwoStageAdvice) : WithRestarts A :=
  .old ⟨1, .single (twoStage_subset_singleStageAt ⟨1,2,4,by decide,by decide⟩ ⟨h⟩)⟩

theorem WithRestarts.letterwise (f : α → Γ) :
    WithRestarts (⟨List.map f, by simp⟩ : Advice α Γ) := by
  have h := scan_singleStageAt ⟨1,2,4,by decide,by decide⟩ (FiniteStateTransducer.M_map f)
  simpa only [FiniteStateTransducer.advice, FiniteStateTransducer.M_map_scanr] using
    WithRestarts.old ⟨1, .single h⟩

theorem WithRestarts.map (h : WithRestarts A) (f : Γ → β) : WithRestarts (A.map f) :=
  h.comp (.letterwise f)

theorem WithRestarts.lift (h : WithRestarts A) (π : β → α) : WithRestarts (A.lift π) :=
  (WithRestarts.letterwise π).comp h

theorem WithRestarts.uniform (h : WithRestarts A) : A.IsUniformlyLocallySimulatable := by
  induction h with
  | old h => exact finiteStage_subset_uniform h
  | @restart _ _ _ _ A b h =>
    obtain ⟨F,blank,⟨hF⟩,rfl⟩ := h
    exact (Fields.band_threeStage b hF blank).uniform
  | comp _ _ a b => exact a.comp b
  | zip _ _ a b => exact a.zip b

theorem restartable_subset_uniform :
    restartableAdvices α Γ ⊆ Advice.uniformlyLocallySimulatableAdvices α Γ :=
  fun _ h => WithRestarts.uniform h

theorem restartable_iff_uniform_of_bounded (h : A.BoundedAnticipation) :
    WithRestarts A ↔ A.IsUniformlyLocallySimulatable :=
  ⟨WithRestarts.uniform, fun u =>
    .twoStage (h.weak_iff_twoStage.mp (h.weak_iff_uniform.mpr u)).some⟩

/-- A counterexample on any output alphabet gives one on bits, with the
same input alphabet. Test each output letter and multiplex the answers. -/
theorem restartable_iff_tests :
    WithRestarts A ↔ ∀ y : Γ, WithRestarts (A.map (fun x => decide (x = y))) := by
  refine ⟨fun h _ => h.map _, fun tests => ?_⟩
  have partialResult (s : Finset Γ) :
      WithRestarts (A.map (fun x => if x ∈ s then x else default)) := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : A.map (fun x => if x ∈ (∅ : Finset Γ) then x else default) =
          (⟨List.map (fun _ : α => (default : Γ)), by simp⟩ : Advice α Γ) := by
        apply advice_eq_iff
        funext w
        simp [List.map_const']
      rw [eq]
      exact .letterwise _
    | @insert y s _ ih =>
      let combine := fun p : Γ × Bool => if p.2 then y else p.1
      have eq : ((A.map (fun x => if x ∈ s then x else default)).zip
          (A.map (fun x => decide (x = y)))).map combine =
          A.map (fun x => if x ∈ insert y s then x else default) := by
        apply advice_eq_iff
        funext w
        apply List.ext_getElem (by simp)
        intro i hi _
        have hin : i < (A w).length := by simpa using hi
        by_cases same : (A w)[i] = y <;> simp [combine, same]
      rw [← eq]
      exact (ih.zip (tests y)).map combine
  have eq : A.map (fun x => if x ∈ (Finset.univ : Finset Γ) then x else default) = A := by
    apply advice_eq_iff
    funext w
    simp
  exact eq ▸ partialResult Finset.univ

theorem restartable_complete_iff_bits (α : Type) [Alphabet α] :
    (∀ (Γ : Type) [Alphabet Γ], restartableAdvices α Γ =
      Advice.uniformlyLocallySimulatableAdvices α Γ) ↔
    Advice.uniformlyLocallySimulatableAdvices α Bool ⊆ restartableAdvices α Bool := by
  constructor
  · intro h
    rw [h Bool]
  intro bits Γ _
  refine Set.Subset.antisymm restartable_subset_uniform ?_
  intro A h
  change A.IsUniformlyLocallySimulatable at h
  refine (restartable_iff_tests (A := A)).mpr fun y => ?_
  let f := fun x : Γ => decide (x = y)
  apply bits (a := A.map f)
  rw [show A.map f = A.compose (⟨List.map f, by simp⟩ : Advice Γ Bool) from rfl]
  exact h.comp (UniformLocal.letterwise_simulatable f)

end CellularAutomata.Fractional
