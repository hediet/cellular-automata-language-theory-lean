import CellularAutomata.proofs.advice_theory.fractional.instances
import CellularAutomata.proofs.advice_theory.rt_closed.of_compose
import CellularAutomata.proofs.advice_theory.rt_closed.of_zip

namespace CellularAutomata

def Advice.twoStageAdvices (α Γ : Type) [Alphabet α] [Alphabet Γ] : Set (Advice α Γ) :=
  { A | Nonempty A.IsTwoStageAdvice }

def Advice.rtClosedAdvices (α Γ : Type) [Alphabet α] [Alphabet Γ] : Set (Advice α Γ) :=
  { A | Nonempty A.rt_closed }

namespace Fractional

open MarkedPrefix

/-- One local producer on the band's fixed canonical marker, followed by one
right-to-left finite-state scan of the *whole* decoded word. -/
inductive SingleStageAt (band : Band) {α Γ : Type} [Alphabet α] [Alphabet Γ] :
    Advice α Γ → Prop
  | scan {Δ : Type} [Alphabet Δ] {U : Advice α Δ}
      (producer : Bent band.selector U) (M : FiniteStateTransducer Δ Γ) :
      SingleStageAt band (U.compose M.advice)

abbrev singleStageAdvicesAt (band : Band) (α Γ : Type) [Alphabet α] [Alphabet Γ] :
    Set (Advice α Γ) := { A | SingleStageAt band A }

/-- The band may vary with the presentation, never with the input word. -/
def singleStageAdvices (α Γ : Type) [Alphabet α] [Alphabet Γ] : Set (Advice α Γ) :=
  { A | ∃ band, SingleStageAt band A }

/-- Padded LT transformations of exactly the prefix selected for this band.
This class does not require the transform to output a trace as well. -/
def prefixLTAdvices (band : Band) (α Γ : Type) [Alphabet α] [Alphabet Γ] :
    Set (Advice α Γ) :=
  { A | ∃ (F : Advice α Γ) (blank : Γ),
    Nonempty F.IsLtAdvice ∧ prefixTransform band.selector.lengths F blank = A }

/-- Finite typed pipelines. `k` counts generator occurrences (also on parallel
branches), not runtime ticks. Each generator chooses its own fixed band. -/
inductive Stages : {α Γ : Type} → [Alphabet α] → [Alphabet Γ] → ℕ → Advice α Γ → Prop
  | single {α Γ : Type} [Alphabet α] [Alphabet Γ] {band A}
      (layer : SingleStageAt band A) : Stages (α := α) (Γ := Γ) 1 A
  | comp {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ] {m n}
      {A : Advice α β} {B : Advice β Γ} (first : Stages m A) (next : Stages n B) :
      Stages (m+n) (A.compose B)
  | zip {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ] {m n}
      {A : Advice α β} {B : Advice α Γ} (left : Stages m A) (right : Stages n B) :
      Stages (m+n) (A.zip B)

def finiteStageAdvices (α Γ : Type) [Alphabet α] [Alphabet Γ] : Set (Advice α Γ) :=
  { A | ∃ k, Stages k A }

variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

/-- A bare bent readout is one stage: let the scan copy its input. -/
theorem Bent.singleStage {band : Band} {A : Advice α Γ} (producer : Bent band.selector A) :
    SingleStageAt band A := by
  have copy := SingleStageAt.scan producer (FiniteStateTransducer.M_id Γ)
  have eqn : A.compose (FiniteStateTransducer.M_id Γ).advice = A := by
    apply advice_eq_iff
    simp [Advice.compose, FiniteStateTransducer.advice, Function.comp_def]
  exact eqn ▸ copy

theorem prefixLT_subset_singleStageAt (band : Band) :
    prefixLTAdvices band α Γ ⊆ singleStageAdvicesAt band α Γ := by
  rintro _ ⟨F, blank, ⟨hF⟩, rfl⟩
  exact (prefixLT band hF blank).singleStage

theorem twoStage_subset_singleStageAt (band : Band) :
    Advice.twoStageAdvices α Γ ⊆ singleStageAdvicesAt band α Γ := by
  rintro _ ⟨⟨presentation, rfl⟩⟩
  exact SingleStageAt.scan (cart band.selector presentation.C) presentation.M

private def scanAsTwoStage (M : FiniteStateTransducer α Γ) : M.advice.IsTwoStageAdvice where
  witness := ⟨α, ca_trace_id_word α, M⟩
  spec := by
    apply advice_eq_iff
    simp [TwoStageAdvice.advice, FiniteStateTransducer.advice]

/-- In particular, letter maps, identities, and projections are available as
`M_map` scans. Pairing with the identity retains the original input. -/
theorem scan_singleStageAt (band : Band) (M : FiniteStateTransducer α Γ) :
    SingleStageAt band M.advice :=
  twoStage_subset_singleStageAt band ⟨scanAsTwoStage M⟩

theorem singleStageAt_subset_singleStage (band : Band) :
    singleStageAdvicesAt band α Γ ⊆ singleStageAdvices α Γ := fun _ h => ⟨band, h⟩

theorem singleStage_subset_finiteStage :
    singleStageAdvices α Γ ⊆ finiteStageAdvices α Γ := by
  rintro _ ⟨_, layer⟩
  exact ⟨1, .single layer⟩

theorem prefixLT_subset_finiteStage (band : Band) :
    prefixLTAdvices band α Γ ⊆ finiteStageAdvices α Γ :=
  (prefixLT_subset_singleStageAt band).trans
    ((singleStageAt_subset_singleStage band).trans singleStage_subset_finiteStage)

private theorem Stages.positive {k : ℕ} {A : Advice α Γ} (h : Stages k A) : 0 < k := by
  induction h <;> omega

theorem stages_one_iff {A : Advice α Γ} : Stages 1 A ↔ A ∈ singleStageAdvices α Γ := by
  constructor
  · intro h
    generalize he : 1 = k at h
    cases h with
    | single layer => exact ⟨_, layer⟩
    | comp first next => have := first.positive; have := next.positive; omega
    | zip left right => have := left.positive; have := right.positive; omega
  · rintro ⟨_, layer⟩
    exact .single layer

theorem SingleStageAt.sound {band : Band} {A : Advice α Γ} (h : SingleStageAt band A) :
    Nonempty A.rt_closed := by
  cases h with
  | @scan Δ _ U producer M =>
    let scan := scanAsTwoStage M
    exact ⟨Advice.rt_closed_compose_rt_closed U M.advice producer.rt_closed
      (scan.spec ▸ two_stage_is_rt_closed scan.witness)⟩

theorem Stages.sound {k : ℕ} {A : Advice α Γ} (h : Stages k A) :
    Nonempty A.rt_closed := by
  induction h with
  | single layer => exact layer.sound
  | comp _ _ first next =>
    exact ⟨Advice.rt_closed_compose_rt_closed _ _ first.some next.some⟩
  | zip _ _ left right => exact ⟨Advice.rt_closed_zip _ _ left.some right.some⟩

theorem finiteStage_subset_rtClosed :
    finiteStageAdvices α Γ ⊆ Advice.rtClosedAdvices α Γ := by
  rintro _ ⟨_, stages⟩
  exact stages.sound

/-- One-stage completeness would assert *both* that iteration collapses and
that finite-stage presentations exhaust semantic RT closure. Neither follows
from soundness. -/
theorem singleStage_eq_rtClosed_iff :
    singleStageAdvices α Γ = Advice.rtClosedAdvices α Γ ↔
      singleStageAdvices α Γ = finiteStageAdvices α Γ ∧
      finiteStageAdvices α Γ = Advice.rtClosedAdvices α Γ := by
  constructor
  · intro complete
    have reverseInclusion : finiteStageAdvices α Γ ⊆ singleStageAdvices α Γ := by
      rw [complete]
      exact finiteStage_subset_rtClosed
    have collapse := Set.Subset.antisymm singleStage_subset_finiteStage reverseInclusion
    exact ⟨collapse, collapse.symm.trans complete⟩
  · rintro ⟨collapse, complete⟩
    exact collapse.trans complete

end Fractional
end CellularAutomata
