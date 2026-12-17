import CellularAutomata.proofs.advice_theory.pair_coding.pipeline
import CellularAutomata.proofs.advice_theory.pair_coding.uniform

/-!
# The restartability question reduces to one binary instance

Serialize a uniform advice, then group the alleged restart pipeline
back into pairs. Iteration deals with arbitrary input alphabets, while
testing output letters separately deals with arbitrary output alphabets.
-/

namespace CellularAutomata.Fractional

open PairCoding Separation.Blocks

variable {α β : Type} [Alphabet α] [Alphabet β]

theorem restartable_of_serialize {A : Advice (α × α) β} (h : WithRestarts (serialize A)) :
    WithRestarts A := by
  have eq : grouped (serialize A) = A.map duplicate := by
    apply advice_eq_iff
    funext w
    apply expand_injective
    rw [expand_grouped,serialize_expand]
    rfl
  have paired := grouped_restartable h
  rw [eq] at paired
  have one : (A.map duplicate).map Prod.fst = A := by
    apply advice_eq_iff
    funext w
    change ((A w).map duplicate).map Prod.fst = _
    rw [List.map_map,show Prod.fst ∘ duplicate = (id : β → β) from rfl,List.map_id]
  rw [← one]
  exact paired.map _

private def CoversBits (α : Type) [Alphabet α] : Prop :=
  Advice.uniformlyLocallySimulatableAdvices α Bool ⊆ restartableAdvices α Bool

private theorem covers_pairs (h : CoversBits α) : CoversBits (α × α) :=
  fun _ u => restartable_of_serialize (h (serialize_uniform u))

private theorem covers_all (h : CoversBits Bool) (α : Type) [Alphabet α] :
    CoversBits α := by
  let P := fun σ => ∃ i : Alphabet σ, @CoversBits σ i
  have step {σ : Type} [Alphabet σ] (s : P σ) : P (σ × σ) := by
    obtain ⟨i,c⟩ := s
    exact ⟨@ProductAlphabet σ σ i i,@covers_pairs σ i c⟩
  obtain ⟨σ,e,d,⟨inst,c⟩,left⟩ := coding (P := P) ⟨_,h⟩ step α
  intro A u
  change A.IsUniformlyLocallySimulatable at u
  have uniform : (A.lift d).IsUniformlyLocallySimulatable :=
    (UniformLocal.letterwise_simulatable d).comp u
  have projected : WithRestarts (A.lift d) := c uniform
  have eq : (A.lift d).lift e = A := by
    apply advice_eq_iff
    funext w
    change A ((w.map e).map d) = _
    rw [List.map_map,left.id,List.map_id]
  rw [← eq]
  exact projected.lift e

theorem restartable_complete_iff_binary :
    (∀ (α Γ : Type) [Alphabet α] [Alphabet Γ], restartableAdvices α Γ =
      Advice.uniformlyLocallySimulatableAdvices α Γ) ↔
    Advice.uniformlyLocallySimulatableAdvices Bool Bool ⊆ restartableAdvices Bool Bool := by
  constructor
  · intro h
    rw [h Bool Bool]
  · intro h α Γ _ _
    exact (restartable_complete_iff_bits α).mpr (covers_all h α) Γ

end CellularAutomata.Fractional
