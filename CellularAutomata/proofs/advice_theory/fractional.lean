import CellularAutomata.proofs.advice_theory.fractional.unaligned
import CellularAutomata.proofs.advice_theory.fractional.collapse
import CellularAutomata.proofs.advice_theory.fractional.separation
import CellularAutomata.proofs.advice_theory.fractional.log_marker
import CellularAutomata.proofs.advice_theory.fractional.strict

/-!
# Fractional bent-readout advice

Every fixed rational band strictly below one has one eliminable prefix marker,
chosen independently of the payload. `tracePrefix` constructs *one* local
packet producer for a complete CART trace paired with a spatial LT transform
of that prefix. `Bent.rt_closed` eliminates any such producer and its marker.
`Selector.tracePrefixClosed` also proves the semantic language-closure result
for an externally specified eliminable selector, without requiring exact packing.
`singleStageAdvicesAt` postprocesses a bent readout by one right-to-left scan;
`finiteStageAdvices` permits fixed finite compositions and parallel pairs.
`singleStage_eq_finiteStage` collapses these pipelines to one stage, possibly
in a different band. Equivalently, require an RT graph and an exact finite
forecast bank on sufficiently short continuations (`HasNearCover`).
Two-stage advice is strictly below even one layer on nontrivial alphabets.
The logarithmic marker separates the classes even on unary inputs with
Boolean output. It is also spatially computable in linear time.
Finite fractional pipelines satisfy `Near`, bounding late-prefix variation
even across unequal lengths. The binary guarded echo already violates the
equal-length special case `Late`. The length-only separation, including
unary inputs, is in `fuel/lengths.lean`.
-/

namespace CellularAutomata.Fractional

open MarkedPrefix

/-- In the 98–99% band even the sufficient placement cutoff is explicit.
RT language equivalence holds on *all* words, not only beyond this cutoff. -/
theorem ninetyEight_to_ninetyNine :
    ∃ l : BoundedSelector,
      (∀ n ≥ 39400, 98*n < 100*l n ∧ 100*l n < 99*n) ∧
      ∀ (α Δ Γ : Type) [Alphabet α] [Alphabet Δ] [Alphabet Γ]
        (T : CArtTransducer α Δ) (F : Advice α Γ), F.IsLtAdvice → ∀ blank,
          Nonempty (Advice.zip T.advice (prefixTransform l F blank)).rt_closed := by
  let band : Band := ⟨98,99,100,by decide,by decide⟩
  refine ⟨band.selector.lengths, ?_, ?_⟩
  · intro n hn
    show band.Contains n (band.grid.selector n)
    have start : band.grid.start = 39400 := by norm_num [band, Grid.start, Band.grid]
    exact band.grid_contains (start ▸ hn)
  · intro α Δ Γ _ _ _ T F hF blank
    exact ⟨(tracePrefix band T hF blank).rt_closed⟩

end CellularAutomata.Fractional
