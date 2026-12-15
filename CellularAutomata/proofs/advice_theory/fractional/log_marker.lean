import CellularAutomata.proofs.advice_theory.fractional.classes
import CellularAutomata.proofs.advice_theory.fractional.log_counter
import CellularAutomata.proofs.advice_theory.marker_future_variation

/-!
# A logarithmic marker in one stage, even on a unary alphabet

The canonical grid for `(0, 1/2)` retains the leading binary digits of
`n/4`. Hence the full length's logarithm is recoverable from the selected
prefix length alone. A local pulse divider computes it spatially.
-/

namespace CellularAutomata.Fractional

open MarkedPrefix

def logBand : Band := ⟨0, 1, 2, by decide, by decide⟩

private theorem log_block {m n : ℕ} (e : ℕ) (hm : 0 < m)
    (lower : m*2^e ≤ n) (upper : n < (m+1)*2^e) :
    Nat.log 2 n = Nat.log 2 m + e := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · show 2^(Nat.log 2 m + e) ≤ n
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hm.ne')).trans lower
  · show n < 2^(Nat.log 2 m + e + 1)
    rw [Nat.add_right_comm, pow_add]
    exact upper.trans_le (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self Nat.one_lt_two m))

/-- In the winning grid interval, `L = m·2^e` and
`4m·2^e ≤ n < 4(m+1)·2^e`. No power of two cuts its interior. -/
theorem logBand_length {n : ℕ} (hn : 32 ≤ n) :
    let L := logBand.selector.lengths n
    Nat.log 2 n = Nat.log 2 L + 2 ∧ Nat.log 2 n ≤ L := by
  let grid := logBand.grid
  let m := grid.digit n
  let e := grid.g * grid.epoch n
  let L := m*2^e
  have started : grid.start ≤ n := (show grid.start = 4 from rfl) ▸ (by omega : 4 ≤ n)
  have hm : 0 < m := (grid.digit_bounds started).1
  have len : logBand.selector.lengths n = L := by
    change grid.selector n = m * 2^(grid.g * grid.epoch n)
    rw [grid.selector_eq started, Grid.point, show grid.A = 1 by rfl, one_mul, pow_mul]
  have interval : 4*(m*2^e) ≤ n ∧ n < 4*((m+1)*2^e) := by
    unfold e
    rw [pow_mul]
    exact grid.trigger_bounds n
  have logL : Nat.log 2 L = Nat.log 2 m + e :=
    log_block e hm le_rfl (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos e))
  have logN : Nat.log 2 n = Nat.log 2 m + (e+2) := by
    apply log_block _ hm
    · rw [pow_add, ← mul_assoc, mul_comm _ (2^2)]
      exact interval.1
    · rw [pow_add, ← mul_assoc, mul_comm _ (2^2)]
      exact interval.2
  have large : 4 ≤ L := by
    have := Nat.le_mul_of_pos_left (2^e) hm
    rw [Nat.add_one_mul m] at interval
    unfold L
    omega
  have small := Nat.log_lt_self 2 (show L/2 ≠ 0 by omega)
  rw [Nat.log_div_base] at small
  dsimp only
  rw [len]
  omega

private theorem prefix_log {α : Type} (w : Word α) (hn : 32 ≤ w.length) :
    prefixTransform logBand.selector.lengths (LogCounter.shiftedLog α) false w =
      Advice.log_marker α w := by
  let lengths := logBand.selector.lengths
  obtain ⟨logEq, fits⟩ := logBand_length hn
  apply List.ext_getElem (by rw [advice_len, advice_len])
  intro i hi hj
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi]
  by_cases early : i < lengths w.length
  · rw [prefixTransform_getElem?_of_lt_selected _ _ _ _ _ early,
      List.getElem?_eq_getElem (by rw [advice_len, selectedPrefix_length]; exact early)]
    simp only [LogCounter.shiftedLog, Advice.log_marker, Advice.from_len_marker,
      Advice.from_marker, Function.comp_apply, List.getElem_map, List.getElem_range, log_idx,
      selectedPrefix_length, lengths, logEq]
  · rw [prefixTransform_getElem?_of_selected_le _ _ _ _ _ (le_of_not_gt early)
      (by simpa only [advice_len] using hj)]
    have miss : i+1 ≠ Nat.log 2 w.length := by unfold lengths at early; omega
    simp [Advice.log_marker, Advice.from_len_marker, Advice.from_marker, log_idx, miss]

/-- Only the eventual packet contract changes its cutoff. The existing
finite short-word repair still gives exact closure on every input. -/
noncomputable def logMarker (α : Type) [Alphabet α] :
    Bent logBand.selector (Advice.log_marker α) := by
  let producer := prefixLT logBand (LogCounter.linear α) false
  exact { producer with
    cutoff := max 32 producer.cutoff
    packets := by
      intro w long nonempty
      rw [← prefix_log w (by omega)]
      exact producer.packets w (by omega) nonempty }

theorem logMarker_singleStage (α : Type) [Alphabet α] :
    SingleStageAt logBand (Advice.log_marker α) :=
  (logMarker α).singleStage

/-- The input alphabet need not contain two different symbols. -/
theorem twoStage_ssubset_singleStage_bool (α : Type) [Alphabet α] :
    Advice.twoStageAdvices α Bool ⊂ singleStageAdvices α Bool := by
  refine ⟨(twoStage_subset_singleStageAt logBand).trans
    (singleStageAt_subset_singleStage logBand), ?_⟩
  intro reverseInclusion
  obtain ⟨presented⟩ := reverseInclusion (show Advice.log_marker α ∈ singleStageAdvices α Bool
    from ⟨logBand, logMarker_singleStage α⟩)
  exact Advice.log_marker_not_two_stage.false presented

end CellularAutomata.Fractional
