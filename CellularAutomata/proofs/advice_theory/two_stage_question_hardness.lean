import CellularAutomata.proofs.advice_theory.middle_not_two_stage
import CellularAutomata.proofs.advice_theory.middle_iff_compress2_weak_rt_closed
import CellularAutomata.proofs.advice_theory.rt_eq_lt_iff_compress2_weak_rt_closed
import CellularAutomata.proofs.advice_theory.marker_future_variation

/-!
# Historical conditional implications for the two-stage question

The logarithmic marker (`fractional/log_marker.lean`) now refutes both
implications: even strong RT closure forces neither a two-stage presentation
nor finite future variation. The conditional arguments below explain why
the *middle* marker alone did not settle those questions.

The argument composes three results that already live in the repository:

* `middle_weak_rt_closed_iff_compress2_weak_rt_closed_unary` and
  `ca_rt_eq_ca_lt_iff_compress2_weak_rt_closed` together say that over a unary
  input alphabet the middle marker is weakly RT-closed **iff** `ℒ(CA_rt) = ℒ(CA_lt)`.
* `Advice.middle_not_finite_future_variation` (from `marker_future_variation`) says that
  the middle marker has unbounded future variation.

So under `ℒ(CA_rt) = ℒ(CA_lt)` the middle marker is a *counterexample* to both
questions. Contrapositively, a positive answer forces `ℒ(CA_rt) ≠ ℒ(CA_lt)`.

Since the hypotheses are false, these implications give no time separation.
See `uniform_local/hardness.lean` for the analogous open volume question.
-/

namespace CellularAutomata

open Classical

variable {α : Type} [Alphabet α]

/-! ## Conditional implications -/

/-- **A positive answer to `open_question_1a` separates real time from linear time.**

If every weakly RT-closed advice had finite future variation, then over the unary alphabet
`ℒ(CA_rt) = ℒ(CA_lt)` would be contradictory: that equality makes the middle marker
weakly RT-closed, yet the middle marker has unbounded future variation. -/
theorem ca_rt_ne_ca_lt_of_weak_rt_closed_imp_finite_future_variation
    (H : ∀ adv : Advice Unit Bool, adv.weak_rt_closed → adv.finite_future_variation) :
    ℒ (CA_rt Unit) ≠ ℒ (CA_lt Unit) := by
  intro heq
  -- `rt = lt` removes the width-two compression advice ...
  have hcompress : Nonempty (Advice.compress2 Unit).weak_rt_closed :=
    ca_rt_eq_ca_lt_iff_compress2_weak_rt_closed.1 heq
  -- ... and hence, over a unary alphabet, the middle marker as well.
  have hmiddle : Nonempty (Advice.middle Unit).weak_rt_closed :=
    middle_weak_rt_closed_iff_compress2_weak_rt_closed_unary.2 hcompress
  exact Advice.middle_not_finite_future_variation (H _ hmiddle.some)

/-- **A positive answer to `open_question_1` separates real time from linear time.**

Two-stage advice has finite RT disclosure, hence finite free disclosure, hence
finite future variation, so this reduces to the previous theorem. -/
theorem ca_rt_ne_ca_lt_of_weak_rt_closed_imp_two_stage
    (H : ∀ adv : Advice Unit Bool, adv.weak_rt_closed → adv.is_two_stage_advice) :
    ℒ (CA_rt Unit) ≠ ℒ (CA_lt Unit) :=
  ca_rt_ne_ca_lt_of_weak_rt_closed_imp_finite_future_variation fun adv hadv =>
    Advice.finite_future_variation_of_finite_free_disclosure
      (H adv hadv).finite_rt_disclosure.finite_free_disclosure

/-- Restated as a dichotomy: either real time is strictly weaker than linear time,
or the middle marker over a unary alphabet already refutes `open_question_1a`. -/
theorem ca_rt_ne_ca_lt_or_weak_rt_closed_without_finite_future_variation :
    ℒ (CA_rt Unit) ≠ ℒ (CA_lt Unit) ∨
      ∃ adv : Advice Unit Bool, Nonempty adv.weak_rt_closed ∧ ¬ adv.finite_future_variation := by
  by_cases heq : ℒ (CA_rt Unit) = ℒ (CA_lt Unit)
  · refine Or.inr ⟨Advice.middle Unit, ?_, Advice.middle_not_finite_future_variation⟩
    exact middle_weak_rt_closed_iff_compress2_weak_rt_closed_unary.2
      (ca_rt_eq_ca_lt_iff_compress2_weak_rt_closed.1 heq)
  · exact Or.inl heq

end CellularAutomata
