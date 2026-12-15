import CellularAutomata.proofs.uniform_local.stages
import CellularAutomata.proofs.advice_theory.middle_iff_compress2_weak_rt_closed
import CellularAutomata.proofs.advice_theory.rt_eq_lt_iff_compress2_weak_rt_closed
import CellularAutomata.proofs.advice_theory.marked_prefix.lt.lift

/-!
# What would turn the geometric obstruction into a language lower bound?

The weak question needs only unary time collapse. Strong closure quantifies
over input refinements, so we assume collapse on every alphabet there.
Neither argument assumes that a semantic elimination simulates its target.
-/

namespace CellularAutomata

open UniformLocal

/-- Even without a raw input track, alphabet lifts or non-Boolean outputs,
one fixed local program cannot eliminate the exact middle. -/
theorem Advice.middle_no_endpoint_program (α : Type) [Alphabet α] :
    ¬∃ p : Program (Option α) (Option Bool) Bool,
      CellAutomaton.PreservesRtEndpointOn (middle α) (fun _ => True) p.compile := by
  rintro ⟨p, correct⟩
  exact middle_not_quadratic α (BoundedDistortion.of_program p correct).quadratic

/-- The existing unary decoder needs only the occupancy of each lane,
so the obstruction transfers to compression on *every* alphabet. -/
theorem Advice.compress2_not_quadratic (α : Type) [Alphabet α] :
    ¬QuadraticOnChains (compress2 α) := by
  let erase := fun _ : α => ()
  let occupancy := Prod.map (Option.map erase) (Option.map erase)
  let decoder := compress2_to_middle.lift occupancy
  have spec : (compress2 α).compose decoder = middle α := by
    apply advice_eq_iff
    funext w
    calc
      _ = compress2_to_middle ((compress2 α w).map occupancy) := rfl
      _ = compress2_to_middle (compress2 Unit (w.map erase)) := by
        apply congrArg compress2_to_middle.f
        simp [compress2, occupancy, Function.comp_def]
      _ = middle Unit (w.map erase) := by rw [middle_eq_compress2_compose_g]; rfl
      _ = middle α w := by simp [middle, from_len_marker, from_marker]
  have bounded : LinearOnBatches decoder := .of_variation
    (finite_future_variation_lift compress2_to_middle_is_two_stage.finite_future_variation occupancy)
  intro small
  apply middle_not_quadratic α
  rw [← spec]
  exact small.postcomp bounded.distortion

theorem Advice.compress2_not_uniformlyLocallySimulatable (α : Type) [Alphabet α] :
    ¬(compress2 α).IsUniformlyLocallySimulatable :=
  fun h => compress2_not_quadratic α h.distortion.quadratic

theorem ca_rt_ne_ca_lt_of_weak_rt_closed_quadratic {α : Type} [Alphabet α]
    (bound : ∀ A : Advice α (Option α × Option α), Nonempty A.weak_rt_closed →
      QuadraticOnChains A) :
    ℒ (CA_rt α) ≠ ℒ (CA_lt α) :=
  fun collapse => Advice.compress2_not_quadratic α
    (bound _ (ca_rt_eq_ca_lt_iff_compress2_weak_rt_closed.mp collapse))

theorem unary_rt_ne_lt_of_weak_rt_closed_quadratic
    (bound : ∀ A : Advice Unit Bool, Nonempty A.weak_rt_closed → QuadraticOnChains A) :
    ℒ (CA_rt Unit) ≠ ℒ (CA_lt Unit) := by
  intro collapse
  have closed := middle_weak_rt_closed_iff_compress2_weak_rt_closed_unary.mpr
    (ca_rt_eq_ca_lt_iff_compress2_weak_rt_closed.mp collapse)
  exact middle_not_quadratic Unit (bound _ closed)

theorem ca_rt_ne_ca_lt_of_weak_uniformization
    (uniformize : ∀ A : Advice Unit Bool, Nonempty A.weak_rt_closed →
      ∃ p : Program (Option Unit) (Option Bool) Bool,
        CellAutomaton.PreservesRtEndpointOn A (fun _ => True) p.compile) :
    ℒ (CA_rt Unit) ≠ ℒ (CA_lt Unit) := by
  apply unary_rt_ne_lt_of_weak_rt_closed_quadratic
  intro A closed
  obtain ⟨p, correct⟩ := uniformize A closed
  exact (BoundedDistortion.of_program p correct).quadratic

/-- Under global collapse every lift of the `n`-time compression is weakly
closed. The same two-stage decoder then works on every lift. -/
theorem Advice.middle_rt_closed_of_global_collapse
    (collapse : ∀ (σ : Type) [Alphabet σ], ℒ (CA_rt σ) = ℒ (CA_lt σ)) :
    Nonempty (middle Unit).rt_closed := by
  rw [middle_eq_compress2_compose_g, ← compress2_to_middle_two_stage_spec]
  refine ⟨rt_closed_compose_rt_closed _ _ ?_ (two_stage_is_rt_closed _)⟩
  intro σ _ π
  exact (weak_rt_closed_of_isNTimeAdvice _ (compress2_is_n_time_advice.lift π)
    (collapse σ)).some

/-- Even the weakest chain bound for all strongly closed unary Boolean
advice would separate the language classes on some finite alphabet. -/
theorem not_global_collapse_of_rt_closed_quadratic
    (bound : ∀ A : Advice Unit Bool, Nonempty A.rt_closed → QuadraticOnChains A) :
    ¬∀ (σ : Type) [Alphabet σ], ℒ (CA_rt σ) = ℒ (CA_lt σ) := by
  intro collapse
  exact middle_not_quadratic Unit (bound _ (Advice.middle_rt_closed_of_global_collapse collapse))

theorem not_global_collapse_of_uniformization
    (complete : Advice.rtClosedAdvices Unit Bool ⊆
      Advice.uniformlyLocallySimulatableAdvices Unit Bool) :
    ¬∀ (σ : Type) [Alphabet σ], ℒ (CA_rt σ) = ℒ (CA_lt σ) :=
  not_global_collapse_of_rt_closed_quadratic fun _ closed =>
    (Advice.IsUniformlyLocallySimulatable.distortion (complete closed)).quadratic

theorem not_global_collapse_of_finiteStageMaximality
    (complete : Fractional.finiteStageAdvices Unit Bool = Advice.rtClosedAdvices Unit Bool) :
    ¬∀ (σ : Type) [Alphabet σ], ℒ (CA_rt σ) = ℒ (CA_lt σ) := by
  intro collapse
  apply (Advice.middle_not_finite_stages Unit).1
  rw [complete]
  exact Advice.middle_rt_closed_of_global_collapse collapse

theorem not_global_collapse_of_singleStageMaximality
    (complete : Fractional.singleStageAdvices Unit Bool = Advice.rtClosedAdvices Unit Bool) :
    ¬∀ (σ : Type) [Alphabet σ], ℒ (CA_rt σ) = ℒ (CA_lt σ) :=
  not_global_collapse_of_finiteStageMaximality
    (Fractional.singleStage_eq_rtClosed_iff.mp complete).2

end CellularAutomata
