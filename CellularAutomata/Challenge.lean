import CellularAutomata.Model

/-! Independent specification for `lake comparator`. The holes here are intentional:
no solution or library module imports this file. Read `Model` for the definitions. -/

namespace CellularAutomata.Publication
open Cslib.Automata.CA Cslib.Complexity

theorem trace_composition {α β γ : Type} [Finite α] [Nonempty α]
    [Finite β] [Nonempty β] [Finite γ] [Nonempty γ] {f : List α → List β} {g : List β → List γ}
    (hf : f ∈ Transductions α β) (hg : g ∈ Transductions β γ) :
    g ∘ f ∈ Transductions α γ :=
  sorry

theorem prefix_decisions {α : Type} [Finite α] [Nonempty α]
    (A : Language α) (h : A ∈ realTime α) :
    RTClosed (prefixDecisions A) :=
  sorry

theorem logarithmic_marker (α : Type) [Finite α] [Nonempty α] :
    RTClosed (logMarker (α := α)) :=
  sorry

theorem collapse_iff_compression (α : Type) [Finite α] [Nonempty α] :
    realTime α = linearTime α ↔ WeaklyRTClosed (compress₂ (α := α)) :=
  sorry

theorem unary_collapse_iff_middle :
    realTime Unit = linearTime Unit ↔ WeaklyRTClosed middle :=
  sorry

theorem binary_reversal :
    realTime Bool = linearTime Bool ↔ ∀ L ∈ realTime Bool, L.reverse ∈ realTime Bool :=
  sorry

theorem collapse_of_binary (h : realTime Bool = linearTime Bool)
    (α : Type) [Finite α] [Nonempty α] : realTime α = linearTime α :=
  sorry

theorem ibarra_jiang :
    (∀ (α : Type) [Finite α] [Nonempty α], realTime α = linearTime α) ↔
    (∀ (α : Type) [Finite α] [Nonempty α], ∀ L ∈ realTime α, L.reverse ∈ realTime α) :=
  sorry

theorem projection_preserves_rt {A B : Language Bool} (h : Projection.Reduces A B)
    (rt : B ∈ realTime Bool) : A ∈ realTime Bool :=
  sorry

theorem single_reversal :
    ∃ L ∈ realTime Bool, L.reverse ∈ linearTime Bool ∧
      (∀ u w, w ∈ L.reverse → u ++ w ∈ L.reverse) ∧
      (∀ A ∈ linearTime Bool, Projection.Reduces A L.reverse) ∧
      (realTime Bool = linearTime Bool ↔ L.reverse ∈ realTime Bool) :=
  sorry

theorem qbf_speedup (h : realTime Bool = linearTime Bool) :
    DecidableInPowerExpTime Prenex.language Prenex.encoding Prenex.binders (1/2) :=
  sorry

theorem qbf_hard_of_weakETH : WeakETH → QBFHardness :=
  sorry

theorem ne_of_qbf_hard : QBFHardness → realTime Bool ≠ linearTime Bool :=
  sorry

theorem ne_of_weakETH : WeakETH → realTime Bool ≠ linearTime Bool :=
  sorry

theorem orbit_speedup (h : realTime Bool = linearTime Bool) :
    ∃ c : ℕ, 1 < c ∧ DecidableInExpTime Orbit.language Orbit.encoding Sigma.fst (1 - 1 / c) :=
  sorry

theorem configuration_speedup (h : realTime Bool = linearTime Bool) :
    ∃ c : ℕ, 1 < c ∧ ∀ {α : Type} (enc : α ↪ List Bool) (s : ℕ → ℕ),
      ∀ A ∈ ConfigurationSpace enc s,
        DecidableInExpTime A enc (fun x => s (enc x).length) (1 - 1 / c) :=
  sorry

end CellularAutomata.Publication
