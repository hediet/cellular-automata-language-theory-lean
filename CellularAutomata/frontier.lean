import CellularAutomata.proofs.conditional
import CellularAutomata.proofs.conditional.orbitGenerator
import CellularAutomata.proofs.language.frontier_equivalence

/-!
# Conditional binary RT/LT results

The intermediate problem is Frontier's `TQBF` on indexed prenex CNFs.
The final statement uses only Frontier's Weak ETH and CA language classes.

For sequential orbits the exponential rate is measured in exact state
bits. Frontier's asymptotic space bound is treated separately.
-/

namespace CellularAutomata.Frontier

/-- No deterministic multitape machine decides truth of indexed prenex CNFs in
`2^O(√v) * poly(N)` time. The input pairs `v` quantifier bits (innermost first,
`true` for ∃) with Frontier's binary CNF encoding. `N` is the total bit length.
Alternation and clause width are unrestricted. -/
abbrev QBFHardness : Prop :=
  ¬Cslib.Complexity.DecidableInPowerExpTime
    {φ : Separation.Prenex.Formula | (Separation.Prenex.pcnf φ).toQBF ∈ Cslib.Complexity.TQBF}
    Separation.Prenex.encoding Separation.Prenex.numVars (1/2)

/-- The reduction from 3-SAT adds one existential binder per distinct occurring variable. -/
theorem qbf_hard_of_weakETH (hard : Cslib.Complexity.WeakETH) : QBFHardness :=
  Separation.Prenex.hard_of_weakETH hard

/-- A binary collapse would give the forbidden multitape algorithm for prenex CNF. -/
theorem binary_strict_of_qbf_hard (hard : QBFHardness) :
    Cslib.Automata.CA.realTime Bool ⊂ Cslib.Automata.CA.linearTime Bool := by
  rw [realTime_eq, linearTime_eq]
  exact Separation.binary_strict_of_qbf_hard hard

/-- Under Weak ETH, real time is strictly weaker than linear time on binary inputs. -/
theorem binary_strict_of_weakETH (hard : Cslib.Complexity.WeakETH) :
    Cslib.Automata.CA.realTime Bool ⊂ Cslib.Automata.CA.linearTime Bool :=
  binary_strict_of_qbf_hard (qbf_hard_of_weakETH hard)

section Orbits
open Cslib Cslib.Complexity Turing.MultiTapeTM
open Separation Orbit

/-- Reachability in a deterministic graph with at most `s n` bits per state.
The successor circuit and both endpoints are generated in polynomial time. -/
def ExactDSPACE {α : Type} (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ g : α → Orbit.Instance, ComputableInPolyTime g enc Orbit.encoding ∧
    (∀ a, (g a).1 ≤ s (enc a).length) ∧
    (∀ a, a ∈ A ↔ g a ∈ Orbit.language)}

/-- The same saving `1 / c` works for every language and width bound. -/
abbrev ExactWidthSpeedup : Prop :=
  ∃ c : ℕ, 1 < c ∧
    ∀ {α : Type} (enc : α ↪ List Bool) (s : ℕ → ℕ), ∀ A ∈ ExactDSPACE enc s,
      DecidableInExpTime A enc (fun x => s (enc x).length) (1 - 1 / c)

theorem exact_width_of_orbit
    (fast : ∃ c : ℕ, 1 < c ∧ DecidableInExpTime Orbit.language Orbit.encoding Sigma.fst
      (1 - 1 / c)) : ExactWidthSpeedup := by
  obtain ⟨c, hc, machine⟩ := fast
  refine ⟨c, hc, ?_⟩
  rintro α enc s A ⟨g, build, width, correct⟩
  have pos : (1 : ℝ) < c := by exact_mod_cast hc
  have rate : 0 ≤ 1 - 1 / (c : ℝ) :=
    sub_nonneg.mpr ((div_lt_one (by linarith)).mpr pos).le
  exact of_circuit_generator build correct width rate machine

/-- For Frontier's asymptotic `DSPACE`, even one fixed positive rate
uniform over space functions is equivalent to all positive rates. -/
theorem dspace_speedup_iff_subexp {α : Type} (enc : α ↪ List Bool)
    {δ : ℝ} (positive : 0 < δ) :
    (∀ s : ℕ → ℕ, ∀ A ∈ DSPACE enc s,
      ∃ d : ℕ, A ∈ DTIME enc (fun n => ⌈(2 : ℝ) ^ (δ * s n)⌉₊ * (n+1)^d)) ↔
    (∀ s : ℕ → ℕ, ∀ A ∈ DSPACE enc s,
      DecidableInSubexpTime A enc (fun a => s (enc a).length)) := by
  rw [← dspace_rate_iff_subexp enc positive]
  exact ⟨fun solve s A h => rate_of_dtime positive.le (solve s A h),
    fun solve s A h => dtime_of_rate (solve s A h)⟩

/-- The evaluator and the cost multiplier are fixed before the width
and before the successor circuit. -/
theorem orbit_evaluator_of_binary_collapse
    (collapse : Automata.CA.realTime Bool = Automata.CA.linearTime Bool) :
    ∃ C : CA_rt Token, Query.Ordered C ∧ Search C ∧
      ∃ k : ℕ, 1 ≤ k ∧ Power.growth C < 2^k := by
  rw [realTime_eq, linearTime_eq] at collapse
  obtain ⟨C, ordered, search⟩ := Query.ordered_and_search_of_binary collapse
  exact ⟨C, ordered, search, Power.growth C + 1, Nat.succ_pos _,
    lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self⟩

/-- One multitape decider for all successor circuits and endpoints,
with a rational saving `1 / c` independent of the state width. -/
theorem orbit_speedup_of_binary_collapse
    (collapse : Automata.CA.realTime Bool = Automata.CA.linearTime Bool) :
    ∃ c : ℕ, 1 < c ∧ DecidableInExpTime Orbit.language Orbit.encoding Sigma.fst
      (1 - 1 / c) := by
  obtain ⟨C, ordered, search, k, hk, fit⟩ := orbit_evaluator_of_binary_collapse collapse
  exact ⟨Clock.D k, Clock.divisor k, Orbit.accelerate C ordered search k hk fit⟩

theorem exact_width_of_binary_collapse
    (collapse : Automata.CA.realTime Bool = Automata.CA.linearTime Bool) :
    ∃ c : ℕ, 1 < c ∧
      ∀ {α : Type} (enc : α ↪ List Bool) (s : ℕ → ℕ), ∀ A ∈ ExactDSPACE enc s,
        DecidableInExpTime A enc (fun x => s (enc x).length) (1 - 1 / c) :=
  exact_width_of_orbit (orbit_speedup_of_binary_collapse collapse)

theorem binary_ne_of_no_exact_width_speedup (hard : ¬ExactWidthSpeedup) :
    Automata.CA.realTime Bool ≠ Automata.CA.linearTime Bool :=
  fun collapse => hard (exact_width_of_binary_collapse collapse)

end Orbits

end CellularAutomata.Frontier
