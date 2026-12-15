import CellularAutomata.proofs.conditional.qbfSolver
import CellularAutomata.proofs.conditional.qbfHardness
import CellularAutomata.proofs.conditional.witness
import CellularAutomata.proofs.conditional.diagonal
import CellularAutomata.proofs.conditional.succinct

/-!
# Conditional binary real-time versus linear-time separation

The forward implication has no hardness assumption. A collapse on
binary inputs gives a single real-time searcher for arbitrary programs.
Simulating this same searcher from its finite table, one trace per
level, yields uniform square-root-exponential algorithms for 3-SAT
and for prenex CNF with unrestricted quantifier alternation.

The converse for pointwise evaluation reduces every binary linear-time
language to a single reversed real-time language. The separation and
nonmembership corollaries follow from Frontier's Weak ETH by restricting
QBF to existential binders.
-/

namespace CellularAutomata.Separation

theorem multitape_fastQBF_of_binary_collapse (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    Cslib.Complexity.DecidableInPowerExpTime Prenex.language Prenex.encoding Prenex.numVars
      (1/2) := by
  obtain ⟨C, ordered⟩ := Query.ordered_of_binary collapse
  exact Prenex.decide C ordered

theorem binary_strict_of_qbf_hard
    (hard : ¬Cslib.Complexity.DecidableInPowerExpTime Prenex.language Prenex.encoding
      Prenex.numVars (1/2)) : ℒ (CA_rt Bool) ⊂ ℒ (CA_lt Bool) :=
  ssubset_of_subset_of_ne ca_rt_subset_ca_lt fun collapse =>
    hard (multitape_fastQBF_of_binary_collapse collapse)

theorem binary_strict_of_weakETH (hard : Cslib.Complexity.WeakETH) :
    ℒ (CA_rt Bool) ⊂ ℒ (CA_lt Bool) :=
  binary_strict_of_qbf_hard (Prenex.hard_of_weakETH hard)

theorem Target.not_rt_of_weakETH (hard : Cslib.Complexity.WeakETH) :
    Target.language ∉ ℒ (CA_rt Bool) :=
  Target.strict_iff.mp (binary_strict_of_weakETH hard)

end CellularAutomata.Separation
