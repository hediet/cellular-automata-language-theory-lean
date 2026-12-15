import CellularAutomata.proofs.uniform_local.geometry
import CellularAutomata.proofs.uniform_local.composition
import CellularAutomata.proofs.advice_theory.broadcast_language_classification
import CellularAutomata.proofs.advice_theory.rt_eq_lt_iff_compress2_weak_rt_closed
import CellularAutomata.proofs.hom
import Mathlib.Logic.Encodable.Pi

/-!
# Stable expansion has no computational guarantee

Diagonalize over unary LT machines, including the time coefficient in the
code. Broadcasting the answer bit always has variation at most two. This
separates geometry from computation, **not** real time from linear time.
-/

namespace CellularAutomata.UniformLocal

namespace Diagonal

private abbrev Table := Σ n : ℕ, (Option Unit → Fin (n+1)) ×
  (Fin (n+1) → Fin (n+1) → Fin (n+1) → Fin (n+1)) × (Fin (n+1) → Bool)

private def machine (c : ℕ) (table : Table) : tCellAutomaton (.lt_left c) Unit where
  Q := Fin (table.1+1)
  embed := table.2.1
  δ := table.2.2.1
  project := table.2.2.2

/-- Only the proof of exhaustiveness chooses a numbering of abstract states. -/
private theorem exhaustive {c : ℕ} (C : tCellAutomaton (.lt_left c) Unit) :
    ∃ table, (machine c table).L = C.L := by
  let n := Fintype.card C.Q - 1
  let number : C.Q ≃ Fin (n+1) := Fintype.equivFinOfCardEq
    (by unfold n; have := Fintype.card_pos (α := C.Q); omega)
  let table : Table := ⟨n, number ∘ C.embed,
    fun l m r => number (C.δ (number.symm l) (number.symm m) (number.symm r)),
    C.project ∘ number.symm⟩
  refine ⟨table, CellAutomaton.Hom.L_eq (C := C) (D := machine c table) ?_⟩
  exact {
    onStates := number
    map_embed := fun _ => rfl
    map_δ := by intro l m r; simp [machine, table]
    map_project := by intro q; simp [machine, table]
  }

/-- At length `i+1`, complement machine `i` on that very input.
Codes that do not describe a table give the constant false answer. -/
def bit (w : Word Unit) : Bool :=
  match Encodable.decode (α := ℕ × Table) (w.length-1) with
  | some (c, table) => !(machine c table).accepts w
  | none => false

def language : Language Unit := { w | bit w = true }

theorem not_lt : language ∉ ℒ (CA_lt Unit) := by
  rintro ⟨⟨c, C⟩, recognizes⟩
  obtain ⟨table, same⟩ := exhaustive C
  let w := List.replicate (Encodable.encode (c, table) + 1) ()
  have eq : language = (machine c table).L := Eq.trans recognizes same.symm
  have answer : bit w = (machine c table).accepts w := by
    apply Bool.eq_iff_iff.mpr
    show w ∈ language ↔ w ∈ (machine c table).L
    rw [eq]
  have flip : bit w = !(machine c table).accepts w := by
    simp only [bit, w, List.length_replicate, Nat.add_sub_cancel, Encodable.encodek]
  exact (Bool.not_eq_self _).mp (flip.symm.trans answer)

end Diagonal

def diagonalBroadcast : Advice Unit Bool where
  f w := List.replicate w.length (Diagonal.bit w)

theorem diagonalBroadcast_spec :
    StableExpansion diagonalBroadcast ∧ IsEmpty diagonalBroadcast.weak_rt_closed := by
  have eq : diagonalBroadcast = Advice.broadcastLanguage Diagonal.language := by
    classical
    apply advice_eq_iff
    funext w
    apply congrArg (List.replicate w.length)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    rfl
  rw [eq]
  refine ⟨.of_variation (Advice.broadcastLanguage_finite_future_variation _), ⟨?_⟩⟩
  intro closed
  exact Diagonal.not_lt (ca_rt_subset_ca_lt
    (Advice.broadcastLanguage_language_rt_of_weak_rt_closed _ closed))

theorem uniform_ssubset_stable :
    Advice.uniformlyLocallySimulatableAdvices Unit Bool ⊂ {A | StableExpansion A} := by
  refine ⟨fun _ h => StableExpansion.of_uniform h, ?_⟩
  intro converse
  have localProgram : diagonalBroadcast.IsUniformlyLocallySimulatable :=
    converse diagonalBroadcast_spec.1
  exact diagonalBroadcast_spec.2.false
    (Advice.rt_closed_implies_weak_rt_closed localProgram.toRtClosed)

end CellularAutomata.UniformLocal
