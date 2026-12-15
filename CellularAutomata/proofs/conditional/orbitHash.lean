import CslibFrontier.Probability.BitString.ToeplitzPreimage
import CslibFrontier.Foundations.Combinatorics.FiniteCover.Basic

/-! A landmark graph is a fiber of `(high, low) ↦ high - T low`.
This map is two-universal even on sets containing repeated low words:
two different high parts above the same low word never collide. -/

namespace CellularAutomata.Separation.Orbit
open Cslib Cslib.Probability Finset

variable {X : Type} {h v : ℕ}

abbrev Diagonals (h v : ℕ) := BitString (h + v - 1)
abbrev Seed (h v : ℕ) := Diagonals h v × BitString h

def residual (split : X ↪ BitString h × BitString v) (a : Diagonals h v) (x : X) :
    BitString h :=
  (split x).1 - BitString.toeplitzMul a (split x).2

private theorem universal (split : X ↪ BitString h × BitString v) :
    IsTwoUniversal (PMF.uniformOfFintype _) (residual split) := by
  intro x y ne
  by_cases same : (split x).2 = (split y).2
  · have distinct : (split x).1 ≠ (split y).1 :=
      fun eq => ne (split.injective (Prod.ext eq same))
    have empty : {a | residual split a x = residual split a y} = ∅ := by
      ext a
      simp [residual, same, distinct]
    simp [empty]
  · apply le_trans _ (BitString.isDeltaUniversalHash_toeplitzMul h v _ _ same
      ((split x).1 - (split y).1))
    apply PMF.toOuterMeasure_mono
    rintro a ⟨eq, _⟩
    change residual split a x = residual split a y at eq
    exact (sub_eq_sub_iff_sub_eq_sub.mp eq).symm

private theorem misses [DecidableEq X] (split : X ↪ BitString h × BitString v)
    (S : Finset X) {q : ℕ} (positive : 0 < q) (large : q * 2^h ≤ S.card) :
    q * Fintype.card {p : Seed h v // ¬ ∃ x ∈ S, residual split p.1 x = p.2} ≤
      Fintype.card (Seed h v) := by
  classical
  have size : 0 < S.card := lt_of_lt_of_le (by positivity) large
  have hit := (universal split).one_sub_div_lt_dens_exists_apply_eq (card_pos.mp size)
  let good := univ.filter fun p : Seed h v => ∃ x ∈ S, residual split p.1 x = p.2
  have total : (0 : ℝ) < Fintype.card (Seed h v) := by positivity
  rw [BitString.card, dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast] at hit
  have ratio : ((2^h : ℕ) : ℝ) / S.card ≤ 1 / q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast large
  have bound : 1 - 1 / (q : ℝ) < (good.card : ℝ) / Fintype.card (Seed h v) :=
    lt_of_le_of_lt (sub_le_sub_left ratio _) hit
  rw [lt_div_iff₀ total, sub_mul, one_mul, div_mul_eq_mul_div, one_mul,
    sub_lt_comm, lt_div_iff₀ (by positivity), mul_comm] at bound
  rw [Fintype.card_subtype_compl, Fintype.card_subtype]
  change q * (Fintype.card (Seed h v) - good.card) ≤ _
  exact_mod_cast (show ((q * (Fintype.card (Seed h v) - good.card) : ℕ) : ℝ) ≤
      Fintype.card (Seed h v) by
    rw [Nat.cast_mul, Nat.cast_sub good.card_le_univ]
    exact bound.le)

/-- A common family hits every large set in the collection. Each graph
uses only `h + v - 1` diagonal bits and `h` offset bits. -/
theorem cover [DecidableEq X] {W : Type} [Fintype W]
    (split : X ↪ BitString h × BitString v) (sets : W → Finset X)
    {q R : ℕ} (positive : 0 < q) (few : Fintype.card W < q^R) :
    ∃ seeds : Fin R → Seed h v, ∀ w, q * 2^h ≤ (sets w).card →
      ∃ i, ∃ x ∈ sets w, residual split (seeds i).1 x = (seeds i).2 := by
  classical
  let large := {w // q * 2^h ≤ (sets w).card}
  have fit : Fintype.card large < q^R := lt_of_le_of_lt (Fintype.card_subtype_le _) few
  obtain ⟨seeds, covers⟩ := Cslib.exists_cover_of_scaled_card_lt
    (fun (p : Seed h v) (w : large) => ∃ x ∈ sets w.val, residual split p.1 x = p.2)
    1 q R (fun w => by rw [one_mul]; exact misses split _ positive w.property)
    (by rwa [one_pow, mul_one])
  exact ⟨seeds, fun w hw => covers ⟨w, hw⟩⟩

end CellularAutomata.Separation.Orbit
