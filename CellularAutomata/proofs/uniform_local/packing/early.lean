import CellularAutomata.proofs.uniform_local.packing.diagram

/-!
# Many early words force many distinct physical slot-times

The requested gain `W` costs a larger minimum suffix length `threshold`.
The constant on the right does not depend on `W`. The occupied places
are in the original run, not an unfolding of its dependency graph.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open MovingCuts Classical

variable {α β : Type} (T : Table (Option α) (Option β))

def tolerance (D : ℕ) := 11*(bins D*bins D)

def overhead (D : ℕ) := congestion (tolerance D)*tolerance D

def threshold [Alphabet β] (D W : ℕ) :=
  scale D * (depthBound (Fintype.card T.Slot) (tolerance D)
    (2*D) (Fintype.card (Option β)) W + 1)

noncomputable def columns (h l r : ℕ) : Finset (Place T.Slot) :=
  (Finset.range h ×ˢ Finset.Ico l r ×ˢ (Finset.univ : Finset Bool) ×ˢ
    (Finset.univ : Finset T.Slot)).image fun z =>
      let x : ℤ := z.2.1 - (z.1 : ℤ)
      (z.1,if z.2.2.1 then x else -x,z.2.2.2)

theorem size (h l r : ℕ) :
    (columns T h l r).card ≤ 2*Fintype.card T.Slot*h*(r-l) := by
  apply Finset.card_image_le.trans
  simp only [Finset.card_product,Finset.card_univ,Finset.card_range,
    Fintype.card_bool,Nat.card_Ico]
  exact le_of_eq (by ring)

variable {T} {w : Word α} {n d D W h l r : ℕ} {z : Place T.Slot}

def col {σ : Type} (z : Place σ) := z.1 + z.2.1.natAbs

theorem mem_columns (time : z.1 < h) (lo : l ≤ col z) (hi : col z < r) :
    z ∈ columns T h l r := by
  refine Finset.mem_image.mpr
    ⟨(z.1,col z,decide (0 ≤ z.2.1),z.2.2),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr time,Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,Finset.mem_product.mpr
          ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩⟩,?_⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [col,decide_eq_true_eq,Nat.cast_add,add_sub_cancel_left,Int.natCast_natAbs]
  split
  · exact abs_of_nonneg ‹_›
  rw [abs_of_neg (by omega),neg_neg]

noncomputable def occupied (T : Table (Option α) (Option β))
    (w : Word α) (d : ℕ) (Y : Finset (Word β)) :=
  (columns T w.length 0 w.length).filter fun z => ∃ y ∈ Y, Displays T w d y z

theorem mem_occupied {Y : Finset (Word β)} :
    z ∈ occupied T w d Y ↔ ∃ y ∈ Y, Displays T w d y z := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨y,_,inside,_⟩ := h
  unfold Inside at inside
  exact mem_columns (by omega) (Nat.zero_le _) inside

theorem early [Alphabet α] [Alphabet β] (cost : Bounds T D)
    (shorter : w.length ≤ n) (le : d ≤ n) (pos : 0 < W) (room : threshold T D W ≤ d)
    (Y : Finset (Word β)) (hits : ∀ y ∈ Y, Early T w n y) :
    W*(n*Y.card) ≤ overhead D*(occupied T w d Y).card := by
  have step : 0 < scale D := by unfold scale; omega
  unfold threshold at room
  rw [Nat.mul_succ] at room
  obtain ⟨P,many,ok⟩ := prepare cost shorter le (by omega : scale D ≤ d)
    (words := fun i : ↥Y => i.val) Subtype.val_injective (fun i => hits i i.property)
    (occupied T w d Y) (fun i z view => mem_occupied.mpr ⟨i,i.property,view⟩)
  have live : 0 < tolerance D := by unfold tolerance bins; positivity
  have bound := ok.occupancy ((Nat.div_le_self ..).trans le) pos live Fintype.card_pos
    ((Nat.le_div_iff_mul_le step).mpr (by rw [Nat.mul_comm]; omega))
  rw [Fintype.card_coe] at many bound
  have dense : n*Y.card + 10*(n*Y.card) ≤ P.starts.card*tolerance D := by
    rw [tolerance,Nat.mul_comm P.starts.card, Nat.mul_assoc]
    omega
  have bill := (Nat.mul_le_mul_left W dense).trans bound
  rw [Nat.mul_add] at bill
  rw [overhead,Nat.mul_right_comm]
  exact Nat.le_of_add_le_add_right bill

end CellularAutomata.UniformLocal.Pace.Packing
