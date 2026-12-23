import CellularAutomata.proofs.uniform_local.packing.scales

/-!
# Crossing a moving cut costs contacts

Along a path through a family of trajectories, all lines never within
distance two stay on the same side. Count *times*, not pairs of lines:
one such time can account for at most five sites' worth of exceptions.
-/

namespace CellularAutomata.UniformLocal.MovingCuts

open Classical

variable {ι : Type} [Fintype ι] (X : ℕ → ι → ℤ)

def Walk (y : ℕ → ℤ) (a t : ℕ) :=
  ∀ s, a ≤ s → s < t → y s - 1 ≤ y (s+1) ∧ y (s+1) ≤ y s + 1

structure Lines (R : ℕ) : Prop where
  step : ∀ t v, X t v - 1 ≤ X (t+1) v ∧ X (t+1) v ≤ X t v + 1
  size : ∀ t z, (Finset.univ.filter fun v => X t v = z).card ≤ R

private def earlier (t : ℕ) (i j : ι) :=
  X t i < X t j ∨ (X t i = X t j ∧ Fintype.equivFin ι i < Fintype.equivFin ι j)

noncomputable def rank (t : ℕ) (j : ι) :=
  (Finset.univ.filter fun i => earlier X t i j).card

noncomputable def below (t : ℕ) (z : ℤ) :=
  (Finset.univ.filter fun i => X t i < z).card

private noncomputable def upto (t : ℕ) (z : ℤ) :=
  (Finset.univ.filter fun i => X t i ≤ z).card

private theorem irrefl (t : ℕ) (i : ι) : ¬earlier X t i i := by simp [earlier]

theorem rank_lt (t : ℕ) (i : ι) : rank X t i < Fintype.card ι := by
  rw [← Finset.card_univ]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).mpr
    ⟨i,Finset.mem_univ _,fun h => irrefl X t i (Finset.mem_filter.mp h).2⟩)

private theorem ordered {t : ℕ} {i j : ι} (h : earlier X t i j) : rank X t i < rank X t j := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
      fun g => irrefl X t i (Finset.mem_filter.mp g).2⟩
  intro a ha
  obtain ⟨mem,lt⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨mem,by unfold earlier at *; omega⟩

theorem unique (t : ℕ) : Function.Injective (rank X t) := by
  intro i j eq
  have a : ¬earlier X t i j := fun h => (ordered X h).ne eq
  have b : ¬earlier X t j i := fun h => (ordered X h).ne eq.symm
  apply (Fintype.equivFin ι).injective
  unfold earlier at *
  omega

private theorem at_rank (t p : ℕ) (hp : p < Fintype.card ι) : ∃ i, rank X t i = p := by
  let f := fun i => (⟨rank X t i,rank_lt X t i⟩ : Fin (Fintype.card ι))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ e => unique X t (congrArg Fin.val e),by simp⟩
  obtain ⟨i,hi⟩ := bij.2 ⟨p,hp⟩
  exact ⟨i,congrArg Fin.val hi⟩

private theorem rank_bounds (t : ℕ) (i : ι) :
    below X t (X t i) ≤ rank X t i ∧ rank X t i ≤ upto X t (X t i) := by
  constructor
  · apply Finset.card_le_card
    exact Finset.monotone_filter_right _ fun _ _ h => Or.inl h
  · apply Finset.card_le_card
    exact Finset.monotone_filter_right _ fun _ _ h => by unfold earlier at h; omega

private theorem low {t : ℕ} {z : ℤ} {i : ι} (h : X t i < z) :
    rank X t i < below X t z := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
      fun g => irrefl X t i (Finset.mem_filter.mp g).2⟩
  exact Finset.monotone_filter_right _ fun _ _ a => by unfold earlier at a; omega

private theorem high {t : ℕ} {z : ℤ} {i : ι} (h : z < X t i) :
    below X t z ≤ rank X t i := by
  apply Finset.card_le_card
  exact Finset.monotone_filter_right _ fun _ _ a => Or.inl (lt_trans a h)

def Near (t : ℕ) (z : ℤ) := ∃ i, z-2 ≤ X t i ∧ X t i ≤ z+2

noncomputable def visits (y : ℕ → ℤ) (r t : ℕ) :=
  (short r t).filter fun s => Near X s (y s)

variable {X} {R t r : ℕ} {y : ℕ → ℤ}

private noncomputable def neighbors (X : ℕ → ι → ℤ) (t : ℕ) (z : ℤ) :=
  (Finset.range 5).biUnion fun j => Finset.univ.filter fun i => X t i = z+j-2

private theorem separates (lines : Lines X R) (walk : Walk y (t-r) t) (i : ι)
    (far : ∀ s ∈ short r t, ¬(y s-2 ≤ X s i ∧ X s i ≤ y s+2)) :
    (∀ s ∈ short r t, X s i < y s) ∨ (∀ s ∈ short r t, y s < X s i) := by
  have same (s : ℕ) (hs : s ∈ short r t) : X s i < y s ↔ X (t-r) i < y (t-r) := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hs
    clear hs
    induction s, lo using Nat.le_induction with
    | base => rfl
    | succ s le ih =>
      rw [← ih (by omega)]
      have := lines.step s i
      have := walk s le hi
      have := far s (Finset.mem_Icc.mpr ⟨le,by omega⟩)
      omega
  by_cases h : X (t-r) i < y (t-r)
  · exact .inl fun s hs => (same s hs).mpr h
  exact .inr fun s hs => by have := same s hs; have := far s hs; omega

theorem control (lines : Lines X R) (walk : Walk y (t-r) t) {i : ι} (start : y t = X t i) :
    let p := rank X t i
    let d := 5*R*(visits X y r t).card
    cost (rank X) (short r t) p ≤ d ∧
      ∀ s ∈ short r t, below X s (y s) ≤ p+d ∧ p ≤ below X s (y s)+d := by
  let I := short r t
  let l := Finset.univ.filter fun i => ∀ s ∈ I, X s i < y s
  let h := Finset.univ.filter fun i => ∀ s ∈ I, y s < X s i
  let meet := (visits X y r t).biUnion fun s => neighbors X s (y s)
  let d := 5*R*(visits X y r t).card
  have every : (l ∪ h) ∪ meet = Finset.univ := by
    refine Finset.eq_univ_of_forall fun j => ?_
    by_cases close : ∃ s ∈ I, y s-2 ≤ X s j ∧ X s j ≤ y s+2
    · obtain ⟨s,hs,a,b⟩ := close
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨s,Finset.mem_filter.mpr ⟨hs,j,a,b⟩,?_⟩)
      exact Finset.mem_biUnion.mpr ⟨(X s j-y s+2).toNat,Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩
    push Not at close
    apply Finset.mem_union_left
    rcases separates lines walk j (fun s hs => by have := close s hs; omega) with a|a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
  have size : meet.card ≤ d := by
    unfold d
    rw [Nat.mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun s _ => ?_
    unfold neighbors
    exact (Finset.card_biUnion_le_card_mul _ _ R (fun _ _ => lines.size _ _)).trans_eq
      (by rw [Finset.card_range])
  have cover : Fintype.card ι ≤ l.card+h.card+d := by
    rw [← Finset.card_univ,← every]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_union_le ..) size)
  have bounds (s) (hs : s ∈ I) :
      l.card ≤ below X s (y s) ∧ below X s (y s) ≤ upto X s (y s) ∧
        upto X s (y s)+h.card ≤ Fintype.card ι := by
    refine ⟨Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ g => g s hs),
      Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ g => le_of_lt g),?_⟩
    have sub : h ⊆ Finset.univ.filter fun j => ¬X s j ≤ y s :=
      Finset.monotone_filter_right _ fun _ _ g => not_le.mpr (g s hs)
    apply (Nat.add_le_add_left (Finset.card_le_card sub) _).trans
    rw [upto,Finset.card_filter_add_card_filter_not,Finset.card_univ]
  have init := bounds t (Finset.mem_Icc.mpr ⟨Nat.sub_le ..,le_rfl⟩)
  rw [start] at init
  have := rank_bounds X t i
  have drift (s : ℕ) (hs : s ∈ I) :
      below X s (y s) ≤ rank X t i+d ∧ rank X t i ≤ below X s (y s)+d := by
    have := bounds s hs
    omega
  refine ⟨Sides.bound ⟨l,h,by omega,by omega,?_,?_⟩,drift⟩
  · exact fun s hs j hj => (low X ((Finset.mem_filter.mp hj).2 s hs)).trans_le (drift s hs).1
  exact fun s hs j hj => (drift s hs).2.trans (Nat.add_le_add_right
    (high X ((Finset.mem_filter.mp hj).2 s hs)) _)

theorem cap (lines : Lines X R) (pos : 0 < r) (t p : ℕ) (hp : p < Fintype.card ι) :
    cost (rank X) (short r t) p ≤ 10*R*r := by
  obtain ⟨i,rfl⟩ := at_rank X t p hp
  let y := fun _ : ℕ => X t i
  have walk : Walk y (t-r) t := by intro s _ _; unfold y; omega
  apply (control lines walk (i := i) rfl).1.trans
  have count : (visits X y r t).card ≤ 2*r := by
    apply (Finset.card_filter_le ..).trans
    rw [short,Nat.card_Icc]
    omega
  exact (Nat.mul_le_mul_left _ count).trans_eq (by ring)

end CellularAutomata.UniformLocal.MovingCuts
