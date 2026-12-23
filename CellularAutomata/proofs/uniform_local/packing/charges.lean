import CellularAutomata.proofs.uniform_local.packing.contacts

/-!
# Charging slots on paths leaving the lines

Charge only while the rank has changed by at most half the launch
load. Either the whole path qualifies, or a number of contact times
proportional to the load qualifies. For a given slot all contributing
loads are comparable, and the largest one's brackets contain all the
launching identities.
-/

namespace CellularAutomata.UniformLocal.MovingCuts

open Classical

/-- Count incidences with weight `1 / b i`, clearing denominators. -/
theorem count {α β : Type} (A : Finset α) (B : Finset β) (hit : α → β → Prop)
    (b : α → ℕ) {W H C : ℕ} (pos : ∀ i ∈ A, 0 < b i)
    (many : ∀ i ∈ A, W*b i ≤ H*(B.filter (hit i)).card)
    (few : ∀ j ∈ B, ∀ i ∈ A, hit i j → (A.filter fun a => hit a j).card ≤ C*b i) :
    W*A.card ≤ H*C*B.card := by
  let M := ∏ i ∈ A, b i
  have nz : 0 < M := Nat.pos_of_ne_zero fun eq => by
    obtain ⟨i,hi,zero⟩ := Finset.prod_eq_zero_iff.mp eq
    exact (pos i hi).ne' zero
  let weight i := M / b i
  have scale (i) (hi : i ∈ A) : b i * weight i = M :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem b hi)
  let bill (i j) := if hit i j then weight i else 0
  have row (i) (hi : i ∈ A) : W*M ≤ H*∑ j ∈ B, bill i j := by
    simp only [bill,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul]
    have h := Nat.mul_le_mul_right (weight i) (many i hi)
    rwa [Nat.mul_assoc,scale i hi,Nat.mul_assoc] at h
  have col (j) (hj : j ∈ B) : (∑ i ∈ A, bill i j) ≤ C*M := by
    simp only [bill,← Finset.sum_filter]
    let s := A.filter fun a => hit a j
    by_cases empty : s = ∅
    · change (∑ i ∈ s, weight i) ≤ _
      simp [empty]
    obtain ⟨i,hi,top⟩ := Finset.exists_max_image s weight (Finset.ne_empty_iff_nonempty.mp empty)
    obtain ⟨mem,atJ⟩ := Finset.mem_filter.mp hi
    apply (Finset.sum_le_card_nsmul _ _ _ top).trans
    rw [Nat.nsmul_eq_mul]
    apply (Nat.mul_le_mul_right _ (few j hj i mem atJ)).trans
    rw [Nat.mul_assoc,scale i mem]
  have h := Finset.sum_le_sum row
  rw [Finset.sum_const,Nat.nsmul_eq_mul,← Finset.mul_sum,Finset.sum_comm] at h
  have h' := h.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum col))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at h'
  apply Nat.le_of_mul_le_mul_right _ nz
  calc
    _ = A.card*(W*M) := by ring
    _ ≤ _ := h'
    _ = _ := by ring

abbrev Launch (ι : Type) := ℕ × ι

variable {ι : Type} [Fintype ι] (X : ℕ → ι → ℤ) (W u : ℕ)

noncomputable def fee (a : Launch ι) := load (rank X) W u a.1 (rank X a.1 a.2)

def Kept (J : ℕ) (a : Launch ι) := Good (rank X) W u J a.1 (rank X a.1 a.2)

def Allows (a : Launch ι) (s : ℕ) (z : ℤ) :=
  s ∈ short (W*u) a.1 ∧
  2*below X s z ≤ 2*rank X a.1 a.2 + fee X W u a ∧
  2*rank X a.1 a.2 ≤ 2*below X s z + fee X W u a

def congestion (J : ℕ) := factor J * 2^J * (2*2^J+1)

variable {X W u} {s J R : ℕ} {z : ℤ} {a b : Launch ι}

private theorem together (l : Allows X W u a s z) (r : Allows X W u b s z) :
    b.1 ∈ wide (W*u) a.1 ∧ short (W*u) b.1 ⊆ wide (W*u) a.1 := by
  have := Finset.mem_Icc.mp l.1
  have := Finset.mem_Icc.mp r.1
  refine ⟨Finset.mem_Icc.mpr (by omega),fun i hi => ?_⟩
  have := Finset.mem_Icc.mp hi
  exact Finset.mem_Icc.mpr (by omega)

private theorem comparable (keep : Kept X W u J a)
    (l : Allows X W u a s z) (r : Allows X W u b s z) :
    fee X W u b ≤ (2*2^J+1) * fee X W u a := by
  let d := (fee X W u a + fee X W u b)/2
  have h : cost (rank X) (short (W*u) b.1) (rank X b.1 b.2) ≤
      cost (rank X) (wide (W*u) a.1) (rank X a.1 a.2)+d :=
    shift (together l r).2 (by unfold d; have := l.2; have := r.2; omega)
      (by unfold d; have := l.2; have := r.2; omega)
  have bound : outer (rank X) W u a.1 (rank X a.1 a.2) ≤ 2^J * fee X W u a := keep.1
  have le : fee X W u b ≤ outer (rank X) W u a.1 (rank X a.1 a.2) + d := by
    unfold fee load outer
    omega
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  unfold d at le
  omega

theorem crowd {A : Finset (Launch ι)}
    (eligible : ∀ i ∈ A, Kept X W u J i ∧ Allows X W u i s z)
    (separate : Set.InjOn Prod.snd (A : Set (Launch ι))) (ha : a ∈ A) :
    A.card ≤ congestion J * fee X W u a := by
  obtain ⟨b,hb,largest⟩ := Finset.exists_max_image A (fee X W u) ⟨a,ha⟩
  obtain ⟨good,visit⟩ := eligible b hb
  obtain ⟨bank,size,pool⟩ := good.2
  have use (i) (hi : i ∈ A) : i.2 ∈ bank := by
    have here := (eligible i hi).2
    have high : fee X W u b ≤ outer (rank X) W u b.1 (rank X b.1 b.2) :=
      load_le_outer ..
    have := largest i hi
    have := visit.2
    have := here.2
    exact pool i.1 (together visit here).1 i.2 (by omega) (by omega)
  apply (Finset.card_le_card_of_injOn Prod.snd use separate).trans
  apply size.trans
  apply (Nat.mul_le_mul_left _ good.1).trans
  have ratio : load (rank X) W u b.1 (rank X b.1 b.2) ≤ (2*2^J+1)*fee X W u a :=
    comparable (eligible a ha).1 (eligible a ha).2 visit
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2^J) ratio)).trans
  simp only [congestion,Nat.mul_assoc,le_refl]

omit [Fintype ι] in
private theorem stop {y : ℕ → ℤ} {t r f : ℕ} (big : 20*R ≤ f)
    (met : f ≤ 20*R*(visits X y r t).card) :
    ∃ k ≤ r, f ≤ 20*R*(visits X y k t).card ∧ 2*(5*R*(visits X y k t).card) ≤ f := by
  have some : ∃ d, f ≤ 20*R*(visits X y d t).card := ⟨r,met⟩
  refine ⟨Nat.find some,Nat.find_min' some met,Nat.find_spec some,?_⟩
  cases e : Nat.find some with
  | zero =>
    have h : (visits X y 0 t).card ≤ 1 := by
      apply (Finset.card_filter_le ..).trans
      rw [short,Nat.card_Icc]
      omega
    have := Nat.mul_le_mul_left (5*R) h
    omega
  | succ k =>
    have prev := Nat.find_min some (show k < Nat.find some by omega)
    have sub : visits X y (k+1) t ⊆ insert (t-(k+1)) (visits X y k t) := by
      intro i hi
      obtain ⟨mem,close⟩ := Finset.mem_filter.mp hi
      have := Finset.mem_Icc.mp mem
      exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),close⟩)
    have step := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
    have h := Nat.mul_le_mul_left (5*R) step
    rw [Nat.mul_add,mul_one] at h
    rw [show 20*R = 4*(5*R) by omega,Nat.mul_assoc] at prev
    omega

/-- Either the whole span can be used, or enough of the times at
which the path meets a line can be used. -/
theorem charges (lines : Lines X R) (big : 20*R ≤ u)
    (room : W*u ≤ a.1) {y : ℕ → ℤ} (start : y a.1 = X a.1 a.2)
    (walk : Walk y (a.1-W*u) a.1) :
    (W*fee X W u a ≤ (short (W*u) a.1).card ∧
      ∀ s ∈ short (W*u) a.1, Allows X W u a s (y s)) ∨
    ∃ k ≤ W*u, fee X W u a ≤ 20*R*(visits X y k a.1).card ∧
      ∀ s ∈ visits X y k a.1, Allows X W u a s (y s) := by
  let f := fee X W u a
  have lo : u ≤ f := le_max_left ..
  have use (k) (hk : k ≤ W*u) (h : 2*(5*R*(visits X y k a.1).card) ≤ f) :
      ∀ s ∈ short k a.1, Allows X W u a s (y s) := by
    have localWalk : Walk y (a.1-k) a.1 := fun s hs => walk s (by omega)
    intro s hs
    have drift := (control lines localWalk start).2 s hs
    have := Finset.mem_Icc.mp hs
    exact ⟨Finset.mem_Icc.mpr (by omega),by change _ ≤ _ + f; omega,by change _ ≤ _ + f; omega⟩
  by_cases many : f ≤ 20*R*(visits X y (W*u) a.1).card
  · obtain ⟨k,hk,h,lim⟩ := stop (big.trans lo) many
    exact .inr ⟨k,hk,h,fun s hs => use k hk lim s (Finset.mem_filter.mp hs).1⟩
  rw [show 20*R = 4*(5*R) by omega,Nat.mul_assoc] at many
  have eq : fee X W u a = u := by
    have := (control lines walk start).1
    change ¬max u (cost (rank X) (short (W*u) a.1) (rank X a.1 a.2)) ≤ _ at many
    unfold fee load
    omega
  left
  refine ⟨?_,use _ le_rfl (by omega)⟩
  rw [eq,short,Nat.card_Icc]
  omega

end CellularAutomata.UniformLocal.MovingCuts
