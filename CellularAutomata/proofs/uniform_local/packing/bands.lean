import CellularAutomata.proofs.uniform_local.packing.charges

/-!
# A fixed number of disjoint depth bands

Select a band having few near-line slot-times. Its lower cutoff `s`
pays for `Q^s` possible sources of a shallow slot. Its upper cutoff
exceeds everything a path at any scale in this band can spend.
-/

namespace CellularAutomata.UniformLocal.MovingCuts

open Classical

variable {ι σ : Type} [Fintype ι] [Fintype σ]

abbrev Place (σ : Type) := ℕ × ℤ × σ

structure Diagram (ι σ : Type) where
  X : ℕ → ι → ℤ
  starts : Finset (Launch ι)
  path : Launch ι → ℕ → ℤ × σ
  depth : Place σ → ℕ

namespace Diagram

variable (P : Diagram ι σ)

def Uses (d : ℕ) (a : Launch ι) (z : Place σ) :=
  z.1 ∈ short d a.1 ∧ P.path a z.1 = z.2

def site (a : Launch ι) (t : ℕ) : Place σ := (t,P.path a t)

def Duty (W u : ℕ) (a : Launch ι) (z : Place σ) :=
  Allows P.X W u a z.1 z.2.1 ∧ P.path a z.1 = z.2

noncomputable def near (n : ℕ) : Finset (Place σ) :=
  (Finset.range n ×ˢ (Finset.univ : Finset ι) ×ˢ Finset.range 5 ×ˢ
    (Finset.univ : Finset σ)).image fun z =>
      (z.1,P.X z.1 z.2.1 + z.2.2.1 - 2,z.2.2.2)

theorem near_size (n : ℕ) :
    (P.near n).card ≤ 5*Fintype.card σ*(n*Fintype.card ι) := by
  apply Finset.card_image_le.trans
  simp only [Finset.card_product,Finset.card_range,Finset.card_univ]
  exact le_of_eq (by ring)

theorem near_mem {n : ℕ} {z : Place σ} (time : z.1 < n) (hit : Near P.X z.1 z.2.1) :
    z ∈ P.near n := by
  obtain ⟨i,lo,hi⟩ := hit
  refine Finset.mem_image.mpr ⟨(z.1,i,(z.2.1-P.X z.1 i+2).toNat,z.2.2),?_,?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr time,Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_univ _⟩⟩⟩
  · exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)

/-- `d` steps of each path are available. A place fixes its launch
once the line is specified. A shallow place needs few extra letters
to specify the line. -/
structure Valid (n d D Q : ℕ) (S : Finset (Place σ)) : Prop where
  lines : Lines P.X (Fintype.card σ)
  time : ∀ a ∈ P.starts, d ≤ a.1 ∧ a.1 < n
  launch : ∀ a ∈ P.starts, (P.path a a.1).1 = P.X a.1 a.2
  walk : ∀ a ∈ P.starts, Walk (fun t => (P.path a t).1) (a.1-d) a.1
  cover : ∀ a ∈ P.starts, ∀ t ∈ short d a.1,
    P.site a t ∈ S ∧ P.depth (P.site a t) ≤ D*(a.1-t)
  unique : ∀ a ∈ P.starts, ∀ b ∈ P.starts, ∀ z, P.Uses d a z → P.Uses d b z →
    a.2 = b.2 → a = b
  few : ∀ s z, P.depth z < s → (P.starts.filter fun a => P.Uses d a z).card ≤ Q^s

end Diagram

def levels (R W : ℕ) := Nat.log 2 (10*R*W)+1

def base (R J Q s : ℕ) := 1 + 40*R*J*(5*R)*Q^s

def ceiling (R J Q W s : ℕ) := 4^levels R W * base R J Q s

def next (R J D Q W s : ℕ) := s + (D+1)*(W*ceiling R J Q W s) + 1

def tariff (R J : ℕ) := 40*R*congestion J*J

def bands (R J : ℕ) := tariff R J * (5*R) + 1

/-- For fixed table and fixed launch density the iteration count
does not depend on the requested packing factor `W`. -/
def depthBound (R J D Q W : ℕ) :=
  (next R J D Q W)^[bands R J] 0

private theorem find_band {α : Type} (f : ℕ → ℕ) (B : Finset α) (cost : α → ℕ)
    (growth : ∀ s, s < f s) (k L H : ℕ) (pos : 0 < k) (limit : L*B.card ≤ k*H) :
    ∃ s, f s ≤ f^[k] 0 ∧
      L*(B.filter fun x => s ≤ cost x ∧ cost x < f s).card ≤ H := by
  let belowCut (i : ℕ) := B.filter fun x => cost x < f^[i] 0
  have incr (i : ℕ) : f^[i] 0 < f^[i+1] 0 := by
    rw [Function.iterate_succ_apply']
    apply growth
  have mono : StrictMono (fun i => f^[i] 0) := strictMono_nat_of_lt_succ incr
  by_contra! bad
  have over (i) (hi : i ≤ k) : i*H+i ≤ L*(belowCut i).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      have le : f^[i+1] 0 ≤ f^[k] 0 := mono.monotone hi
      rw [Function.iterate_succ_apply'] at le
      have step := bad (f^[i] 0) le
      rw [← Function.iterate_succ_apply' f] at step
      let band := B.filter fun x => f^[i] 0 ≤ cost x ∧ cost x < f^[i+1] 0
      have dis : Disjoint (belowCut i) band := Finset.disjoint_left.mpr fun _ h g =>
        (Finset.mem_filter.mp h).2.not_ge (Finset.mem_filter.mp g).2.1
      have sub : belowCut i ∪ band ⊆ belowCut (i+1) := by
        intro x hx
        rcases Finset.mem_union.mp hx with a|b
        · obtain ⟨mem,lt⟩ := Finset.mem_filter.mp a
          exact Finset.mem_filter.mpr ⟨mem,lt.trans (incr i)⟩
        obtain ⟨mem,_,lt⟩ := Finset.mem_filter.mp b
        exact Finset.mem_filter.mpr ⟨mem,lt⟩
      apply le_trans _ (Nat.mul_le_mul_left L (Finset.card_le_card sub))
      rw [Finset.card_union_of_disjoint dis,Nat.mul_add,Nat.succ_mul]
      have := ih (by omega)
      change H < L*band.card at step
      omega
  have := (over k le_rfl).trans ((Nat.mul_le_mul_left L
    (Finset.card_filter_le ..)).trans limit)
  omega

namespace Diagram

variable (P : Diagram ι σ)

noncomputable def hot (n s e : ℕ) :=
  (P.near n).filter fun z => s ≤ P.depth z ∧ P.depth z < e

theorem band (n J D Q W : ℕ) :
    let R := Fintype.card σ
    ∃ s, next R J D Q W s ≤ depthBound R J D Q W ∧
      tariff R J * (P.hot n s (next R J D Q W s)).card ≤ n*Fintype.card ι := by
  intro R
  apply find_band (next R J D Q W) (P.near n) P.depth
    (fun s => by unfold next; omega) (bands R J) _ _ (Nat.succ_pos _)
  apply (Nat.mul_le_mul_left _ (P.near_size n)).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

variable {P} {n d D Q W J u : ℕ} {S : Finset (Place σ)}

theorem Valid.prune (h : P.Valid n d D Q S) (pos : 0 < W) (J : ℕ) (s : ℕ)
    (fit : W*ceiling (Fintype.card σ) J Q W s ≤ d) (len : d ≤ n) :
    let R := Fintype.card σ
    ∃ u, base R J Q s ≤ u ∧ u ≤ ceiling R J Q W s ∧
      ∃ A ⊆ P.starts, P.starts.card*J ≤ A.card*J + 8*(n*Fintype.card ι) ∧
        ∀ a ∈ A, Kept P.X W u J a := by
  intro R
  have high : 0 < W*ceiling R J Q W s := by unfold ceiling base; positivity
  have bound (t p) (hp : p < Fintype.card ι) :
      cost (rank P.X) (short (W*ceiling R J Q W s) t) p ≤
        2^levels R W * ceiling R J Q W s := by
    apply (cap h.lines high t p hp).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide) _).le
  obtain ⟨u,lo,hi,B,size,ok⟩ := select (rank P.X) J (base := base R J Q s)
    (by unfold base; omega) (show 0 < levels R W by unfold levels; omega) (fit.trans len) bound
  let key (a : Launch ι) := (a.1,rank P.X a.1 a.2)
  let miss := P.starts.filter fun a => key a ∈ B
  have count : miss.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn key (fun _ e => (Finset.mem_filter.mp e).2) ?_
    rintro ⟨t,i⟩ _ ⟨v,j⟩ _ eq
    simp only [key,Prod.mk.injEq] at eq
    obtain ⟨rfl,same⟩ := eq
    exact Prod.ext rfl (MovingCuts.unique _ _ same)
  refine ⟨u,lo,hi,P.starts \ miss,Finset.sdiff_subset,?_,?_⟩
  · have loss := (Nat.mul_le_mul_right J count).trans size
    apply (Nat.mul_le_mul_right J (Finset.card_le_card_sdiff_add_card
      (s := P.starts) (t := miss))).trans
    rw [Nat.add_mul]
    omega
  intro a ha
  obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp ha
  exact ok a.1 (h.time a mem).2 _ (rank_lt P.X a.1 a.2)
    fun e => out (Finset.mem_filter.mpr ⟨mem,e⟩)

omit [Fintype σ] in
theorem uses_of_duty {z : Place σ} {a : Launch ι}
    (fit : W*u ≤ d) (visit : P.Duty W u a z) : P.Uses d a z := by
  have := Finset.mem_Icc.mp visit.1.1
  exact ⟨Finset.mem_Icc.mpr (by omega),visit.2⟩

theorem Valid.charged (h : P.Valid n d D Q S) (fit : W*u ≤ d)
    {A : Finset (Launch ι)} (sub : A ⊆ P.starts) (keep : ∀ a ∈ A, Kept P.X W u J a)
    (z : Place σ) (a : Launch ι) (ha : a ∈ A) (use : P.Duty W u a z) :
    (A.filter fun i => P.Duty W u i z).card ≤ congestion J * fee P.X W u a := by
  refine crowd (s := z.1) (z := z.2.1) ?_ ?_ (Finset.mem_filter.mpr ⟨ha,use⟩)
  · intro i hi
    obtain ⟨mem,visit⟩ := Finset.mem_filter.mp hi
    exact ⟨keep i mem,visit.1⟩
  intro i hi j hj
  obtain ⟨mi,vi⟩ := Finset.mem_filter.mp hi
  obtain ⟨mj,vj⟩ := Finset.mem_filter.mp hj
  exact h.unique _ (sub mi) _ (sub mj) z (uses_of_duty fit vi) (uses_of_duty fit vj)

end Diagram
end CellularAutomata.UniformLocal.MovingCuts
