import CellularAutomata.defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Cuts in a moving family of lines

A cut costs `d` if, up to `d` missing ranks on either side, two fixed
sets stay on their respective sides with slack `d` throughout the time
window. At most ranks only O(cost) *different lines* can visit the
nearby ranks during the whole window. A count at one time would not
give this conclusion.
-/

namespace CellularAutomata.UniformLocal.MovingCuts

variable {ι : Type} [Fintype ι] (rank : ℕ → ι → ℕ)

def Sides (I : Finset ℕ) (p d : ℕ) :=
  ∃ l r : Finset ι, p ≤ l.card+d ∧ Fintype.card ι ≤ p+r.card+d ∧
    (∀ t ∈ I, ∀ i ∈ l, rank t i < p+d) ∧
    (∀ t ∈ I, ∀ i ∈ r, p ≤ rank t i+d)

private theorem possible (I : Finset ℕ) (p : ℕ) : ∃ d, Sides rank I p d := by
  exact ⟨p+Fintype.card ι,∅,∅,by simp,by omega,by simp,by simp⟩

open Classical in
noncomputable def cost (I : Finset ℕ) (p : ℕ) := Nat.find (possible rank I p)

theorem sides (I : Finset ℕ) (p : ℕ) : Sides rank I p (cost rank I p) := by
  classical
  exact Nat.find_spec (possible rank I p)

variable {rank} {I J : Finset ℕ} {p q d u : ℕ}

theorem Sides.bound (h : Sides rank I p d) : cost rank I p ≤ d := by
  classical
  exact Nat.find_min' (possible rank I p) h

theorem shift (sub : I ⊆ J) (a : p ≤ q+d) (b : q ≤ p+d) :
    cost rank I p ≤ cost rank J q+d := by
  obtain ⟨l,r,lo,hi,left,right⟩ := sides rank J q
  apply Sides.bound
  refine ⟨l,r,by omega,by omega,?_,?_⟩
  · intro t ht i hi
    have := left t (sub ht) i hi
    omega
  · intro t ht i hi
    have := right t (sub ht) i hi
    omega

def Regular (rank : ℕ → ι → ℕ) (I : Finset ℕ) (p d C : ℕ) :=
  ∃ s : Finset ι, s.card ≤ C*d ∧
    ∀ t ∈ I, ∀ i, rank t i ≤ p+d → p ≤ rank t i+d → i ∈ s

def factor (k : ℕ) := 10 * 8^k

private def target (left : Bool) (p x : ℕ) := if left then p-x else p+x

private def edge (left : Bool) (m p x : ℕ) := if left then p ≤ x else m ≤ p+x

private def Bracket (f : ℕ → ℕ) (m k : ℕ) (left : Bool) (p : ℕ) :=
  ∃ x, 4*f p ≤ x ∧ x ≤ 8^k*(4*f p) ∧
    (edge left m p x ∨ 4*f (target left p x) ≤ x)

private def offset (f : ℕ → ℕ) (p i : ℕ) := Nat.log 8 (4*f p) + 1 + i

private theorem spacing {a b z : ℕ}
    (l : 8^a < 4*z) (h : 4*z ≤ 5*8^b) : a ≤ b := by
  by_contra! lt
  have := Nat.pow_le_pow_right (by decide : 0 < 8) (show b+1 ≤ a by omega)
  rw [pow_succ] at this
  omega

private theorem misses {f : ℕ → ℕ} (pos : ∀ j, 0 < f j)
    (lip : ∀ i j a, i ≤ j+a → j ≤ i+a → f i ≤ f j+a)
    (m k : ℕ) (left : Bool) (s : Finset ℕ)
    (bad : ∀ p ∈ s, ¬Bracket f m k left p) (inside : ∀ p ∈ s, p < m) :
    s.card * k ≤ m := by
  let tag (z : ℕ × ℕ) := target left z.1 (8^offset f z.1 z.2)
  have mark (p i : ℕ) (hp : p ∈ s) (hi : i < k) :
      let x := 8^offset f p i
      let j := tag (p,i)
      j < m ∧ (left = true → x < p) ∧ x < 4*f j ∧ 4*f j ≤ 5*x := by
    let x := 8^offset f p i
    have lo : 4*f p ≤ x :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 8) (4*f p)).le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ i))
    have hi' : x ≤ 8^k*(4*f p) := by
      have h := pos p
      calc
        x ≤ 8^(k+Nat.log 8 (4*f p)) :=
          Nat.pow_le_pow_right (by decide) (by unfold offset; omega)
        _ ≤ _ := by
          rw [pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
    have no : ¬edge left m p x := fun e => bad p hp ⟨x,lo,hi',.inl e⟩
    have lt : x < 4*f (target left p x) :=
      lt_of_not_ge fun g => bad p hp ⟨x,lo,hi',.inr g⟩
    have bound := lip (target left p x) p x
      (by unfold target; split <;> omega) (by unfold target; split <;> omega)
    have := inside p hp
    change tag (p,i) < m ∧ (left = true → x < p) ∧
      x < 4*f (target left p x) ∧ 4*f (target left p x) ≤ 5*x
    change target left p x < m ∧ _
    cases left <;> simp [edge,target] at no lt bound ⊢ <;> omega
  rw [← Finset.card_range k,← Finset.card_product,← Finset.card_range m]
  refine Finset.card_le_card_of_injOn tag ?_ ?_
  · rintro ⟨p,i⟩ h
    obtain ⟨hp,hi⟩ := Finset.mem_product.mp h
    exact Finset.mem_range.mpr (mark p i hp (Finset.mem_range.mp hi)).1
  · rintro ⟨p,i⟩ h ⟨q,j⟩ g eq
    obtain ⟨hp,hi⟩ := Finset.mem_product.mp h
    obtain ⟨hq,hj⟩ := Finset.mem_product.mp g
    obtain ⟨_,pi,a,b⟩ := mark p i hp (Finset.mem_range.mp hi)
    obtain ⟨_,qj,c,d⟩ := mark q j hq (Finset.mem_range.mp hj)
    rw [eq] at a b
    have e := le_antisymm (spacing a d) (spacing c b)
    have same : p = q := by
      change target left p (8^offset f p i) = target left q (8^offset f q j) at eq
      rw [e] at eq pi
      cases left <;> simp [target] at eq pi qj <;> omega
    subst q
    exact Prod.ext rfl (Nat.add_left_cancel e)

private theorem regular {k : ℕ} (live : I.Nonempty) (pos : 0 < u)
    (l : Bracket (fun q => max u (cost rank I q)) (Fintype.card ι) k true p)
    (r : Bracket (fun q => max u (cost rank I q)) (Fintype.card ι) k false p) :
    Regular rank I p (max u (cost rank I p)) (factor k) := by
  classical
  let b := max u (cost rank I p)
  obtain ⟨x,lx,ux,hx⟩ := l
  obtain ⟨y,ly,uy,hy⟩ := r
  dsimp only at lx ux ly uy
  obtain ⟨L,sizeL,before⟩ : ∃ L : Finset ι,
      4*p ≤ 4*L.card+5*x ∧ ∀ t ∈ I, ∀ i ∈ L, rank t i + b < p := by
    rcases hx with edge|small
    · change p ≤ x at edge
      exact ⟨∅,by omega,by simp⟩
    change 4*max u (cost rank I (p-x)) ≤ x at small
    obtain ⟨L,_,sz,_,left,_⟩ := sides rank I (p-x)
    by_cases le : p ≤ x
    · exact ⟨∅,by omega,by simp⟩
    refine ⟨L,by omega,fun t ht i hi => ?_⟩
    have := left t ht i hi
    unfold b
    omega
  obtain ⟨U,sizeU,after⟩ : ∃ U : Finset ι,
      4*Fintype.card ι ≤ 4*p+4*U.card+5*y ∧ ∀ t ∈ I, ∀ i ∈ U, p + b < rank t i := by
    rcases hy with edge|small
    · change Fintype.card ι ≤ p+y at edge
      exact ⟨∅,by omega,by simp⟩
    change 4*max u (cost rank I (p+y)) ≤ y at small
    obtain ⟨_,U,_,sz,_,right⟩ := sides rank I (p+y)
    refine ⟨U,by omega,fun t ht i hi => ?_⟩
    have := right t ht i hi
    unfold b
    omega
  have dis : Disjoint L U := by
    obtain ⟨t,ht⟩ := live
    intro s le lu i hi
    have := before t ht i (le hi)
    have := after t ht i (lu hi)
    exfalso; omega
  refine ⟨Finset.univ \ (L ∪ U),?_,fun t ht i a c => ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      Finset.card_union_of_disjoint dis,factor,Nat.mul_assoc]
    rw [Nat.mul_left_comm] at ux uy
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => ?_⟩
    rcases Finset.mem_union.mp h with left|right
    · exact (before t ht i left).not_ge c
    exact (after t ht i right).not_ge a

theorem spatial (rank : ℕ → ι → ℕ) (live : I.Nonempty) (pos : 0 < u) (k : ℕ) :
    ∃ bad : Finset ℕ, bad.card*k ≤ 2*Fintype.card ι ∧
      ∀ p < Fintype.card ι, p ∉ bad →
        Regular rank I p (max u (cost rank I p)) (factor k) := by
  classical
  let f (p : ℕ) := max u (cost rank I p)
  let m := Fintype.card ι
  let fail (l : Bool) := (Finset.range m).filter fun p => ¬Bracket f m k l p
  have bound (l : Bool) : (fail l).card*k ≤ m := by
    refine misses (f := f) (fun _ => pos.trans_le (le_max_left ..)) ?_ m k l _
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    intro i j a u v
    have := shift (rank := rank) (I := I) (Finset.Subset.refl _) u v
    unfold f
    omega
  refine ⟨fail true ∪ fail false,?_,fun p hp h => regular live pos ?_ ?_⟩
  · apply (Nat.mul_le_mul_right _ (Finset.card_union_le ..)).trans
    rw [Nat.add_mul,two_mul]
    exact Nat.add_le_add (bound _) (bound _)
  · exact of_not_not fun no => h (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp,no⟩))
  · exact of_not_not fun no => h (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp,no⟩))

end CellularAutomata.UniformLocal.MovingCuts
