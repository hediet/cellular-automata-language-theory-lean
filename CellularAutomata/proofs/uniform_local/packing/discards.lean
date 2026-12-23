import CellularAutomata.proofs.uniform_local.packing.tree

/-!
# A linear weighted budget for failure of confinement

The last `k` symbols carry independent bits. Charge `2^G` whenever
*any* sufficiently high, full term occurs outside the final `G` columns.
Thus the same exceptional set works for every choice of root hits and
right descents. It need not be effectively recognized.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open Classical

structure Request (α : Type) where
  d : ℕ
  k : ℕ
  G : ℕ
  stem : Word α
  bit : ℕ → Bool → α

variable {α β : Type} [Alphabet α] [Alphabet β] {T : Reader α β}
    {A : Advice α β} {D H n : ℕ} {trunk : Word α} {name : Word α → ℕ}

namespace Request

variable (a : Request α)

noncomputable def words := variants a.stem a.bit a.k

def weight := 2^a.G

noncomputable def discards (T : Reader α β) (A : Advice α β) :=
  a.words.filter (Far T A a.G)

noncomputable def old (T : Reader α β) (A : Advice α β) :=
  a.words.filter (Before T A a.stem)

structure Fits (T : Reader α β) (D H : ℕ) (trunk : Word α)
    (name : Word α → ℕ) (n : ℕ) : Prop where
  band : H ≤ n ∧ n ≤ 2*H
  space : threshold T D a.weight ≤ a.d ∧ a.d ≤ n
  length : a.stem.length+a.k = n
  bits : a.G ≤ a.k ∧ 2^a.k ≤ a.d
  shared : a.stem.take (n-a.d) <+: trunk
  tag : ∀ x ∈ a.words, ∀ u, u <+: x → 2*n < 2*u.length+a.d → name u = n

variable {a}

theorem Fits.job (fit : a.Fits T D H trunk name n) (A : Advice α β) :
    Job T A D H trunk name n a.d a.weight a.stem (a.old T A) := by
  have k := (Nat.lt_two_pow_self (n := a.k)).le.trans fit.bits.2
  have len := fit.length
  refine ⟨fit.band,by unfold weight; positivity,fit.space.1,
    ⟨fit.space.2,by omega,by omega⟩,fit.shared,?_,?_⟩
  · intro x hx
    obtain ⟨mem,early⟩ := Finset.mem_filter.mp hx
    exact ⟨(variants_spec mem).2.trans len,early⟩
  exact fun x hx => fit.tag _ (Finset.mem_filter.mp hx).1

theorem Fits.bound (fit : a.Fits T D H trunk name n) (cost : Bounds T D) (A : Advice α β) :
    a.weight*(a.discards T A).card ≤ a.weight*(a.old T A).card + treeCost T D*a.d := by
  let X := a.discards T A \ a.old T A
  have large : scale D ≤ n := by
    have := fit.space.1.trans fit.space.2
    rw [threshold,Nat.mul_succ] at this
    omega
  have small : X.card ≤ treeCost T D*2^(a.k-a.G) := by
    refine tree (A := A) (f := a.bit) cost large fit.length X ?_
    intro x hx
    obtain ⟨far,notOld⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp far
    exact ⟨mem,hit,fun h => notOld (Finset.mem_filter.mpr ⟨mem,h⟩)⟩
  have keys : a.weight*2^(a.k-a.G) ≤ a.d := by
    rw [weight,← pow_add,Nat.add_sub_of_le fit.bits.1]
    exact fit.bits.2
  have split : (a.discards T A).card ≤ X.card + (a.old T A).card :=
    Finset.card_le_card_sdiff_add_card
  apply (Nat.mul_le_mul_left a.weight (split.trans (Nat.add_le_add_right small _))).trans
  rw [Nat.mul_add,Nat.mul_left_comm,add_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ keys) _

end Request

def DiscardBudget (T : Reader α β) (A : Advice α β) (D C : ℕ) :=
  ∀ (H : ℕ), 0 < H → ∀ (J : Finset ℕ) (trunk : Word α) (name : Word α → ℕ)
    (a : ℕ → Request α), (∀ n ∈ J, (a n).Fits T D H trunk name n) →
    ∑ n ∈ J, (a n).weight*((a n).discards T A).card ≤ C*(2*H + ∑ n ∈ J, (a n).d)

theorem discards (cost : Bounds T D) (A : Advice α β) :
    DiscardBudget T A D (overhead D*(4*Fintype.card T.Slot) + treeCost T D) := by
  intro H pos J trunk name a good
  have early := budget cost A H pos J trunk name (fun n => (a n).d) (fun n => (a n).weight)
    (fun n => (a n).stem) (fun n => (a n).old T A) (fun n hn => (good n hn).job A)
  apply (Finset.sum_le_sum (fun n hn => (good n hn).bound cost A)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Nat.add_mul]
  exact Nat.add_le_add early (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

theorem confinement {γ : Type} [Alphabet γ] {B : Advice γ β}
    (h : B.IsUniformlyLocallySimulatable) (π : α → γ) :
    ∃ (T : Reader α β) (D C : ℕ), T.Covers (B.lift π).retainInput ∧ Bounds T D ∧
      DiscardBudget T (B.lift π) D C := by
  obtain ⟨T,D,cover,cost,_⟩ := uniform h π
  exact ⟨T,D,_,cover,cost,discards cost _⟩

end CellularAutomata.UniformLocal.Pace.Packing
