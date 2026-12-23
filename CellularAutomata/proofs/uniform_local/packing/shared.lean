import CellularAutomata.proofs.uniform_local.packing.early
import CellularAutomata.proofs.uniform_local.pace.stem

/-!
# A shared budget for early labelled answers

The runs branch from one trunk, then each job has its own common stem
before its variable labels. Charge a job for its private columns. On
the trunk, even a term computed before the first mark has to contain
the raw labels identifying the job. Charge those places only once.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open MovingCuts Classical

abbrev Reader (α β : Type) := Table (Option α) (Option (α × β))

variable {α β : Type} [Alphabet α] [Alphabet β] {T : Reader α β}
    {A : Advice α β} {H D n d W : ℕ} {name : Word α → ℕ}
    {trunk stem : Word α} {X : Finset (Word α)}

/-- A word counts even if just one sufficiently high right-edge term
occurs by the end of the stem. No canonical choice of hit is needed. -/
def Before (T : Reader α β) (A : Advice α β) (stem x : Word α) :=
  stem <+: x ∧ ∃ t p i h, t + Int.natAbs p < stem.length ∧
    3*x.length ≤ 5*h ∧ Holds T x t p i h (A.retainInput x)

structure Job (T : Reader α β) (A : Advice α β) (D H : ℕ)
    (trunk : Word α) (name : Word α → ℕ) (n d W : ℕ)
    (stem : Word α) (X : Finset (Word α)) : Prop where
  band : H ≤ n ∧ n ≤ 2*H
  gain : 0 < W
  room : threshold T D W ≤ d
  lengths : d ≤ n ∧ n-d ≤ stem.length ∧ stem.length ≤ n
  shared : stem.take (n-d) <+: trunk
  early : ∀ x ∈ X, x.length = n ∧ Before T A stem x
  identify : ∀ x ∈ X, ∀ u, u <+: x → 2*n < 2*u.length+d → name u = n

noncomputable def common (T : Reader α β) (A : Advice α β)
    (n d : ℕ) (stem : Word α) (X : Finset (Word α)) :=
  (occupied T stem d (X.image A.retainInput)).filter fun z => col z < n-d

theorem Job.named (j : Job T A D H trunk name n d W stem X)
    {z : Place T.Slot} (hz : z ∈ common T A n d stem X) :
    name ((read T trunk z).payload.map Prod.fst) = n := by
  obtain ⟨occ,earlier⟩ := Finset.mem_filter.mp hz
  obtain ⟨y,mem,_,pre,long,_⟩ := mem_occupied.mp occ
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
  have seen : z.1+z.2.1.natAbs < (stem.take (n-d)).length := by
    rwa [List.length_take_of_le j.lengths.2.1]
  have eq : read T trunk z = read T stem z := by
    rw [read,read,same_run T j.shared seen,same_run T (List.take_prefix (n-d) stem) seen]
  rw [eq]
  apply j.identify x hx
  · simpa only [Advice.retainInput_fst] using pre.map Prod.fst
  rwa [List.length_map,← (j.early x hx).1,← advice_len A.retainInput x]

theorem Job.charge (j : Job T A D H trunk name n d W stem X) (cost : Bounds T D) :
    H*(W*X.card) ≤ overhead D*((common T A n d stem X).card +
      2*Fintype.card T.Slot*(2*H)*d) := by
  let Y := X.image A.retainInput
  have same : Y.card = X.card := Finset.card_image_of_injective _ fun x y eq => by
    simpa only [Advice.retainInput_fst] using congrArg (List.map Prod.fst) eq
  have ready : ∀ y ∈ Y, Early T stem n y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨len,pre,t,p,i,h,inside,tall,hit⟩ := j.early x hx
    refine ⟨by rw [advice_len,len],t,p,i,h,inside,len ▸ tall,?_⟩
    rwa [Holds,← same_run T pre inside]
  have charged := Packing.early cost j.lengths.2.2 j.lengths.1 j.gain j.room Y ready
  rw [same] at charged
  have sub : occupied T stem d Y ⊆ common T A n d stem X ∪ columns T (2*H) (n-d) n := by
    intro z hz
    by_cases old : col z < n-d
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,old⟩)
    obtain ⟨_,_,inside,_⟩ := mem_occupied.mp hz
    have time : col z < n := lt_of_lt_of_le inside j.lengths.2.2
    have := j.band
    exact Finset.mem_union_right _ (mem_columns
      (by unfold col at time; omega) (le_of_not_gt old) time)
  rw [Nat.mul_left_comm]
  apply (Nat.mul_le_mul_left W (Nat.mul_le_mul_right _ j.band.1)).trans
  apply charged.trans
  apply Nat.mul_le_mul_left
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add_left
  exact (size T _ _ _).trans (Nat.mul_le_mul_left _ (by omega))

/-- Each job may have its own gain and suffix length. A linear sum
of job lengths buys a linear weighted sum of early words. -/
def EarlyBudget (T : Reader α β) (A : Advice α β) (D : ℕ) :=
  ∀ (H : ℕ), 0 < H → ∀ (J : Finset ℕ) (trunk : Word α) (name : Word α → ℕ)
    (d W : ℕ → ℕ) (stem : ℕ → Word α) (X : ℕ → Finset (Word α)),
    (∀ n ∈ J, Job T A D H trunk name n (d n) (W n) (stem n) (X n)) →
    ∑ n ∈ J, W n*(X n).card ≤
      overhead D*(4*Fintype.card T.Slot)*(2*H + ∑ n ∈ J, d n)

theorem budget (cost : Bounds T D) (A : Advice α β) : EarlyBudget T A D := by
  intro H pos J trunk name d W stem X good
  let C (n) := common T A n (d n) (stem n) (X n)
  have apart : (J : Set ℕ).PairwiseDisjoint C := by
    intro n hn m hm ne
    exact Finset.disjoint_left.mpr fun _ l r =>
      ne (((good n hn).named l).symm.trans ((good m hm).named r))
  have sub : J.biUnion C ⊆ columns T (2*H) 0 (2*H) := by
    intro z hz
    obtain ⟨n,hn,mem⟩ := Finset.mem_biUnion.mp hz
    have lt := (Finset.mem_filter.mp mem).2
    have := (good n hn).band
    unfold col at lt
    exact mem_columns (by omega) (Nat.zero_le _) (by unfold col; omega)
  have total : ∑ n ∈ J, (C n).card ≤ 2*Fintype.card T.Slot*(2*H)*(2*H) := by
    rw [← Finset.card_biUnion apart]
    exact (Finset.card_le_card sub).trans (size T _ _ _)
  have bound := Finset.sum_le_sum fun n hn => (good n hn).charge cost
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at bound
  apply Nat.le_of_mul_le_mul_left _ pos
  apply bound.trans
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_right total _)).trans
  exact le_of_eq (by ring)

theorem uniform {γ : Type} [Alphabet γ] {B : Advice γ β}
    (h : B.IsUniformlyLocallySimulatable) (π : α → γ) :
    ∃ (T : Reader α β) (D : ℕ), T.Covers (B.lift π).retainInput ∧ Bounds T D ∧
      EarlyBudget T (B.lift π) D := by
  obtain ⟨p,ok⟩ := h α π Bool
  obtain ⟨T,cover⟩ := p.cover ok
  obtain ⟨D,cost⟩ := bounded T
  exact ⟨T,D,cover,cost,budget cost _⟩

end CellularAutomata.UniformLocal.Pace.Packing
