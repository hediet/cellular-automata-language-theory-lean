import CellularAutomata.proofs.uniform_local.menu

/-!
# Hitting heavy intervals of prefixes without a greedy search

Count votes on the path from the root to a word. At each quantile
keep the first vertex reaching it, but only if the subtree there is
still heavy. The latter test is essential: many branches could share
all but one of the votes needed to reach the quantile.
-/

namespace CellularAutomata.UniformLocal.Pace.Quantiles

variable {I β : Type} [DecidableEq β] (s : Finset I) (f : I → Word β)

def before (y : Word β) (r : ℕ) :=
  s.filter fun i => f i <+: y ∧ (f i).length < r

def interval (y : Word β) (r : ℕ) :=
  s.filter fun i => f i <+: y ∧ r ≤ (f i).length

def path (x : Word β) := s.filter fun i => f i <+: x

def subtree (x : Word β) := s.filter fun i => x <+: f i

def crossing (b j : ℕ) :=
  (s.image f).filter fun x =>
    b*(before s f x x.length).card < (j+1)*s.card ∧
    (j+1)*s.card ≤ b*(path s f x).card ∧ s.card ≤ b*(subtree s f x).card

def menu (b : ℕ) := (Finset.range b).biUnion (crossing s f b)

variable {s f} {x y : Word β} {b j : ℕ}

private theorem same (hx : x ∈ crossing s f b j) (hy : y ∈ crossing s f b j)
    (pre : x <+: y) : x = y := by
  apply pre.eq_of_length_le
  by_contra! lt
  have sub : path s f x ⊆ before s f y y.length := by
    intro i hi
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨mem,h.trans pre,h.length_le.trans_lt lt⟩
  exact (Finset.mem_filter.mp hy).2.1.not_ge
    ((Finset.mem_filter.mp hx).2.2.1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))

variable (s f b)

private theorem crossing_size (j : ℕ) : (crossing s f b j).card ≤ b := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|live
  · simp [crossing]
  have apart : (crossing s f b j : Set (Word β)).PairwiseDisjoint (subtree s f) := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro i left right
    rcases List.prefix_or_prefix_of_prefix (Finset.mem_filter.mp left).2
        (Finset.mem_filter.mp right).2 with le|le
    · exact ne (same hx hy le)
    · exact ne (same hy hx le).symm
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr live)
  calc
    _ = ∑ _ ∈ crossing s f b j, s.card := by simp
    _ ≤ ∑ x ∈ crossing s f b j, b*(subtree s f x).card :=
      Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2.2.2
    _ = b*((crossing s f b j).biUnion (subtree s f)).card := by
      rw [Finset.card_biUnion apart,Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card
      (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..))

theorem size : (menu s f b).card ≤ b*b :=
  (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => crossing_size s f b j).trans_eq
    (by rw [Finset.card_range])

theorem voted (hx : x ∈ menu s f b) : x ∈ s.image f := by
  obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp h).1

variable {s f b}

private theorem first (pos : 0 < j) (enough : j ≤ b*(path s f y).card) :
    ∃ x ∈ s.image f, x <+: y ∧ b*(before s f x x.length).card < j ∧
      j ≤ b*(path s f x).card := by
  have ex : ∃ d, j ≤ b*(path s f (y.take d)).card :=
    ⟨y.length,by rwa [List.take_length]⟩
  let d := Nat.find ex
  let x := y.take d
  have reached : j ≤ b*(path s f x).card := Nat.find_spec ex
  have low : b*(before s f x x.length).card < j := by
    by_cases zero : d = 0
    · simpa [before,x,zero] using pos
    have sub : before s f x x.length ⊆ path s f (y.take (d-1)) := by
      intro i hi
      obtain ⟨mem,pre,lt⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨mem,List.prefix_of_prefix_length_le
        (pre.trans (List.take_prefix ..)) (List.take_prefix ..) ?_⟩
      simp only [x,List.length_take] at lt ⊢
      omega
    exact lt_of_not_ge fun h => Nat.find_min ex (show d-1 < d by omega)
      (h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))
  refine ⟨x,?_,List.take_prefix ..,low,reached⟩
  by_contra missing
  have sub : path s f x ⊆ before s f x x.length := by
    intro i hi
    obtain ⟨mem,pre⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨mem,pre,lt_of_not_ge fun le =>
      missing (Finset.mem_image.mpr ⟨i,mem,pre.eq_of_length_le le⟩)⟩
  exact low.not_ge (reached.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))

/-- An interval carrying two quanta contains a crossing with at least
one quantum still in its subtree (counting the crossing vertex itself). -/
theorem hit {r : ℕ} (live : 0 < s.card) (heavy : 2*s.card ≤ b*(interval s f y r).card) :
    ∃ x ∈ menu s f b, x <+: y ∧ r ≤ x.length := by
  classical
  let a := b*(before s f y r).card
  let j := a/s.card
  have bounds : a < (j+1)*s.card ∧ (j+1)*s.card ≤ a+s.card := by
    refine ⟨by rw [mul_comm];exact Nat.lt_mul_div_succ a live,?_⟩
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have total : a+2*s.card ≤ b*(path s f y).card := by
    have split : before s f y r ∪ interval s f y r = path s f y := by
      ext i
      simp only [before,interval,path,Finset.mem_union,Finset.mem_filter]
      grind
    have apart : Disjoint (before s f y r) (interval s f y r) :=
      Finset.disjoint_left.mpr fun _ l h =>
        (Finset.mem_filter.mp l).2.2.not_ge (Finset.mem_filter.mp h).2.2
    rw [← split,Finset.card_union_of_disjoint apart,Nat.mul_add]
    exact Nat.add_le_add_left heavy _
  have lt : j < b := (Nat.div_lt_iff_lt_mul live).mpr
    (lt_of_lt_of_le (by omega : a < b*(path s f y).card)
      (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset ..))))
  obtain ⟨x,hx,pre,low,high⟩ := first (by omega : 0 < (j+1)*s.card)
    (by omega : (j+1)*s.card ≤ b*(path s f y).card)
  refine ⟨x,Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr lt,
    Finset.mem_filter.mpr ⟨hx,low,high,?_⟩⟩,pre,?_⟩
  · have sub : path s f y ⊆ before s f x x.length ∪ subtree s f x := by
      intro i hi
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp hi
      by_cases small : (f i).length < x.length
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨mem,List.prefix_of_prefix_length_le h pre small.le,small⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨mem,List.prefix_of_prefix_length_le pre h (not_lt.mp small)⟩)
    have bound := total.trans (Nat.mul_le_mul_left _
      ((Finset.card_le_card sub).trans (Finset.card_union_le ..)))
    rw [Nat.mul_add] at bound
    omega
  · by_contra! short
    have sub : path s f x ⊆ before s f y r := by
      intro i hi
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨mem,h.trans pre,h.length_le.trans_lt short⟩
    exact bounds.1.not_ge (high.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))

end CellularAutomata.UniformLocal.Pace.Quantiles
