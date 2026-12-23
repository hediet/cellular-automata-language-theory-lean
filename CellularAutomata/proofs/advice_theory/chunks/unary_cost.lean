import CellularAutomata.proofs.advice_theory.chunks.unary_plan

/-!
# Costs across deadlines

Sorting by attachment needs to move the entire earlier record, not
one token per inversion. Charge every crossed record inside the new
job's *full* suffix using the local reservation bound. The layout
estimate is summed separately over the actual doubling bands.
-/

namespace CellularAutomata.Advice.Unary

private theorem band (N : ℕ) :
    let H := Blocks.size N
    (∀ n, H ≤ n → n ≤ N → Blocks.size n = H) ∧
      (H = 1 ∨ 2 * Blocks.size (H-1) = H) := by
  induction N with
  | zero => exact ⟨by simp [Blocks.size],.inl rfl⟩
  | succ N ih =>
    rw [Blocks.size]
    split
    next edge =>
      constructor
      · intro n lo hi
        rw [le_antisymm hi lo,Blocks.size,ite_eq_left edge]
      exact .inr edge.symm
    next stay =>
      refine ⟨fun n lo hi => ?_,ih.2⟩
      rcases hi.eq_or_lt with rfl|lt
      · rw [Blocks.size,ite_eq_right stay]
      exact ih.1 _ lo (Nat.le_of_lt_succ lt)

namespace Recipe

variable {β : Type} [Alphabet β] (P : Recipe β)

def columns (n : ℕ) := P.kit.price (Blocks.size n) n (P.demand n)

def crossed (n : ℕ) :=
  (Finset.Ico 1 n).filter fun i => n-P.demand n ≤ i-P.demand i

variable {P} {A : Advice Unit β} (ok : P.Sound A)

theorem fits (n : ℕ) : P.demand n ≤ n := Nat.sub_le ..

namespace Sound

include ok

theorem enclosed (a b : ℕ) (s : Finset ℕ)
    (inside : ∀ n ∈ s, a+P.demand n ≤ n ∧ n ≤ b) :
    ∑ n ∈ s, P.demand n ≤ P.speed*((b-a)*P.width) := by
  let work (i : ℕ) := if i+a ∈ s then P.demand (i+a) else 0
  have small (i) : work i ≤ i := by
    unfold work
    split
    next mem => have := (inside _ mem).1; omega
    omega
  have bound (p : ℕ) (v : Finset ℕ)
      (live : ∀ i ∈ v, p ≤ i ∧ P.speed*(i-p) < work i) : v.card ≤ P.width := by
    have move : Function.Injective (fun i : ℕ => i+a) := fun _ _ e => Nat.add_right_cancel e
    rw [← Finset.card_image_of_injective v move]
    apply ok.width_le (p+a)
    intro n mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨le,lt⟩ := live _ hi
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_add_right,ok.sizes]
    unfold work at lt
    split at lt
    · exact lt
    omega
  have pos : 0 < P.speed := by unfold speed Tiers.rate; positivity
  obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [e] at bound ⊢
  refine le_trans ?_ (Suffixes.total_of_width work small bound (b-a))
  apply Finset.sum_le_sum_of_injOn (fun n => n-a)
  · intro i hi j hj eq
    change i-a = j-a at eq
    have := inside i hi
    have := inside j hj
    omega
  · intro z mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    have := inside i hi
    rw [Finset.mem_range]
    omega
  · intro i hi
    have := inside i hi
    simp [work,Nat.sub_add_cancel (by omega : a ≤ i),show i ∈ s from hi]
  exact fun _ _ _ => Nat.zero_le _

theorem insertion (n : ℕ) :
    ∑ i ∈ P.crossed n, P.demand i ≤ P.speed*(P.demand n*P.width) := by
  have fit := P.fits n
  have cost := ok.enclosed (n-P.demand n) n (P.crossed n) (by
    intro i mem
    obtain ⟨range,attached⟩ := Finset.mem_filter.mp mem
    have := Finset.mem_Ico.mp range
    have := P.fits i
    omega)
  rwa [Nat.sub_sub_self fit] at cost

theorem total (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, P.demand i ≤ P.speed*(N*P.width) := by
  simpa using ok.enclosed 0 N (Finset.Icc 1 N)
    (fun i mem => ⟨by simpa using P.fits i,(Finset.mem_Icc.mp mem).2⟩)

omit ok in
private theorem by_band {B : ℕ} (bill : P.kit.Linear B) (N : ℕ)
    (s : Finset ℕ) (within : ∀ n ∈ s, 0 < n ∧ n ≤ N) :
    ∑ n ∈ s, P.columns n ≤ B * (4 * Blocks.size N + ∑ n ∈ s, P.demand n) := by
  induction N using Nat.strong_induction_on generalizing s with
  | ind N ih =>
    by_cases z : N = 0
    · have e : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i mem => by
        have := within i mem; omega
      simp [e]
    let H := Blocks.size N
    have range := Blocks.range N
    have pos : 0 < H := by unfold H; omega
    have small : H ≤ N := range.2.2 (by omega)
    let prev := s.filter (· < H)
    let here := s.filter (fun n => ¬ n < H)
    have lower : ∑ n ∈ prev, P.columns n ≤ B * (2*H + ∑ n ∈ prev, P.demand n) := by
      rcases (band N).2 with one|half
      · have e : prev = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro n mem
          obtain ⟨old,lt⟩ := Finset.mem_filter.mp mem
          have := within n old
          unfold H at lt; omega
        simp [e]
      have less := ih (H-1) (by omega) prev (by
        intro n mem
        obtain ⟨old,lt⟩ := Finset.mem_filter.mp mem
        exact ⟨(within n old).1,by omega⟩)
      rwa [show 4*Blocks.size (H-1) = 2*H by unfold H; omega] at less
    have upper : ∑ n ∈ here, P.columns n ≤ B * (2*H + ∑ n ∈ here, P.demand n) := by
      have limits (n) (mem : n ∈ here) : H ≤ n ∧ n ≤ N := by
        obtain ⟨old,lt⟩ := Finset.mem_filter.mp mem
        exact ⟨by omega,(within n old).2⟩
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (bill H pos here P.demand ?_)
      · intro n mem
        rw [columns,(band N).1 _ (limits n mem).1 (limits n mem).2]
      intro n mem
      exact ⟨(limits n mem).1,(limits n mem).2.trans range.2.1.le,P.fits _⟩
    have joined := Nat.add_le_add lower upper
    rw [← Nat.mul_add,add_add_add_comm,show 2*H+2*H = 4*Blocks.size N by unfold H; omega]
      at joined
    simpa only [prev,here,Finset.sum_filter_add_sum_filter_not] using joined

theorem linear_columns : ∃ C, ∀ N, ∑ n ∈ Finset.Icc 1 N, P.columns n ≤ C*N := by
  obtain ⟨B,bill⟩ := ok.linear
  refine ⟨B*(4+P.speed*P.width),fun N => ?_⟩
  by_cases z : N = 0
  · simp [z]
  refine (by_band bill N _ (fun n mem => Finset.mem_Icc.mp mem)).trans ?_
  rw [Nat.mul_assoc B,Nat.add_mul,Nat.mul_assoc P.speed,Nat.mul_comm P.width]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ ((Blocks.range N).2.2 (by omega))) (ok.total N))

end Sound
end Recipe
end CellularAutomata.Advice.Unary
