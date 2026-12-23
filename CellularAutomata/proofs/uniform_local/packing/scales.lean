import CellularAutomata.proofs.uniform_local.packing.cuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# One scale shared by the launches

The wide interval at a launch fits in the next short interval after
shifting the right endpoint by one radius. Sum the log of the cut
cost over time and rank. The shift maps the summands injectively into
the next rectangle, so only a few costs can repeatedly jump.
-/

namespace CellularAutomata.UniformLocal.MovingCuts

variable {ι : Type} [Fintype ι] (rank : ℕ → ι → ℕ)

def short (r t : ℕ) := Finset.Icc (t-r) t
def wide (r t : ℕ) := Finset.Icc (t-2*r) (t+r)

noncomputable def load (W u t p : ℕ) := max u (cost rank (short (W*u) t) p)
noncomputable def outer (W u t p : ℕ) := max u (cost rank (wide (W*u) t) p)

def Good (W u J t p : ℕ) :=
  outer rank W u t p ≤ 2^J * load rank W u t p ∧
  Regular rank (wide (W*u) t) p (outer rank W u t p) (factor J)

private def grid (m n : ℕ) := Finset.range n ×ˢ Finset.range m

private noncomputable def jumps (n W u J : ℕ) :=
  (grid (Fintype.card ι) (n+W*u)).filter fun z =>
    2^J * load rank W u z.1 z.2 < outer rank W u z.1 z.2

private noncomputable def score (W base u : ℕ) (z : ℕ × ℕ) :=
  Nat.log 2 (load rank W u z.1 z.2) - Nat.log 2 base

private noncomputable def energy (n W base u : ℕ) :=
  ∑ z ∈ grid (Fintype.card ι) (n+W*u), score rank W base u z

variable {rank} {n W base u k : ℕ}

theorem mono_cost {I I' : Finset ℕ} (sub : I ⊆ I') (p : ℕ) :
    cost rank I p ≤ cost rank I' p :=
  shift (d := 0) sub (by omega) (by omega)

theorem load_le_outer (rank : ℕ → ι → ℕ) (W u t p : ℕ) :
    load rank W u t p ≤ outer rank W u t p := by
  apply max_le_max le_rfl
  apply mono_cost
  intro s
  simp only [short,wide,Finset.mem_Icc]
  omega

private theorem score_step (le : base ≤ u) (pos : 0 < base) (J t p : ℕ) :
    (if 2^J * load rank W u t p < outer rank W u t p then J else 0) +
        score rank W base u (t,p) ≤ score rank W base (4*u) (t+W*u,p) := by
  have grow : outer rank W u t p ≤ load rank W (4*u) (t+W*u) p := by
    apply max_le_max (by omega : u ≤ 4*u)
    apply mono_cost
    intro s
    simp only [short,wide,Finset.mem_Icc,Nat.mul_left_comm W 4]
    omega
  have start : base ≤ load rank W u t p := le.trans (le_max_left ..)
  simp only [score]
  split
  · rename_i h
    have inc : J + Nat.log 2 (load rank W u t p) ≤
        Nat.log 2 (load rank W (4*u) (t+W*u) p) := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))).trans
        (h.le.trans grow)
    have := Nat.log_mono_right (b := 2) start
    omega
  · have := Nat.log_mono_right (b := 2) ((load_le_outer ..).trans grow)
    omega

private theorem step (rank : ℕ → ι → ℕ) (n W J : ℕ) (le : base ≤ u) (pos : 0 < base) :
    (jumps rank n W u J).card * J + energy rank n W base u ≤ energy rank n W base (4*u) := by
  let move (z : ℕ × ℕ) := (z.1+W*u,z.2)
  let s := grid (Fintype.card ι) (n+W*u)
  let a (z : ℕ × ℕ) := if 2^J * load rank W u z.1 z.2 < outer rank W u z.1 z.2 then J else 0
  have count : (jumps rank n W u J).card * J = ∑ z ∈ s, a z := by
    simp only [a,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,s,jumps]
  rw [count,energy,energy,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum_of_injOn move
  · rintro ⟨t,p⟩ _ ⟨v,q⟩ _ eq
    simpa [move] using eq
  · intro z hz
    obtain ⟨⟨t,p⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    simp only [s,grid,move,Finset.mem_product,Finset.mem_range,Nat.mul_left_comm W 4] at mem ⊢
    omega
  · exact fun z _ => score_step le pos J z.1 z.2
  exact fun _ _ _ => Nat.zero_le _

private theorem total (rank : ℕ → ι → ℕ) (n W J : ℕ) (pos : 0 < base) (k : ℕ) :
    (∑ i ∈ Finset.range k, (jumps rank n W (4^i*base) J).card * J) ≤
      energy rank n W base (4^k*base) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have le : base ≤ 4^k*base := Nat.le_mul_of_pos_left _ (by positivity)
    rw [Finset.sum_range_succ,add_comm,pow_succ',Nat.mul_assoc]
    exact (Nat.add_le_add_left ih _).trans (step rank n W J le pos)

private theorem top (pos : 0 < base) (fit : W*(4^k*base) ≤ n)
    (cap : ∀ t p, p < Fintype.card ι →
      cost rank (short (W*(4^k*base)) t) p ≤ 2^k*(4^k*base)) :
    energy rank n W base (4^k*base) ≤ k*(6*(n*Fintype.card ι)) := by
  have limit (z : ℕ × ℕ) (hz : z ∈ grid (Fintype.card ι) (n+W*(4^k*base))) :
      score rank W base (4^k*base) z ≤ 3*k := by
    have size : load rank W (4^k*base) z.1 z.2 ≤ 2^(3*k)*base := by
      rw [show 3*k = k+2*k by omega,pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide,Nat.mul_assoc]
      exact max_le (Nat.le_mul_of_pos_left _ (by positivity))
        (cap _ _ (Finset.mem_range.mp (Finset.mem_product.mp hz).2))
    have log : Nat.log 2 (load rank W (4^k*base) z.1 z.2) < 3*k+Nat.log 2 base+1 := by
      apply Nat.log_lt_of_lt_pow (by unfold load; exact (lt_of_lt_of_le
        (Nat.mul_pos (by positivity : 0 < 4^k) pos) (le_max_left ..)).ne')
      rw [add_assoc,pow_add]
      exact lt_of_le_of_lt size (Nat.mul_lt_mul_of_pos_left
        (Nat.lt_pow_succ_log_self Nat.one_lt_two _) (by positivity))
    unfold score
    omega
  unfold energy
  apply (Finset.sum_le_sum limit).trans
  rw [Finset.sum_const,Nat.nsmul_eq_mul,grid,Finset.card_product,Finset.card_range,Finset.card_range]
  calc
    _ ≤ 2*n*Fintype.card ι*(3*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

/-- All but O(1/J) of the time-rank pairs are good at the *same*
scale. The cap is only needed at the largest scale. -/
theorem select (rank : ℕ → ι → ℕ) (J : ℕ) (pos : 0 < base) (hk : 0 < k)
    (fit : W*(4^k*base) ≤ n)
    (cap : ∀ t p, p < Fintype.card ι →
      cost rank (short (W*(4^k*base)) t) p ≤ 2^k*(4^k*base)) :
    ∃ u, base ≤ u ∧ u ≤ 4^k*base ∧ ∃ bad : Finset (ℕ × ℕ),
      bad.card * J ≤ 8*(n*Fintype.card ι) ∧
      ∀ t < n, ∀ p < Fintype.card ι, (t,p) ∉ bad → Good rank W u J t p := by
  classical
  have all := (total rank n W J pos k).trans (top pos fit cap)
  have avg : (∑ i ∈ Finset.range k, (jumps rank n W (4^i*base) J).card * J) ≤
      ∑ _i ∈ Finset.range k, 6*(n*Fintype.card ι) := by
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_range]
  obtain ⟨i,hi,small⟩ := Finset.exists_le_of_sum_le ⟨0,Finset.mem_range.mpr hk⟩ avg
  let u := 4^i*base
  have le : base ≤ u := Nat.le_mul_of_pos_left _ (by positivity)
  have live (t : ℕ) : (wide (W*u) t).Nonempty :=
    ⟨t,Finset.mem_Icc.mpr (by omega)⟩
  choose B bound ok using fun t => spatial rank (live t) (pos.trans_le le) J
  let bad := (Finset.range n).biUnion fun t => ({t} : Finset ℕ) ×ˢ B t
  have size : bad.card*J ≤ 2*(n*Fintype.card ι) := by
    apply (Nat.mul_le_mul_right J (Finset.card_biUnion_le (s := Finset.range n)
      (t := fun t => ({t} : Finset ℕ) ×ˢ B t))).trans
    simp only [Finset.card_product,Finset.card_singleton,one_mul,Finset.sum_mul]
    apply (Finset.sum_le_sum (fun t _ => bound t)).trans
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_range,Nat.mul_left_comm]
  refine ⟨u,le,Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Finset.mem_range.mp hi).le),jumps rank n W u J ∪ bad,?_,?_⟩
  · apply (Nat.mul_le_mul_right J (Finset.card_union_le ..)).trans
    rw [Nat.add_mul]
    change (jumps rank n W u J).card * J ≤ 6*(n*Fintype.card ι) at small
    omega
  intro t ht p hp outside
  constructor
  · by_contra! lt
    exact outside (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr hp⟩,lt⟩))
  · exact ok t p hp fun h => outside (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨t,Finset.mem_range.mpr ht,Finset.mem_product.mpr ⟨by simp,h⟩⟩))

end CellularAutomata.UniformLocal.MovingCuts
