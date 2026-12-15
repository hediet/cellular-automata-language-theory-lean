import CellularAutomata.proofs.uniform_local.markers

/-!
# Retaining input labels strictly strengthens the volume bound

At scale `M = 4^e`, use a burst of `D = 2^e` consecutive markers, each
`D` positions behind the right edge. Its area is linear in `M` but
quadratic in the length of the local window.
-/

namespace CellularAutomata.UniformLocal

def burstPosition (n : ℕ) : Option ℕ :=
  let e := Nat.log 4 n
  let start := 4^e
  let width := 2^e
  if start + width ≤ n ∧ n < start + 2*width then some (n-width) else none

def burstMarker : Advice Unit Bool := Advice.from_len_marker burstPosition

private def rectangle (e : ℕ) :=
  Finset.Ico (4^e) (4^e+2^e) ×ˢ Finset.Ico (4^e) (4^e+2*2^e)

private theorem rectangle_size (e : ℕ) : (rectangle e).card = 2*4^e := by
  rw [rectangle, Finset.card_product, Nat.card_Ico, Nat.card_Ico, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, Nat.mul_left_comm, ← Nat.mul_pow]

theorem burst_global (N : ℕ) : (markerArea burstPosition N).card ≤ (N+1)*3 := by
  have cover : markerArea burstPosition N ⊆
      (Finset.range (Nat.log 4 N+1)).biUnion rectangle := by
    rintro ⟨p, r⟩ hp
    obtain ⟨_, visible, n, long, small, hit⟩ := mem_markerArea.mp hp
    refine Finset.mem_biUnion.mpr ⟨Nat.log 4 n,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right small)), ?_⟩
    simp only [rectangle, Finset.mem_product, Finset.mem_Ico]
    simp only [burstPosition] at hit
    split at hit
    · have := Option.some.inj hit
      omega
    · contradiction
  have power : 4^(Nat.log 4 N) ≤ N+1 := by
    by_cases empty : N = 0
    · simp [empty]
    · exact (Nat.pow_log_le_self _ empty).trans (Nat.le_succ _)
  apply (Finset.card_le_card cover).trans
  apply Finset.card_biUnion_le.trans
  simp only [rectangle_size]
  rw [← Finset.mul_sum, Nat.geomSum_eq (by decide : 2 ≤ 4), pow_succ]
  omega

private theorem burst_hit {i e : ℕ} (hi : i < 2^e) :
    burstPosition (4^e+i+2^e) = some (4^e+i) := by
  have small : 2^e ≤ 4^e := Nat.pow_le_pow_left (by decide) e
  have scale : Nat.log 4 (4^e+i+2^e) = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · show 4^e ≤ _
      omega
    · rw [pow_succ]
      omega
  simp only [burstPosition, scale, if_pos (by omega : 4^e+2^e ≤ 4^e+i+2^e ∧
    4^e+i+2^e < 4^e+2*2^e), Nat.add_sub_cancel]

/-- Each marker `M+i` persists at all prefix lengths `M+i+j`, for `i,j < D`. -/
theorem burst_local (e : ℕ) :
    2^e * 2^e ≤ (markerAreaFrom burstPosition (4^e) (4^e+2*2^e-1)).card := by
  let square := Finset.range (2^e) ×ˢ Finset.range (2^e)
  have size : square.card = 2^e * 2^e := by simp [square]
  rw [← size]
  apply Finset.card_le_card_of_injOn fun pair => (4^e+pair.1, 4^e+pair.1+pair.2)
  · rintro ⟨i, j⟩ hp
    change (i, j) ∈ square at hp
    simp only [square, Finset.mem_product, Finset.mem_range] at hp
    have pos : 0 < (4:ℕ)^e := by positivity
    exact Finset.mem_filter.mpr ⟨mem_markerArea.mpr ⟨by omega, by omega, 4^e+i+2^e,
      by omega, by omega, burst_hit hp.1⟩, by dsimp; omega⟩
  · rintro ⟨i, j⟩ _ ⟨k, l⟩ _ eq
    simp only [Prod.mk.injEq] at eq ⊢
    omega

theorem burst_distortion : BoundedDistortion burstMarker :=
  (unary_distortion_iff_quadratic burstMarker).mpr
    ((quadratic_marker_iff Unit burstPosition).mpr ⟨3, burst_global⟩)

theorem burst_not_stable : ¬StableExpansion burstMarker := by
  intro stable
  obtain ⟨K, bound⟩ := (stable_marker_iff Unit burstPosition).mp stable
  let e := 2*K
  have size : 4^e+2*2^e-1+1-4^e = 2*2^e := by
    have pos : 0 < (4:ℕ)^e := by positivity
    omega
  have cost := (burst_local e).trans (bound _ _)
  rw [size, mul_comm 2 (2^e), mul_assoc] at cost
  exact Nat.lt_two_pow_self.not_ge (Nat.le_of_mul_le_mul_left cost (Nat.two_pow_pos e))

theorem burst_binary_unbounded :
    ¬BoundedDistortion (burstMarker.lift (fun _ : Bool => ())).retainInput :=
  fun h => burst_not_stable h.linear.intervals.stable

end CellularAutomata.UniformLocal
