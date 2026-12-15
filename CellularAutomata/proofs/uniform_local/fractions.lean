import CellularAutomata.proofs.uniform_local.markers

/-!
# An interior fractional marker cannot have vanishing relative error

It is enough to assume approximation along input lengths divisible by the
denominator. Sample many separated lengths at one scale: the accuracy forces
different positions, and the gap to the right boundary gives each one a
long interval in `markerArea`.
-/

namespace CellularAutomata.UniformLocal

variable {a b : ℕ} {f : ℕ → Option ℕ}

/-- On length `b*m`, eventually miss the desired position `a*m` by at most
`m/d`, for every fixed positive `d`. No constraint on other input lengths. -/
def TracksOnMultiples (f : ℕ → Option ℕ) (a b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ cutoff, ∀ m ≥ cutoff, ∃ p, f (b*m) = some p ∧
    p ≤ a*m + m/d ∧ a*m ≤ p + m/d

private theorem sample_margin (ha : 0 < a) (hab : a < b)
    {s M m p : ℕ} (hs : 0 < s) (small : s ≤ M)
    (lo : 4*b*M ≤ m) (hi : m ≤ (4*b+3)*M)
    (above : p ≤ a*m+s) (below : a*m ≤ p+s) :
    0 < p ∧ p + M ≤ b*(4*b*M) := by
  have room := Nat.mul_le_mul_right M (show 2 ≤ b by omega)
  constructor
  · show 0 < p
    nlinarith only [hs, small, lo, below, room, Nat.le_mul_of_pos_left m ha]
  · show p + M ≤ b*(4*b*M)
    have gap := Nat.mul_le_mul_right m (show a+1 ≤ b from hab)
    nlinarith only [above, small, lo, room, gap, Nat.mul_le_mul_left b hi]

private theorem sample_separated (ha : 0 < a) {s L : ℕ} (hs : 0 < s)
    {i j p q : ℕ} (hij : i < j)
    (hp : p ≤ a*(L + 3*(i*s)) + s) (hq : a*(L + 3*(j*s)) ≤ q+s) : p < q := by
  have dist : (L + 3*(i*s)) + 3*s ≤ L + 3*(j*s) := by
    nlinarith only [Nat.mul_le_mul_right s (show i+1 ≤ j from hij)]
  nlinarith only [hp, hq, hs, Nat.le_mul_of_pos_left s ha, Nat.mul_le_mul_left a dist]

/-- At scale `M`, each of the `J` samples contributes at least `M+1`
different marked prefixes before the common upper length `b*(4*b+3)*M`. -/
theorem TracksOnMultiples.large_area (tracks : TracksOnMultiples f a b)
    (ha : 0 < a) (hab : a < b) (J : ℕ) (hJ : 0 < J) :
    ∃ M > 0, J * (M+1) ≤ (markerArea f (b*(4*b+3)*M)).card := by
  let d := (4*b+3)*J
  obtain ⟨cutoff, approx⟩ := tracks d (Nat.mul_pos (by omega) hJ)
  let step := cutoff + 1
  let M := J*step
  let L := 4*b*M
  let sample := fun i : Fin J => L + 3*(i.val*step)
  have positive : 0 < step := Nat.succ_pos _
  have small : step ≤ M := Nat.le_mul_of_pos_left step hJ
  have base : M ≤ L := Nat.le_mul_of_pos_left M (by omega)
  have endpt : M ≤ b*L := base.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hi (i : Fin J) : sample i ≤ (4*b+3)*M := by
    have part : i.val*step ≤ M := Nat.mul_le_mul_right step i.isLt.le
    unfold sample L
    nlinarith only [part]
  have estimates (i : Fin J) : ∃ p, f (b*sample i) = some p ∧
      p ≤ a*sample i+step ∧ a*sample i ≤ p+step := by
    have late : cutoff ≤ sample i := by
      unfold sample
      exact (Nat.le_succ _).trans ((small.trans base).trans (Nat.le_add_right _ _))
    obtain ⟨p, hit, above, below⟩ := approx _ late
    have error : sample i / d ≤ step := by
      apply Nat.div_le_of_le_mul
      rw [show d*step = (4*b+3)*M by unfold d M; ring]
      exact hi i
    exact ⟨p, hit, by omega, by omega⟩
  choose pos hit above below using estimates
  have increasing : StrictMono pos := by
    intro i j hij
    exact sample_separated ha positive (L := L) (i := i.val) (j := j.val)
      hij (above i) (below j)
  let positions := (Finset.univ : Finset (Fin J)).image pos
  have covers : positions ×ˢ Finset.Icc (b*L-M) (b*L) ⊆
      markerArea f (b*(4*b+3)*M) := by
    rintro ⟨p, r⟩ hr
    simp only [positions, Finset.mem_product, Finset.mem_image, Finset.mem_Icc] at hr
    obtain ⟨⟨i, _, rfl⟩, low, high⟩ := hr
    have margin : 0 < pos i ∧ pos i + M ≤ b*L :=
      sample_margin ha hab positive small (Nat.le_add_right L _) (hi i) (above i) (below i)
    apply mem_markerArea.mpr
    refine ⟨margin.1, by omega, b*sample i,
      high.trans (Nat.mul_le_mul_left b (Nat.le_add_right L _)), ?_, hit i⟩
    rw [Nat.mul_assoc b]
    exact Nat.mul_le_mul_left b (hi i)
  refine ⟨M, positive.trans_le small, ?_⟩
  calc
    J * (M+1) = (positions ×ˢ Finset.Icc (b*L-M) (b*L)).card := by
      rw [Finset.card_product, Nat.card_Icc, Finset.card_image_of_injective _ increasing.injective,
        Finset.card_univ, Fintype.card_fin, show b*L+1-(b*L-M) = M+1 by omega]
    _ ≤ _ := Finset.card_le_card covers

theorem TracksOnMultiples.not_quadratic (tracks : TracksOnMultiples f a b)
    (ha : 0 < a) (hab : a < b) (α : Type) [Alphabet α] :
    ¬QuadraticOnChains (Advice.from_len_marker (α := α) f) := by
  intro h
  obtain ⟨K, area⟩ := (quadratic_marker_iff α f).mp h
  let C := b*(4*b+3)
  let J := (C+1)*K+1
  obtain ⟨M, _, lower⟩ := tracks.large_area ha hab J (Nat.succ_pos _)
  have contradiction : J * (M+1) ≤ (C+1)*K * (M+1) := by
    calc
      J * (M+1) ≤ (C*M+1)*K := lower.trans (area _)
      _ ≤ (C+1)*(M+1)*K := Nat.mul_le_mul_right K (by nlinarith)
      _ = _ := by ring
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right contradiction (Nat.succ_pos M))

theorem TracksOnMultiples.not_uniform (tracks : TracksOnMultiples f a b)
    (ha : 0 < a) (hab : a < b) (α : Type) [Alphabet α] :
    ¬(Advice.from_len_marker (α := α) f).IsUniformlyLocallySimulatable :=
  fun h => tracks.not_quadratic ha hab α h.distortion.quadratic

theorem exact_fraction_not_uniform (ha : 0 < a) (hab : a < b) (α : Type) [Alphabet α] :
    ¬(Advice.from_len_marker (α := α) (fun n => some (a*n/b))).IsUniformlyLocallySimulatable := by
  apply TracksOnMultiples.not_uniform _ ha hab
  intro d _
  refine ⟨0, fun m _ => ⟨a*m, ?_, Nat.le_add_right _ _, Nat.le_add_right _ _⟩⟩
  show some (a*(b*m)/b) = some (a*m)
  rw [mul_left_comm, Nat.mul_div_cancel_left _ (by omega)]

end CellularAutomata.UniformLocal
