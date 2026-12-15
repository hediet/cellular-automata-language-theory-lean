import CellularAutomata.proofs.uniform_local.unary
import CellularAutomata.proofs.advice_theory.marker_future_variation

/-!
# Length markers and shared volume

For each one-based marker position `p`, charge the prefix lengths from `p`
through the last input length at which the marker occurs. This counts each
marked prefix exactly once, no matter how often the position is reused.
For arbitrary retained input labels the same estimate must hold locally,
on every interval of prefix depths, not only from the origin.
-/

namespace CellularAutomata.UniformLocal

variable {α : Type} [Alphabet α] {f : ℕ → Option ℕ} {N p r : ℕ}

def markerArea (f : ℕ → Option ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N+1)) ×ˢ Finset.range (N+1)).filter fun pair =>
    0 < pair.1 ∧ pair.1 ≤ pair.2 ∧ ∃ n ∈ Finset.Icc pair.2 N, f n = some pair.1

def markerAreaFrom (f : ℕ → Option ℕ) (m N : ℕ) :=
  (markerArea f N).filter fun pair => m ≤ pair.2

theorem mem_markerArea :
    (p, r) ∈ markerArea f N ↔ 0 < p ∧ p ≤ r ∧ ∃ n, r ≤ n ∧ n ≤ N ∧ f n = some p := by
  simp only [markerArea, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc, and_assoc]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨positive, visible, n, bounds⟩
    exact ⟨by omega, by omega, positive, visible, n, bounds⟩

private theorem visible_prefix (w : Word α) (hit : (p, r) ∈ markerArea f w.length) :
    marker_list r p ∈ trie ((chain w).image (Advice.from_len_marker f)) := by
  obtain ⟨_, _, n, hr, hn, at_n⟩ := mem_markerArea.mp hit
  have len : (w.take n).length = n := by rw [List.length_take, min_eq_left hn]
  refine mem_trie.mpr ⟨_, Finset.mem_image.mpr
    ⟨w.take n, mem_chain.mpr (List.take_prefix _ _), rfl⟩, ?_⟩
  rw [from_len_marker_eq_marker_list f _ p (by rw [len, at_n]), len]
  exact (marker_list_take hr).symm ▸ List.take_prefix r (marker_list n p)

private theorem visible_count (w : Word α) (m : ℕ) :
    (markerAreaFrom f m w.length).card ≤
      ((trie ((chain w).image (Advice.from_len_marker f))).filter fun v => m ≤ v.length).card := by
  apply Finset.card_le_card_of_injOn fun pair => marker_list pair.2 pair.1
  · rintro ⟨p, r⟩ hp
    obtain ⟨hit, long⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨visible_prefix w hit, by rw [marker_list_len]; exact long⟩
  · rintro ⟨p, r⟩ hp ⟨q, s⟩ _ eq
    change marker_list r p = marker_list s q at eq
    have len := congrArg List.length eq
    rw [marker_list_len, marker_list_len] at len
    subst s
    obtain ⟨positive, visible, _⟩ := mem_markerArea.mp (Finset.mem_filter.mp hp).1
    show (p, r) = (q, r)
    rw [marker_list_inj visible positive eq]

omit [Alphabet α] in
private theorem marker_value (w : Word α) (f : ℕ → Option ℕ) :
    Advice.from_len_marker f w = marker_list w.length ((f w.length).getD 0) := by
  have h := rel_repr_from_len_marker f w []
  rw [rel_repr, List.append_nil, List.take_of_length_le (advice_len _ _).le] at h
  exact h

/-- The only shapes not charged to the area are the blank prefixes,
at most one for each depth in the interval. -/
theorem marker_area_from_bounds (f : ℕ → Option ℕ) (w : Word α) (m : ℕ) :
    let count := ((trie ((chain w).image (Advice.from_len_marker f))).filter
      fun u => m ≤ u.length).card
    (markerAreaFrom f m w.length).card ≤ count ∧
      count ≤ (markerAreaFrom f m w.length).card + (w.length+1-m) := by
  constructor
  · exact visible_count w m
  · let marked := (markerAreaFrom f m w.length).image fun pair => marker_list pair.2 pair.1
    let missing := (Finset.Icc m w.length).image fun j => marker_list j 0
    have cover : (trie ((chain w).image (Advice.from_len_marker f))).filter
        (fun u => m ≤ u.length) ⊆ marked ∪ missing := by
      intro u hu
      obtain ⟨inTree, long⟩ := Finset.mem_filter.mp hu
      obtain ⟨v, hv, sub⟩ := mem_trie.mp inTree
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have len := sub.length_le
      rw [advice_len] at len
      have le := (mem_chain.mp hx).length_le
      let pos := (f x.length).getD 0
      have eq : u = marker_list u.length pos := by
        conv => lhs; rw [List.prefix_iff_eq_take.mp sub]
        rw [marker_value, marker_list_take len]
      rw [Finset.mem_union, eq]
      by_cases present : 0 < pos ∧ pos ≤ u.length
      · apply Or.inl
        show marker_list u.length pos ∈ marked
        have at_x : f x.length = some pos := by
          cases h : f x.length with
          | none =>
            have positive := present.1
            simp [pos, h] at positive
          | some p => simp [pos, h]
        exact Finset.mem_image.mpr ⟨(pos, u.length), Finset.mem_filter.mpr
          ⟨mem_markerArea.mpr ⟨present.1, present.2, x.length, len, le, at_x⟩, long⟩, rfl⟩
      · apply Or.inr
        show marker_list u.length pos ∈ missing
        exact Finset.mem_image.mpr ⟨u.length, Finset.mem_Icc.mpr ⟨long, len.trans le⟩,
          (marker_list_of_out_of_range _ _ (by omega)).symm⟩
    exact (Finset.card_le_card cover).trans <| (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans (Nat.card_Icc _ _).le))

theorem marker_area_bounds (f : ℕ → Option ℕ) (w : Word α) :
    let count := (trie ((chain w).image (Advice.from_len_marker f))).card
    (markerArea f w.length).card ≤ count ∧ count ≤ (markerArea f w.length).card + w.length + 1 := by
  simpa [markerAreaFrom, Nat.add_assoc] using marker_area_from_bounds f w 0

/-- Exact trajectory criterion for the one-chain volume test. This is not
a sufficiency theorem for the existence of a local compiler. -/
theorem quadratic_marker_iff (α : Type) [Alphabet α] (f : ℕ → Option ℕ) :
    QuadraticOnChains (Advice.from_len_marker (α := α) f) ↔
      ∃ K : ℕ, ∀ n, (markerArea f n).card ≤ (n+1)*K := by
  rw [quadratic_iff_linear]
  constructor
  · rintro ⟨K, bound⟩
    refine ⟨K, fun n => ?_⟩
    let w := List.replicate n (default : α)
    show (markerArea f n).card ≤ (n+1)*K
    simpa only [w, List.length_replicate] using (marker_area_bounds f w).1.trans (bound w)
  · rintro ⟨K, bound⟩
    refine ⟨K+1, fun w => ?_⟩
    exact (marker_area_bounds f w).2.trans (by rw [Nat.mul_add_one]; have := bound w.length; omega)

private theorem lift_marker {σ : Type} [Alphabet σ] (π : α → σ) :
    (Advice.from_len_marker f).lift π = Advice.from_len_marker f := by
  apply advice_eq_iff
  funext w
  simp [Advice.lift, Advice.from_len_marker, Advice.from_marker]

private theorem marker_stable_unary (α : Type) [Alphabet α] (f : ℕ → Option ℕ) :
    StableExpansion (Advice.from_len_marker (α := α) f) ↔
      StableExpansion (Advice.from_len_marker (α := Unit) f) := by
  constructor
  · intro h σ _ π
    simpa only [lift_marker] using h σ (fun _ => default)
  · intro h σ _ π
    simpa only [lift_marker] using h σ (fun _ => ())

/-- Exactly the stable batch bound: count the visible marked prefixes in
*every* interval of depths, including ones far from the origin. -/
theorem stable_marker_iff (α : Type) [Alphabet α] (f : ℕ → Option ℕ) :
    StableExpansion (Advice.from_len_marker (α := α) f) ↔
      ∃ K : ℕ, ∀ m n, (markerAreaFrom f m n).card ≤ (n+1-m)*K := by
  rw [marker_stable_unary, stable_iff_intervals]
  have counts (m n : ℕ) :
      let total := (interval (Advice.from_len_marker f) m n).card
      (markerAreaFrom f m n).card ≤ total ∧ total ≤ (markerAreaFrom f m n).card + (n+1-m) := by
    simpa only [interval, List.length_replicate] using
      marker_area_from_bounds f (List.replicate n ()) m
  constructor
  · rintro ⟨K, bound⟩
    exact ⟨K, fun m n => (counts m n).1.trans (bound m n)⟩
  · rintro ⟨K, bound⟩
    refine ⟨K+1, fun m n => (counts m n).2.trans ?_⟩
    rw [Nat.mul_add_one]
    exact Nat.add_le_add_right (bound m n) _

/-- Even on a single constant input, the exact middle requires cubic volume.
The subrectangle uses markers `2k..3k` and prefix lengths `3k..4k`. -/
theorem middle_cubic (w : Word α) (k : ℕ) (len : w.length = 6*k) :
    k^3 ≤ volume ((chain w).image (Advice.middle α)) := by
  by_cases zero : k = 0
  · show k^3 ≤ _
    simp [zero]
  let pairs := Finset.Icc (2*k) (3*k) ×ˢ Finset.Icc (3*k) (4*k)
  let batch := (chain w).image (Advice.middle α)
  let large := batch.filter (fun v => 2*k ≤ v.length)
  have inside : pairs ⊆ markerAreaFrom (some ∘ middle_idx) (2*k) w.length := by
    rintro ⟨p, r⟩ hp
    simp only [pairs, Finset.mem_product, Finset.mem_Icc] at hp
    exact Finset.mem_filter.mpr ⟨mem_markerArea.mpr ⟨by omega, by omega, 2*p,
      by omega, by omega, by simp [middle_idx]⟩, by dsimp; omega⟩
  have visible : pairs.card ≤ (trie large).card := by
    apply ((Finset.card_le_card inside).trans (visible_count w (2*k))).trans
    apply Finset.card_le_card
    intro u hu
    obtain ⟨h, size⟩ := Finset.mem_filter.mp hu
    obtain ⟨v, hv, sub⟩ := mem_trie.mp h
    exact mem_trie.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, size.trans sub.length_le⟩, sub⟩
  calc
    k^3 = k*k*k := by ring
    _ ≤ pairs.card*k := by
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    _ ≤ (trie large).card*k := Nat.mul_le_mul_right k visible
    _ ≤ volume large := trie_le_volume _ _ fun _ hv => (Finset.mem_filter.mp hv).2
    _ ≤ volume batch := volume_mono (Finset.filter_subset _ batch)

theorem middle_not_quadratic (α : Type) [Alphabet α] :
    ¬QuadraticOnChains (Advice.middle α) := by
  rintro ⟨K, bound⟩
  let k := 36*K+1
  let w := List.replicate (6*k) (default : α)
  have len : w.length = 6*k := List.length_replicate
  have limit := (middle_cubic w k len).trans (bound w)
  rw [len] at limit
  show False
  nlinarith only [limit, Nat.mul_lt_mul_of_pos_left (show 36*K < k by unfold k; omega)
    (show 0 < k*k from Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]

end CellularAutomata.UniformLocal

namespace CellularAutomata.Advice

theorem middle_not_uniformlyLocallySimulatable (α : Type) [Alphabet α] :
    ¬(middle α).IsUniformlyLocallySimulatable :=
  fun h => UniformLocal.middle_not_quadratic α h.distortion.quadratic

end CellularAutomata.Advice
