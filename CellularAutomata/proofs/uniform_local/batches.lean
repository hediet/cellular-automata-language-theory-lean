import CellularAutomata.proofs.uniform_local.prefixes

/-!
# Shared volume is equivalent to prefix-tree expansion

The constants are uniform over *all* finite batches. This quantifier permits
filtering by length before applying either estimate. No ratio between the
longest and shortest words of the original batch is required.
-/

namespace CellularAutomata.UniformLocal

variable {α β : Type} [DecidableEq α] [DecidableEq β] {A : Advice α β}

def LinearOnBatches (A : Advice α β) : Prop :=
  ∃ K : ℕ, ∀ batch : Finset (Word α), (trie (batch.image A)).card ≤ (trie batch).card * K

theorem subset_trie (batch : Finset (Word α)) : batch ⊆ trie batch :=
  fun w hw => mem_trie.mpr ⟨w, hw, List.prefix_rfl⟩

theorem trie_mono {batch larger : Finset (Word α)} (sub : batch ⊆ larger) :
    trie batch ⊆ trie larger := by
  intro u hu
  obtain ⟨w, hw, pre⟩ := mem_trie.mp hu
  exact mem_trie.mpr ⟨w, sub hw, pre⟩

theorem trie_insert (w : Word α) (batch : Finset (Word α)) :
    trie (insert w batch) = chain w ∪ trie batch := Finset.biUnion_insert

theorem trie_map_le (batch : Finset (Word α)) (f : α → β) :
    (trie (batch.image (List.map f))).card ≤ (trie batch).card := by
  suffices sub : trie (batch.image (List.map f)) ⊆ (trie batch).image (List.map f) from
    (Finset.card_le_card sub).trans Finset.card_image_le
  intro v hv
  obtain ⟨y, hy, pre⟩ := mem_trie.mp hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨w.take v.length, mem_trie.mpr ⟨w, hw, List.take_prefix _ _⟩,
    List.map_take.trans (List.prefix_iff_eq_take.mp pre).symm⟩

/-- Apply the unweighted bound separately to each layer of the input.
The endpoint term pays for the one-letter edge case. -/
theorem LinearOnBatches.distortion (h : LinearOnBatches A) : BoundedDistortion A := by
  obtain ⟨K, bound⟩ := h
  refine ⟨K*3+1, fun batch => ?_⟩
  let n := batch.sup List.length
  have upper (v : Word β) (hv : v ∈ batch.image A) : v.length ≤ n := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [advice_len]
    exact Finset.le_sup (f := List.length) hw
  have layer : (∑ i ∈ Finset.range n,
      (trie ((batch.image A).filter fun w => 2*i+2 ≤ w.length)).card) ≤ volume batch * K := by
    apply le_trans _ (Nat.mul_le_mul_right K (layers_le_volume batch n))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simp only [Finset.filter_image, advice_len]
    exact bound _
  have sub : (batch.image A).erase [] ⊆ (batch.erase []).image A := by
    intro v hv
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have pos : 0 < w.length := by simpa using List.length_pos_of_ne_nil hne
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr
      ⟨List.ne_nil_of_length_pos pos, hw⟩, rfl⟩
  have endpoints := (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (endpoints_le_volume batch))
  rw [Nat.mul_add_one, ← Nat.mul_assoc]
  exact (volume_le_layers _ _ upper).trans (Nat.add_le_add (Nat.mul_le_mul_right 3 layer) endpoints)

private def shallow (batch : Finset (Word α)) (d : ℕ) :=
  (trie batch).filter fun u => u.length ≤ d

/-- A batch of long words pays for its whole trie using just the levels
above `d`: extend each short prefix by exactly `d+1` letters. -/
private theorem charge_deep {large batch : Finset (Word α)} (sub : large ⊆ batch)
    (d : ℕ) (long : ∀ w ∈ large, 2*d < w.length) :
    (trie large).card ≤ (trie batch \ shallow batch d).card * 2 := by
  let deep := trie batch \ shallow batch d
  let shorten := fun v : Word α => v.take (v.length - (d+1))
  have mem {v : Word α} (hv : v ∈ trie large) (hd : d < v.length) : v ∈ deep :=
    Finset.mem_sdiff.mpr ⟨trie_mono sub hv, fun h => hd.not_ge (Finset.mem_filter.mp h).2⟩
  have cover : trie large ⊆ deep ∪ deep.image shorten := by
    intro u hu
    rw [Finset.mem_union]
    by_cases short : u.length ≤ d
    · right
      obtain ⟨w, hw, pre⟩ := mem_trie.mp hu
      let extended := w.take (u.length + (d+1))
      have len : extended.length = u.length + (d+1) := by
        rw [List.length_take, min_eq_left (by have := long w hw; omega)]
      refine Finset.mem_image.mpr ⟨extended, mem (mem_trie.mpr
        ⟨w, hw, List.take_prefix _ _⟩) (by omega), ?_⟩
      show shorten extended = u
      rw [show shorten extended = extended.take u.length by simp [shorten, len]]
      unfold extended
      rw [List.take_take, min_eq_left (by omega)]
      exact (List.prefix_iff_eq_take.mp pre).symm
    · exact Or.inl (mem hu (by omega))
  rw [Nat.mul_two]
  exact (Finset.card_le_card cover).trans <| (Finset.card_union_le _ _).trans
    (Nat.add_le_add le_rfl Finset.card_image_le)

omit [DecidableEq α] in
private theorem split_bound (A : Advice α β) (batch : Finset (Word α)) (m : ℕ) :
    (trie (batch.image A)).card ≤
      (trie ((batch.filter fun w => w.length ≤ m).image A)).card +
      (trie ((batch.filter fun w => m < w.length).image A)).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro u hu
  obtain ⟨v, hv, pre⟩ := mem_trie.mp hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_union]
  rcases le_or_gt w.length m with short | long
  · exact Or.inl (mem_trie.mpr ⟨_, Finset.mem_image.mpr
      ⟨w, Finset.mem_filter.mpr ⟨hw, short⟩, rfl⟩, pre⟩)
  · exact Or.inr (mem_trie.mpr ⟨_, Finset.mem_image.mpr
      ⟨w, Finset.mem_filter.mpr ⟨hw, long⟩, rfl⟩, pre⟩)

/-- Halve the maximum length. The upper band charges only levels above
`n/4`, so every input prefix is charged at most twice over all bands. -/
theorem BoundedDistortion.linear (h : BoundedDistortion A) : LinearOnBatches A := by
  obtain ⟨K, bound⟩ := h.trie_bound
  let C := 10*K+2
  suffices budget : ∀ n : ℕ, ∀ batch : Finset (Word α), (∀ w ∈ batch, w.length ≤ n) →
      (trie (batch.image A)).card ≤
        ((trie batch).card + (shallow batch (n/2)).card) * C by
    refine ⟨2*C, fun batch => ?_⟩
    have cost := budget (batch.sup List.length) batch fun _ hw => Finset.le_sup hw
    rw [← mul_assoc, Nat.mul_two]
    exact cost.trans (Nat.mul_le_mul_right C
      (Nat.add_le_add_left (Finset.card_filter_le _ _) _))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro batch upper
    by_cases small : n < 2
    · have short (v : Word β) (hv : v ∈ batch.image A) : (chain v).card ≤ 2 := by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        exact (card_chain_le _).trans (by rw [advice_len]; have := upper w hw; omega)
      apply (Finset.card_biUnion_le_card_mul _ chain _ short).trans
      exact Nat.mul_le_mul (Finset.card_image_le.trans
        ((Finset.card_le_card (subset_trie batch)).trans (Nat.le_add_right _ _)))
        (by unfold C; omega)
    let m := n/2
    let short := batch.filter fun w => w.length ≤ m
    let long := batch.filter fun w => m < w.length
    have early : (trie (short.image A)).card ≤
        ((shallow batch m).card + (shallow batch (m/2)).card) * C := by
      have cost := ih m (by unfold m; omega) short fun _ hw => (Finset.mem_filter.mp hw).2
      have sub : trie short ⊆ shallow batch m := by
        intro u hu
        obtain ⟨w, hw, pre⟩ := mem_trie.mp hu
        exact Finset.mem_filter.mpr ⟨trie_mono (Finset.filter_subset _ _) hu,
          pre.length_le.trans (Finset.mem_filter.mp hw).2⟩
      exact cost.trans (Nat.mul_le_mul_right C (Nat.add_le_add (Finset.card_le_card sub)
        (Finset.card_le_card (Finset.filter_subset_filter _ (trie_mono (Finset.filter_subset _ _))))))
    have late : (trie (long.image A)).card ≤
        (trie batch \ shallow batch (m/2)).card * C := by
      have charge := charge_deep (large := long) (Finset.filter_subset _ batch) (m/2)
        (fun _ hw => by have := (Finset.mem_filter.mp hw).2; omega)
      have cost := bound long ((m+1)/2) 5 (by unfold m; omega) fun w hw => by
        obtain ⟨hw, hm⟩ := Finset.mem_filter.mp hw
        have := upper w hw
        unfold m at *
        omega
      apply cost.trans
      apply (Nat.mul_le_mul_right K (Nat.mul_le_mul_right 5 charge)).trans
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by unfold C; omega)
    have parts := Finset.card_sdiff_add_card_eq_card
      (show shallow batch (m/2) ⊆ trie batch from Finset.filter_subset _ _)
    apply (split_bound A batch m).trans
    apply (Nat.add_le_add early late).trans
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    change _ ≤ (trie batch).card + (shallow batch m).card
    omega

theorem distortion_iff_linear (A : Advice α β) :
    BoundedDistortion A ↔ LinearOnBatches A :=
  ⟨BoundedDistortion.linear, LinearOnBatches.distortion⟩

end CellularAutomata.UniformLocal
