import CellularAutomata.proofs.uniform_local.batches
import CellularAutomata.proofs.uniform_local.composition
import CellularAutomata.proofs.advice_theory.future_variation_closure

/-!
# Prefix geometry of advice pipelines

Keep the raw track after every alphabet lift, just as for local programs.
There are two ways to pay for prefixes: a finite menu of alternatives at
each prefix, or bounded stretching of the distance from the right end.
-/

namespace CellularAutomata.UniformLocal

variable {α β γ : Type} {A : Advice α β}

section Batches

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem LinearOnBatches.comp {B : Advice β γ} (first : LinearOnBatches A)
    (second : LinearOnBatches B) : LinearOnBatches (A.compose B) := by
  obtain ⟨K, left⟩ := first
  obtain ⟨L, right⟩ := second
  refine ⟨K*L, fun batch => ?_⟩
  have bound := (right (batch.image A)).trans (Nat.mul_le_mul_right L (left batch))
  rw [Finset.image_image, mul_assoc] at bound
  exact bound

theorem LinearOnBatches.relabel {B : Advice α γ} (h : LinearOnBatches A)
    (f : β → γ) (spec : ∀ w, (A w).map f = B w) : LinearOnBatches B := by
  obtain ⟨K, bound⟩ := h
  refine ⟨K, fun batch => ?_⟩
  have cost := (trie_map_le (batch.image A) f).trans (bound batch)
  rwa [Finset.image_image, show List.map f ∘ A = B.f from funext spec] at cost

theorem LinearOnBatches.of_variation (h : A.finite_future_variation) :
    LinearOnBatches A := by
  obtain ⟨K, bound⟩ := h
  have finite := fun p => Set.finite_of_encard_le_coe (bound p)
  let menu := fun p => (finite p).toFinset
  refine ⟨K, fun batch => ?_⟩
  have cover : trie (batch.image A) ⊆ (trie batch).biUnion menu := by
    intro v hv
    obtain ⟨y, hy, pre⟩ := mem_trie.mp hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    have len : v.length ≤ w.length := by simpa using pre.length_le
    refine Finset.mem_biUnion.mpr ⟨w.take v.length, mem_trie.mpr ⟨w, hw, List.take_prefix _ _⟩,
      (finite _).mem_toFinset.mpr ⟨w.drop v.length, Set.mem_univ _, ?_⟩⟩
    show rel_repr A (w.take v.length) (w.drop v.length) = v
    rw [rel_repr, List.take_append_drop, List.length_take, min_eq_left len]
    exact (List.prefix_iff_eq_take.mp pre).symm
  apply (Finset.card_le_card cover).trans
  apply Finset.card_biUnion_le_card_mul
  intro p _
  have size := bound p
  rw [← (finite p).coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at size
  exact ENat.coe_le_coe.mp size

end Batches

/-- The batch test on exactly the transformations demanded by the advice
simulation contract, not just on the isolated advice track. -/
def StableExpansion [Alphabet β] (A : Advice α β) : Prop :=
  ∀ (σ : Type) [Alphabet σ] (π : σ → α), LinearOnBatches (A.lift π).retainInput

namespace StableExpansion

variable [Alphabet α] [Alphabet β] [Alphabet γ]

theorem of_uniform (h : A.IsUniformlyLocallySimulatable) : StableExpansion A :=
  fun _ _ π => (h.lifted_distortion π).linear

theorem linear (h : StableExpansion A) : LinearOnBatches A := by
  apply (h α id).relabel Prod.snd
  intro w
  rw [Advice.retainInput_snd]
  simp [Advice.lift]

omit [Alphabet α] in
theorem of_variation (h : A.finite_future_variation) : StableExpansion A := by
  intro σ _ π
  have causal : (Advice.identity σ).causal := fun _ => ⟨rfl, fun _ => rfl⟩
  exact LinearOnBatches.of_variation (Advice.finite_future_variation_pair
    (Advice.finite_future_variation_of_causal causal) (Advice.finite_future_variation_lift h π))

omit [Alphabet α] in
theorem comp {B : Advice β γ} (left : StableExpansion A) (right : StableExpansion B) :
    StableExpansion (A.compose B) := by
  intro σ _ π
  exact ((left σ π).comp (right (σ × β) Prod.snd)).relabel _
    (Advice.retainInput_comp_map A B π)

omit [Alphabet α] in
theorem zip {B : Advice α γ} (left : StableExpansion A) (right : StableExpansion B) :
    StableExpansion (A.zip B) := by
  intro σ _ π
  exact ((left σ π).comp (right (σ × β) (fun x => π x.1))).relabel _
    (Advice.retainInput_zip_map A B π)

end StableExpansion

/-- If two prepared words agree up to `k`, at most `q` times the remaining
length of the shorter one, plus a startup constant, can change at the end.
Only actual prepared words are compared. -/
def PrefixSlope (prepare : Advice α β) (output : Advice α γ) (q c : ℕ) : Prop :=
  ∀ (w v : Word α) (k r : ℕ), w.length ≤ v.length → k ≤ w.length →
    r + q*(w.length-k) + c ≤ w.length →
    (prepare w).take k = (prepare v).take k → (output w).take r = (output v).take r

namespace PrefixSlope

variable {prepare : Advice α β} {output : Advice α γ} {q c : ℕ}

private theorem lift {σ : Type} [Alphabet σ] (h : PrefixSlope prepare output q c)
    (hq : 0 < q) (π : σ → α) :
    PrefixSlope (prepare.lift π).retainInput (output.lift π).retainInput q c := by
  intro w v k r len hk budget same
  have raw := congrArg (List.map Prod.fst) same
  have data := congrArg (List.map Prod.snd) same
  simp only [List.map_take, Advice.retainInput_fst] at raw
  simp only [List.map_take, Advice.retainInput_snd] at data
  have enough : r ≤ k := by have := Nat.le_mul_of_pos_left (w.length-k) hq; omega
  have sameRaw : w.take r = v.take r := by
    simpa only [List.take_take, min_eq_left enough] using congrArg (List.take r) raw
  have read := h (w.map π) (v.map π) k r (by simpa using len) (by simpa using hk)
    (by simpa using budget) data
  simp only [Advice.retainInput_apply, List.zip_eq_zipWith, List.take_zipWith, Advice.lift,
    sameRaw, read]

section Counting

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

private theorem insert_cost (A : Advice α β) (batch : Finset (Word α)) (w : Word α) :
    (trie ((insert w batch).image A)).card =
      (trie (batch.image A)).card + (chain (A w) \ trie (batch.image A)).card := by
  rw [Finset.image_insert, trie_insert]
  rw [Nat.add_comm, Finset.card_sdiff_add_card]

omit [DecidableEq α] in
private theorem fresh (h : PrefixSlope prepare output q c) (hq : 0 < q)
    (batch : Finset (Word α)) (w : Word α) (long : ∀ v ∈ batch, w.length ≤ v.length) :
    (chain (output w) \ trie (batch.image output)).card ≤
      (chain (prepare w) \ trie (batch.image prepare)).card * q + c := by
  let n := w.length
  let inputs := chain (prepare w) \ trie (batch.image prepare)
  let slots := inputs ×ˢ Finset.range q
  let decode := fun slot : Word β × ℕ =>
    (output w).take (n - (q*(n-slot.1.length) + slot.2 + c))
  let tail := fun d => (output w).take (n-d)
  have cover : chain (output w) \ trie (batch.image output) ⊆
      slots.image decode ∪ (Finset.range c).image tail := by
    intro u hu
    obtain ⟨pre, new⟩ := Finset.mem_sdiff.mp hu
    have sub := mem_chain.mp pre
    have len : u.length ≤ n := by simpa using sub.length_le
    have read := (List.prefix_iff_eq_take.mp sub).symm
    rw [Finset.mem_union]
    by_cases close : n-u.length < c
    · right
      refine Finset.mem_image.mpr ⟨n-u.length, Finset.mem_range.mpr close, ?_⟩
      show (output w).take (n-(n-u.length)) = u
      rw [Nat.sub_sub_self len, read]
    · left
      -- The quotient identifies a new input prefix, the remainder its lane.
      let d := n-u.length-c
      let k := n-d/q
      have div := Nat.div_add_mod d q
      have hd : d/q ≤ n := (Nat.div_le_self _ _).trans (by unfold d; omega)
      have hk : k ≤ w.length := Nat.sub_le _ _
      have dist : n-k = d/q := by unfold k; omega
      have budget : u.length + q*(n-k) + c ≤ n := by rw [dist]; unfold d at *; omega
      have freshInput : (prepare w).take k ∈ inputs := by
        refine Finset.mem_sdiff.mpr ⟨mem_chain.mpr (List.take_prefix _ _), ?_⟩
        intro old
        obtain ⟨y, hy, sub⟩ := mem_trie.mp old
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        have same := List.prefix_iff_eq_take.mp sub
        rw [List.length_take, advice_len, min_eq_left hk] at same
        have eq := h w v k u.length (long v hv) hk budget same
        have preV : u <+: output v := by
          rw [read.symm.trans eq]
          exact List.take_prefix _ _
        exact new (mem_trie.mpr ⟨output v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, preV⟩)
      refine Finset.mem_image.mpr ⟨((prepare w).take k, d%q),
        Finset.mem_product.mpr ⟨freshInput, Finset.mem_range.mpr (Nat.mod_lt _ hq)⟩, ?_⟩
      show decode ((prepare w).take k, d%q) = u
      simp only [decode, List.length_take, advice_len, min_eq_left hk, dist, div]
      rw [show n-(d+c) = u.length by unfold d; omega, read]
  apply (Finset.card_le_card cover).trans
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (Finset.card_image_le.trans (by simp [slots, inputs]))
    (Finset.card_image_le.trans (by simp))

theorem linear (h : PrefixSlope prepare output q c) (hq : 0 < q)
    (hp : LinearOnBatches prepare) : LinearOnBatches output := by
  obtain ⟨K, bound⟩ := hp
  refine ⟨K*q+c, fun batch => ?_⟩
  have cost : (trie (batch.image output)).card ≤
      (trie (batch.image prepare)).card * q + batch.card * c := by
    refine Finset.induction_on_min_value (List.length (α := α)) batch ?_ ?_
    · simp [trie]
    · intro w batch absent long ih
      rw [insert_cost output, insert_cost prepare, Finset.card_insert_of_notMem absent,
        Nat.add_mul, Nat.succ_mul]
      have := h.fresh hq batch w long
      omega
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact cost.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (bound batch))
    (Nat.mul_le_mul_right _ (Finset.card_le_card (subset_trie batch))))

end Counting

theorem stable [Alphabet β] [Alphabet γ] (h : PrefixSlope prepare output q c) (hq : 0 < q)
    (hp : StableExpansion prepare) : StableExpansion output :=
  fun σ _ π => (h.lift hq π).linear hq (hp σ π)

end PrefixSlope
end CellularAutomata.UniformLocal
