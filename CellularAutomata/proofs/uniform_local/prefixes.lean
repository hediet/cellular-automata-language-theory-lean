import CellularAutomata.proofs.uniform_local.volume
import Mathlib.Data.Finset.Prod

/-!
# Reading shared volume off a prefix tree

A prefix and a height specify at most one term. Conversely, once the cone
contains the whole prefix, the term recovers both. Every word of length at
least `2*m` supplies `m` such heights for *each* of its prefixes.
-/

namespace CellularAutomata.UniformLocal

variable {α β : Type}

private def Term.height : Term α → ℕ
  | .leaf _ => 0
  | .node _ _ right => right.height + 1

private def Term.last : Term α → α
  | .leaf a => a
  | .node _ _ right => right.last

/-- Read the leaves from left to right, skipping overlaps and border symbols. -/
private def Term.payload : Term (Option α) → Word α
  | .leaf a => a.toList
  | .node l c r => l.payload ++ c.last.toList ++ r.last.toList

private theorem tip_height (t : ℕ) (w : Word α) : (tip t w).height = t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih

private theorem tip_last (t : ℕ) (w : Word α) : (tip t w).last = w.getLast? := by
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

private theorem snoc (w : Word α) : w.dropLast ++ w.getLast?.toList = w := by
  by_cases h : w = []
  · show w.dropLast ++ w.getLast?.toList = w
    subst w
    rfl
  · rw [List.getLast?_eq_getLast_of_ne_nil h, Option.toList_some]
    exact List.dropLast_append_getLast h

private theorem tip_payload (t : ℕ) (w : Word α) (hw : w.length ≤ 2*t+1) :
    (tip t w).payload = w := by
  induction t generalizing w with
  | zero =>
    show w.getLast?.toList = w
    have empty : w.dropLast = [] := List.eq_nil_of_length_eq_zero (by
      rw [List.length_dropLast]
      omega)
    simpa only [empty, List.nil_append] using snoc w
  | succ t ih =>
    show (tip (t+1) w).payload = w
    rw [tip, Term.payload, tip_last, tip_last,
      ih _ (by rw [List.length_dropLast, List.length_dropLast]; omega), snoc, snoc]

private def encode (pair : Word α × ℕ) :=
  tip (pair.1.length / 2 + pair.2) pair.1

private theorem encode_injective : Function.Injective (encode (α := α)) := by
  let decode := fun t : Term (Option α) => (t.payload, t.height - t.payload.length / 2)
  suffices Function.LeftInverse decode encode from this.injective
  rintro ⟨w, i⟩
  show decode (tip (w.length/2 + i) w) = (w, i)
  unfold decode
  rw [tip_height, tip_payload _ _ (by omega), Nat.add_sub_cancel_left]

variable [DecidableEq α]

def chain (w : Word α) := w.inits.toFinset

def trie (batch : Finset (Word α)) := batch.biUnion chain

@[simp] theorem mem_chain {u w : Word α} : u ∈ chain w ↔ u <+: w := by
  rw [chain, List.mem_toFinset, List.mem_inits]

@[simp] theorem mem_trie {u : Word α} {batch : Finset (Word α)} :
    u ∈ trie batch ↔ ∃ w ∈ batch, u <+: w := by
  simp only [trie, Finset.mem_biUnion, mem_chain]

theorem card_chain_le (w : Word α) : (chain w).card ≤ w.length + 1 := by
  simpa only [chain, List.length_inits] using List.toFinset_card_le w.inits

theorem volume_mono {a b : Finset (Word α)} (sub : a ⊆ b) : volume a ≤ volume b := by
  apply Finset.card_le_card
  intro u hu
  obtain ⟨w, hw, hne, hit⟩ := mem_dag.mp hu
  exact mem_dag.mpr ⟨w, sub hw, hne, hit⟩

private theorem nodes_subset (t : ℕ) (w : Word α) {s : Finset (Term (Option α))}
    (covers : ∀ j ≤ t, ∀ u : Word α, u <+: w → tip j u ∈ s) :
    (tip t w).nodes ⊆ s := by
  induction t generalizing w with
  | zero =>
    show {tip 0 w} ⊆ s
    exact Finset.singleton_subset_iff.mpr (covers 0 le_rfl w List.prefix_rfl)
  | succ t ih =>
    have earlier : ∀ v : Word α, v <+: w → (tip t v).nodes ⊆ s := by
      intro v hv
      exact ih v fun j hj u hu => covers j (by omega) u (hu.trans hv)
    rw [tip, Term.nodes, Finset.insert_subset_iff]
    have left := List.dropLast_prefix w
    exact ⟨covers _ le_rfl w List.prefix_rfl,
      Finset.union_subset (Finset.union_subset
        (earlier _ ((List.dropLast_prefix _).trans left)) (earlier _ left))
        (earlier _ List.prefix_rfl)⟩

/-- Each prefix can contribute at most one distinct term per height. -/
theorem volume_le_trie (batch : Finset (Word α)) (n : ℕ)
    (upper : ∀ w ∈ batch, w.length ≤ n) :
    volume batch ≤ (trie batch).card * n := by
  let slots := trie batch ×ˢ Finset.range n
  calc
    volume batch ≤ (slots.image fun pair => tip pair.2 pair.1).card := by
      apply Finset.card_le_card
      intro term ht
      obtain ⟨w, hw, hne, hit⟩ := mem_dag.mp ht
      refine nodes_subset (w.length-1) w ?_ hit
      intro j hj u hu
      have := List.length_pos_of_ne_nil hne
      have := upper w hw
      exact Finset.mem_image.mpr ⟨(u, j), Finset.mem_product.mpr
        ⟨mem_trie.mpr ⟨w, hw, hu⟩, Finset.mem_range.mpr (by dsimp; omega)⟩, rfl⟩
    _ ≤ slots.card := Finset.card_image_le
    _ = (trie batch).card * n := by rw [Finset.card_product, Finset.card_range]

omit [DecidableEq α] in
theorem prefix_of_shorter {u w : Word α} (h : u <+: w) (j : ℕ) (hj : u.length ≤ j) :
    u <+: w.take j := by
  rw [List.prefix_iff_eq_take, List.take_take, min_eq_left hj]
  exact List.prefix_iff_eq_take.mp h

omit [DecidableEq α] in
private theorem prefix_drop {u w : Word α} (h : u <+: w) (lt : u.length < w.length) :
    u <+: w.dropLast := by
  rw [List.dropLast_eq_take]
  exact prefix_of_shorter h _ (by omega)

/-- One backward step can remove zero, one or two letters at the right edge. -/
private theorem tip_mem {s : ℕ} {u : Word α} (t : ℕ) (w : Word α)
    (hu : u <+: w) (hs : s ≤ t) (reach : w.length ≤ u.length + 2*(t-s)) :
    tip s u ∈ (tip t w).nodes := by
  induction t generalizing w with
  | zero =>
    have := hu.length_le
    rw [hu.eq_of_length (by omega), show s = 0 by omega]
    exact Term.mem_nodes _
  | succ t ih =>
    have := hu.length_le
    by_cases eq : s = t+1
    · show tip s u ∈ (tip (t+1) w).nodes
      rw [hu.eq_of_length (by omega), eq]
      exact Term.mem_nodes _
    rw [tip, Term.nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_union]
    right
    by_cases full : u.length = w.length
    · show _ ∨ tip s u ∈ (tip t w).nodes
      exact Or.inr (ih w hu (by omega) (by omega))
    have shorter := prefix_drop hu (by omega)
    left
    by_cases one : u.length = w.length-1
    · show _ ∨ tip s u ∈ (tip t w.dropLast).nodes
      exact Or.inr (ih _ shorter (by omega) (by rw [List.length_dropLast]; omega))
    · show tip s u ∈ (tip t w.dropLast.dropLast).nodes ∨ _
      exact Or.inl (ih _ (prefix_drop shorter (by rw [List.length_dropLast]; omega))
        (by omega) (by rw [List.length_dropLast, List.length_dropLast]; omega))

/-! ## Unequal lengths

Count each prefix once for every two levels of its longest extension in
the batch. The weight is a sum of ordinary trie sizes on nested subbatches.
-/

private def layers (batch : Finset (Word α)) (n : ℕ) :=
  (Finset.range n).biUnion fun i =>
    trie (batch.filter fun w => 2*i+2 ≤ w.length) ×ˢ {i}

private theorem layers_card (batch : Finset (Word α)) (n : ℕ) :
    (layers batch n).card =
      ∑ i ∈ Finset.range n, (trie (batch.filter fun w => 2*i+2 ≤ w.length)).card := by
  unfold layers
  rw [Finset.card_biUnion]
  · simp only [Finset.card_product, Finset.card_singleton, mul_one]
  · intro i _ j _ different
    apply Finset.disjoint_left.mpr
    intro pair hi hj
    exact different ((Finset.mem_singleton.mp (Finset.mem_product.mp hi).2).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hj).2))

theorem layers_le_volume (batch : Finset (Word α)) (n : ℕ) :
    (∑ i ∈ Finset.range n, (trie (batch.filter fun w => 2*i+2 ≤ w.length)).card)
      ≤ volume batch := by
  rw [← layers_card]
  apply Finset.card_le_card_of_injOn encode _ encode_injective.injOn
  rintro ⟨u, i⟩ hi
  obtain ⟨j, _, mem⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨hu, eq⟩ := Finset.mem_product.mp mem
  have : i = j := Finset.mem_singleton.mp eq
  subst j
  obtain ⟨w, hw, hprefix⟩ := mem_trie.mp hu
  obtain ⟨hw, len⟩ := Finset.mem_filter.mp hw
  change u <+: w at hprefix
  have := hprefix.length_le
  show tip (u.length/2+i) u ∈ dag batch
  exact mem_dag.mpr ⟨w, hw, List.ne_nil_of_length_pos (by omega),
    tip_mem (s := u.length/2+i) (u := u) _ _ hprefix (by omega) (by omega)⟩

/-- Group heights in threes. A one-letter word has no layer, but its
entire contribution is just its own root. -/
theorem volume_le_layers (batch : Finset (Word α)) (n : ℕ)
    (upper : ∀ w ∈ batch, w.length ≤ n) :
    volume batch ≤ (∑ i ∈ Finset.range n,
      (trie (batch.filter fun w => 2*i+2 ≤ w.length)).card) * 3 + (batch.erase []).card := by
  rw [← layers_card]
  let slots := layers batch n ×ˢ Finset.range 3
  let decode := fun slot : (Word α × ℕ) × ℕ => tip (3*slot.1.2 + slot.2) slot.1.1
  have cover : dag batch ⊆ slots.image decode ∪ (batch.erase []).image root := by
    intro term ht
    obtain ⟨w, hw, hne, hit⟩ := mem_dag.mp ht
    rw [Finset.mem_union]
    by_cases long : 2 ≤ w.length
    · left
      show term ∈ slots.image decode
      refine nodes_subset (w.length-1) w ?_ hit
      intro j hj u hu
      have := upper w hw
      have entry : (u, j/3) ∈ layers batch n := by
        refine Finset.mem_biUnion.mpr ⟨j/3, Finset.mem_range.mpr (by omega), ?_⟩
        exact Finset.mem_product.mpr ⟨mem_trie.mpr
          ⟨w, Finset.mem_filter.mpr ⟨hw, by omega⟩, hu⟩, Finset.mem_singleton_self _⟩
      exact Finset.mem_image.mpr ⟨((u, j/3), j%3),
        Finset.mem_product.mpr ⟨entry, Finset.mem_range.mpr (by dsimp; omega)⟩,
        by simp only [decode, Nat.div_add_mod]⟩
    · right
      show term ∈ (batch.erase []).image root
      have eq : term = root w := by
        simpa only [root, show w.length-1 = 0 by omega, tip, Term.nodes,
          Finset.mem_singleton] using hit
      exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hne, hw⟩, eq.symm⟩
  apply (Finset.card_le_card cover).trans
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (Finset.card_image_le.trans (by simp [slots])) Finset.card_image_le

theorem endpoints_le_volume (batch : Finset (Word α)) :
    (batch.erase []).card ≤ volume batch := by
  apply Finset.card_le_card_of_injOn root
  · intro w hw
    obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
    exact mem_dag.mpr ⟨w, hw, hne, Term.mem_nodes _⟩
  · intro u _ v _ eq
    simpa only [root, tip_payload (u.length-1) u (by omega),
      tip_payload (v.length-1) v (by omega)] using congrArg Term.payload eq

/-- Each prefix occurs at `m` different heights with its entire content
recoverable. The resulting terms are distinct across both coordinates. -/
theorem trie_le_volume (batch : Finset (Word α)) (m : ℕ)
    (lower : ∀ w ∈ batch, 2*m ≤ w.length) :
    (trie batch).card * m ≤ volume batch := by
  apply le_trans _ (layers_le_volume batch m)
  calc
    (trie batch).card * m = ∑ _ ∈ Finset.range m, (trie batch).card := by
      simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have := Finset.mem_range.mp hi
      rw [Finset.filter_true_of_mem (fun w hw => by have := lower w hw; omega)]

/-- Different prefixes of length `d` stay distinct for at least `h` more
levels whenever all the words extend to length `d+h`. -/
theorem spread_le_trie (batch : Finset (Word α)) (d h : ℕ)
    (lower : ∀ w ∈ batch, d+h ≤ w.length) :
    (batch.image (List.take d)).card * (h+1) ≤ (trie batch).card := by
  rw [← Finset.card_range (h+1), ← Finset.card_product]
  apply Finset.card_le_card_of_surjOn fun w : Word α => (w.take d, w.length - d)
  rintro ⟨u, i⟩ hi
  obtain ⟨hu, hi⟩ := Finset.mem_product.mp hi
  obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp hu
  have index : i < h+1 := Finset.mem_range.mp hi
  have len := lower w hw
  refine ⟨w.take (d+i), mem_trie.mpr ⟨w, hw, List.take_prefix _ _⟩, ?_⟩
  show ((w.take (d+i)).take d, (w.take (d+i)).length - d) = (u, i)
  rw [List.take_take, min_eq_left (by omega), List.length_take, min_eq_left (by omega),
    Nat.add_sub_cancel_left, eq]

variable [DecidableEq β] {A : Advice α β}

/-- The original single-branch test: all nonempty prefixes cost at most
quadratic volume altogether. -/
def QuadraticOnChains (A : Advice α β) : Prop :=
  ∃ K : ℕ, ∀ w : Word α, volume ((chain w).image A) ≤ w.length ^ 2 * K

/-- Count *all* prefixes of the transformed prefixes, including the empty one. -/
def LinearOnChains (A : Advice α β) : Prop :=
  ∃ K : ℕ, ∀ w : Word α, (trie ((chain w).image A)).card ≤ (w.length+1) * K

theorem LinearOnChains.quadratic (h : LinearOnChains A) : QuadraticOnChains A := by
  obtain ⟨K, hK⟩ := h
  refine ⟨2*K, ?_⟩
  intro w
  calc
    volume ((chain w).image A) ≤ (trie ((chain w).image A)).card * w.length := by
      apply volume_le_trie
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      rw [advice_len]
      exact (mem_chain.mp hu).length_le
    _ ≤ (w.length+1) * K * w.length := Nat.mul_le_mul_right _ (hK w)
    _ ≤ w.length ^ 2 * (2*K) := by
      rw [mul_right_comm, ← Nat.mul_assoc, sq]
      exact Nat.mul_le_mul_right K (by nlinarith [Nat.le_mul_self w.length])

private def upperHalf (batch : Finset (Word β)) (n : ℕ) :=
  batch.filter fun v => n/2 < v.length

private theorem upperHalf_card {batch : Finset (Word β)} {n K : ℕ} (hn : 2 ≤ n)
    (budget : volume batch ≤ n^2 * K) :
    (trie (upperHalf batch n)).card ≤ n * (5*K) := by
  let m := (n/2+1)/2
  have hm : 0 < m := by unfold m; omega
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    (trie (upperHalf batch n)).card * m ≤ volume (upperHalf batch n) := by
      apply trie_le_volume
      intro w hw
      have := (Finset.mem_filter.mp hw).2
      unfold m
      omega
    _ ≤ n^2*K := (volume_mono (Finset.filter_subset _ batch)).trans budget
    _ ≤ n * (5*m) * K :=
      Nat.mul_le_mul_right K (by rw [sq]; exact Nat.mul_le_mul_left n (by unfold m; omega))
    _ = n * (5*K) * m := by ring

private theorem split_chain (A : Advice α β) (w : Word α) :
    trie ((chain w).image A) ⊆ trie ((chain (w.take (w.length/2))).image A) ∪
      trie (upperHalf ((chain w).image A) w.length) := by
  intro v hv
  obtain ⟨u, hu, sub⟩ := mem_trie.mp hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  rw [Finset.mem_union]
  by_cases short : x.length ≤ w.length / 2
  · apply Or.inl
    show v ∈ trie ((chain (w.take (w.length/2))).image A)
    have earlier := prefix_of_shorter (mem_chain.mp hx) _ short
    exact mem_trie.mpr ⟨A x, Finset.mem_image.mpr ⟨x, mem_chain.mpr earlier, rfl⟩, sub⟩
  · apply Or.inr
    show v ∈ trie (upperHalf ((chain w).image A) w.length)
    have late : A x ∈ upperHalf ((chain w).image A) w.length :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, by rw [advice_len]; omega⟩
    exact mem_trie.mpr ⟨A x, late, sub⟩

/-- Large endpoints pay for their prefixes at linearly many heights. Repeat
on the first half of the input; the resulting geometric sum is linear. -/
theorem QuadraticOnChains.linear (h : QuadraticOnChains A) : LinearOnChains A := by
  obtain ⟨K, hK⟩ := h
  refine ⟨10*K+2, ?_⟩
  intro w
  induction w using WellFounded.induction (measure (List.length (α := α))).wf with
  | h w ih =>
    by_cases small : w.length < 2
    · show (trie ((chain w).image A)).card ≤ _
      have short : ∀ v ∈ (chain w).image A, (chain v).card ≤ 2 := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        have := (mem_chain.mp hx).length_le
        exact (card_chain_le _).trans (by rw [advice_len]; omega)
      exact (Finset.card_biUnion_le_card_mul _ chain _ short).trans
        (Nat.mul_le_mul (Finset.card_image_le.trans (card_chain_le w)) (by omega))
    · show (trie ((chain w).image A)).card ≤ _
      have earlier := ih (w.take (w.length/2)) (by
        show (w.take (w.length/2)).length < w.length
        rw [List.length_take]
        omega)
      have late := upperHalf_card (by omega : 2 ≤ w.length) (hK w)
      apply (Finset.card_le_card (split_chain A w)).trans
      apply (Finset.card_union_le _ _).trans
      apply (Nat.add_le_add earlier late).trans
      rw [List.length_take, min_eq_left (by omega)]
      have half : 2*(w.length/2) ≤ w.length := by omega
      nlinarith only [half, Nat.mul_le_mul_right K half, Nat.zero_le w.length]

theorem quadratic_iff_linear (A : Advice α β) :
    QuadraticOnChains A ↔ LinearOnChains A :=
  ⟨QuadraticOnChains.linear, LinearOnChains.quadratic⟩

/-- A decoder with bounded batch distortion preserves the chain test,
even when the words it receives no longer form a chain. -/
theorem QuadraticOnChains.postcomp {γ : Type} [DecidableEq γ] {B : Advice β γ}
    (h : QuadraticOnChains A) (decoder : BoundedDistortion B) :
    QuadraticOnChains (A.compose B) := by
  obtain ⟨K, first⟩ := h
  obtain ⟨L, second⟩ := decoder
  refine ⟨K*L, fun w => ?_⟩
  calc
    volume ((chain w).image (A.compose B)) = volume (((chain w).image A).image B) := by
      rw [Finset.image_image]
      rfl
    _ ≤ volume ((chain w).image A) * L := second _
    _ ≤ w.length^2 * K * L := Nat.mul_le_mul_right L (first w)
    _ = _ := Nat.mul_assoc _ _ _

theorem BoundedDistortion.quadratic (h : BoundedDistortion A) : QuadraticOnChains A := by
  obtain ⟨K, hK⟩ := h
  refine ⟨2*K, ?_⟩
  intro w
  have sub : trie (chain w) ⊆ chain w := by
    intro u hu
    obtain ⟨v, hv, huv⟩ := mem_trie.mp hu
    exact mem_chain.mpr (huv.trans (mem_chain.mp hv))
  calc
    volume ((chain w).image A) ≤ volume (chain w) * K := hK _
    _ ≤ ((w.length+1) * w.length) * K := Nat.mul_le_mul_right _ <|
      (volume_le_trie _ _ fun _ hu => (mem_chain.mp hu).length_le).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans (card_chain_le _)))
    _ ≤ w.length ^ 2 * (2*K) := by
      rw [← Nat.mul_assoc, sq]
      exact Nat.mul_le_mul_right K (by nlinarith [Nat.le_mul_self w.length])

/-- At comparable lengths, bounded DAG distortion implies bounded expansion
of the actual prefix trees, with no reference to the target's state space. -/
theorem BoundedDistortion.trie_bound (h : BoundedDistortion A) :
    ∃ K : ℕ, ∀ (batch : Finset (Word α)) (m c : ℕ), 0 < m →
      (∀ w ∈ batch, 2*m ≤ w.length ∧ w.length ≤ c*m) →
      (trie (batch.image A)).card ≤ (trie batch).card * c * K := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, ?_⟩
  intro batch m c hm len
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    (trie (batch.image A)).card * m ≤ volume (batch.image A) := by
      apply trie_le_volume
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      rw [advice_len]
      exact (len w hw).1
    _ ≤ volume batch * K := hK _
    _ ≤ (trie batch).card * (c*m) * K :=
      Nat.mul_le_mul_right K (volume_le_trie _ _ fun w hw => (len w hw).2)
    _ = (trie batch).card * c * K * m := by ring

end CellularAutomata.UniformLocal
