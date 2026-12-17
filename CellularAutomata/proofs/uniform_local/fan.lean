import CellularAutomata.proofs.uniform_local.geometry

/-!
# How far can many different continuations be read?

Use the same independent binary labels as in the unary interval test.
Branch on the labels down to the observation depth `r`, sharing this
whole tree. The cost of the input stem *before* `r` is now constant per
copy, however far into the word the experiment takes place.
-/

namespace CellularAutomata.UniformLocal

namespace LabelTree

def labels (m : ℕ) : Finset (Word Bool) :=
  (Finset.univ : Finset (Fin m → Bool)).image List.ofFn

theorem mem_labels {u : Word Bool} {m : ℕ} : u ∈ labels m ↔ u.length = m := by
  constructor
  · intro hu
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hu
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.mpr ⟨u.get, Finset.mem_univ _, List.ofFn_get _⟩

theorem labels_size (m : ℕ) : (labels m).card = 2^m := by
  rw [labels, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

def extend (n : ℕ) (u : Word Bool) := u ++ List.replicate (n-u.length) false

theorem extend_length {u : Word Bool} {m n : ℕ} (hu : u ∈ labels m) (le : m ≤ n) :
    (extend n u).length = n := by
  rw [extend, List.length_append, List.length_replicate, mem_labels.mp hu]
  omega

def forest (m n : ℕ) := (labels m).biUnion fun u => chain (extend n u)

/-- Share the complete binary tree down to `m`, then continue each leaf
with a single chain of zeros. -/
theorem forest_size {m n : ℕ} (le : m ≤ n) :
    (trie (forest m n)).card ≤ 2^m + 2^m*(n+1-m) := by
  let early := (Finset.range m).biUnion labels
  let late := labels m ×ˢ Finset.Icc m n
  have cover : trie (forest m n) ⊆ early ∪
      late.image (fun pair => (extend n pair.1).take pair.2) := by
    intro v hv
    obtain ⟨w, hw, vw⟩ := mem_trie.mp hv
    obtain ⟨u, hu, wu⟩ := Finset.mem_biUnion.mp hw
    have sub := vw.trans (mem_chain.mp wu)
    have size := sub.length_le
    rw [extend_length hu le] at size
    rw [Finset.mem_union]
    rcases lt_or_ge v.length m with short | long
    · exact Or.inl (Finset.mem_biUnion.mpr
        ⟨v.length, Finset.mem_range.mpr short, mem_labels.mpr rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨(u, v.length),
        Finset.mem_product.mpr ⟨hu, Finset.mem_Icc.mpr ⟨long, size⟩⟩,
        (List.prefix_iff_eq_take.mp sub).symm⟩)
  have small : early.card ≤ 2^m := by
    apply Finset.card_biUnion_le.trans
    simp only [labels_size, Nat.geomSum_eq (by decide : 2 ≤ 2) m, Nat.reduceSub, Nat.div_one]
    exact Nat.sub_le _ _
  apply (Finset.card_le_card cover).trans
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add small
    (Finset.card_image_le.trans (by simp [late, labels_size, Nat.card_Icc])))

end LabelTree

open LabelTree

variable {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}

/-- If `K+1` different output prefixes of length `r` can be forced by
changing just the last `n-k` input letters, the remaining `n-r` positions
are bounded linearly in `n-k`. No term proportional to `r` is required. -/
theorem StableExpansion.local_fan (h : StableExpansion A) :
    ∃ K : ℕ, ∀ {n k r : ℕ}, r ≤ n → ∀ f : Fin (K+1) → Word α,
      (∀ i, (f i).length = n) → (∀ i, (f i).take k = (f 0).take k) →
      Function.Injective (fun i => (A (f i)).take r) →
      n-r ≤ (K+1)*K*(n-k)+K := by
  let B := (A.lift (Prod.fst : α × Bool → α)).retainInput
  obtain ⟨K,bound⟩ := h (α × Bool) Prod.fst
  refine ⟨K,?_⟩
  intro n k r hr f len stem inj
  let pairs := (Finset.univ : Finset (Fin (K+1))) ×ˢ labels r
  let input := fun p : Fin (K+1) × Word Bool => f p.1 ⨂ extend n p.2
  let batch := pairs.image input
  have size : pairs.card = (K+1)*2^r := by simp [pairs,labels_size]
  have length (p) (hp : p ∈ pairs) : (input p).length = n := by
    simp [input,len,extend_length (Finset.mem_product.mp hp).2 hr]
  have cover : trie batch ⊆ (trie (forest r n)).image ((f 0).zip ·) ∪
      (pairs ×ˢ Finset.Ioc k n).image (fun z => (input z.1).take z.2) := by
    intro w hw
    obtain ⟨v,hv,pre⟩ := mem_trie.mp hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have hlen := pre.length_le.trans_eq (length p hp)
    rw [Finset.mem_union]
    by_cases early : w.length ≤ k
    · have hu := (Finset.mem_product.mp hp).2
      have shared : (f p.1).take w.length = (f 0).take w.length := by
        simpa only [List.take_take,min_eq_left early] using congrArg (List.take w.length) (stem p.1)
      have label : (extend n p.2).take w.length ∈ forest r n :=
        Finset.mem_biUnion.mpr ⟨_,hu,mem_chain.mpr (List.take_prefix _ _)⟩
      refine Or.inl (Finset.mem_image.mpr ⟨_,subset_trie _ label,?_⟩)
      have eq : (input p).take w.length = ((f 0) ⨂ extend n p.2).take w.length := by
        simp only [input,List.zip_eq_zipWith,List.take_zipWith,shared]
      apply Eq.trans _ (eq.symm.trans (List.prefix_iff_eq_take.mp pre).symm)
      apply List.ext_getElem (by simp [len,extend_length hu hr,hlen])
      intro i _ _
      simp
    · exact Or.inr (Finset.mem_image.mpr ⟨(p,w.length),
        Finset.mem_product.mpr ⟨hp,Finset.mem_Ioc.mpr ⟨by omega,hlen⟩⟩,
        (List.prefix_iff_eq_take.mp pre).symm⟩)
  have cost : (trie batch).card ≤ 2^r + 2^r*(n+1-r) + (K+1)*2^r*(n-k) :=
    (Finset.card_le_card cover).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add (Finset.card_image_le.trans (forest_size hr))
        (Finset.card_image_le.trans (by rw [Finset.card_product,size,Nat.card_Ioc]))
  let observe := fun p => (B (input p)).take r
  let decode := fun w : Word ((α × Bool) × β) => (w.map Prod.snd,w.map (Prod.snd ∘ Prod.fst))
  have read (p) (hp : p ∈ pairs) : decode (observe p) = ((A (f p.1)).take r,p.2) := by
    have hu := (Finset.mem_product.mp hp).2
    have lengths : (f p.1).length = (extend n p.2).length :=
      (len _).trans (extend_length hu hr).symm
    simp only [decode,observe,B,List.map_take,Advice.retainInput_snd,
      ← List.map_map,Advice.retainInput_fst,Advice.lift,input,
      List.map_fst_zip lengths.le,List.map_snd_zip lengths.ge]
    rw [extend,List.take_left' (mem_labels.mp hu)]
  have distinct : Set.InjOn observe ↑pairs := by
    intro p hp q hq eq
    have same := (read p hp).symm.trans ((congrArg decode eq).trans (read q hq))
    exact Prod.ext (inj (Prod.mk.inj same).1) (Prod.mk.inj same).2
  have spread := spread_le_trie (batch.image B) r (n-r) fun w hw => by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    rw [advice_len,length p hp]; omega
  rw [Finset.image_image,show batch = pairs.image input from rfl,Finset.image_image] at spread
  change (pairs.image observe).card * (n-r+1) ≤ (trie (batch.image B)).card at spread
  rw [Finset.card_image_of_injOn distinct,size] at spread
  have total := spread.trans ((bound batch).trans (Nat.mul_le_mul_right K cost))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
  rw [show n+1-r = n-r+1 by omega] at total
  nlinarith only [total,Nat.zero_le (2^r)]

end CellularAutomata.UniformLocal
