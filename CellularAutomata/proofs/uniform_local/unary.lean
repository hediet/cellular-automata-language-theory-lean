import CellularAutomata.proofs.uniform_local.geometry

/-!
# The exact lifted volume test for unary advice

Without input labels every batch lies on a single path. With labels, count
the advice prefixes at depths `m..n` separately for **every** interval.
A binary label on each input position already detects all violations.
-/

namespace CellularAutomata.UniformLocal

variable {β σ : Type} [Alphabet β] {A : Advice Unit β}

private theorem unary_prefix {u w : Word Unit} (le : u.length ≤ w.length) : u <+: w := by
  rw [List.prefix_iff_eq_take]
  exact List.ext_getElem (by rw [List.length_take_of_le le]) fun _ _ _ => Subsingleton.elim ..

/-- With one input letter, the entire prefix tree is the chain of a longest word. -/
theorem unary_distortion_iff_quadratic (A : Advice Unit β) :
    BoundedDistortion A ↔ QuadraticOnChains A := by
  refine ⟨BoundedDistortion.quadratic, fun h => ?_⟩
  obtain ⟨K, bound⟩ := h.linear
  apply LinearOnBatches.distortion
  refine ⟨K, fun batch => ?_⟩
  rcases batch.eq_empty_or_nonempty with empty | nonempty
  · show (trie (batch.image A)).card ≤ _
    simp [empty, trie]
  · obtain ⟨w, hw, longest⟩ := Finset.exists_max_image batch List.length nonempty
    have sub : batch ⊆ chain w := fun v hv => mem_chain.mpr (unary_prefix (longest v hv))
    have depth : w.length+1 ≤ (trie batch).card := by
      rw [← Finset.card_range (w.length+1)]
      apply Finset.card_le_card_of_injOn (fun i => w.take i)
      · exact fun i _ => mem_trie.mpr ⟨w, hw, List.take_prefix i w⟩
      · intro i hi j hj eq
        rw [List.take_eq_take_iff, min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
          min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at eq
        exact eq
    exact (Finset.card_le_card (trie_mono (Finset.image_mono A.f sub))).trans
      ((bound w).trans (Nat.mul_le_mul_right K depth))

/-- All prefixes of length at least `m` of outputs on lengths up to `n`. -/
def interval (A : Advice Unit β) (m n : ℕ) :=
  (trie ((chain (List.replicate n ())).image A)).filter fun y => m ≤ y.length

def LinearOnIntervals (A : Advice Unit β) : Prop :=
  ∃ K : ℕ, ∀ m n, (interval A m n).card ≤ (n+1-m)*K

theorem mem_interval {y : Word β} {m n : ℕ} :
    y ∈ interval A m n ↔ m ≤ y.length ∧ ∃ j ≤ n, y <+: A (List.replicate j ()) := by
  rw [interval, Finset.mem_filter, and_comm, mem_trie]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v, hv, pre⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨w.length, by simpa using (mem_chain.mp hw).length_le, ?_⟩
    rwa [← List.eq_replicate_of_mem (l := w) (a := ()) (fun _ _ => Subsingleton.elim ..)]
  · rintro ⟨j, hj, pre⟩
    exact ⟨_, Finset.mem_image.mpr ⟨_, mem_chain.mpr (unary_prefix (by simpa using hj :
      (List.replicate j ()).length ≤ (List.replicate n ()).length)), rfl⟩, pre⟩

private theorem interval_length {y : Word β} {m n : ℕ} (hy : y ∈ interval A m n) :
    m ≤ y.length ∧ y.length ≤ n := by
  obtain ⟨lower, j, hj, pre⟩ := mem_interval.mp hy
  exact ⟨lower, le_trans (by simpa using pre.length_le : y.length ≤ j) hj⟩

private def labelled (w : Word σ) (y : Word β) := (w.take y.length).zip y

omit [Alphabet β] in
private theorem unary_lift [Alphabet σ] (A : Advice Unit β) (π : σ → Unit) (w : Word σ) :
    A.lift π w = A (List.replicate w.length ()) := by
  have eq : π = fun _ => () := by funext x; exact Subsingleton.elim ..
  simp [Advice.lift, eq, List.map_const']

private theorem labelled_mem [Alphabet σ] (π : σ → Unit) (w : Word σ)
    {y : Word β} {m : ℕ} (hy : y ∈ interval A m w.length) :
    labelled w y ∈ trie ((chain w).image (A.lift π).retainInput) := by
  obtain ⟨_, j, hj, pre⟩ := mem_interval.mp hy
  have size : y.length ≤ j := by simpa using pre.length_le
  refine mem_trie.mpr ⟨_, Finset.mem_image.mpr
    ⟨w.take j, mem_chain.mpr (List.take_prefix _ _), rfl⟩, ?_⟩
  rw [Advice.retainInput_apply, unary_lift, List.length_take_of_le hj]
  have sub := List.take_prefix y.length ((w.take j).zip (A (List.replicate j ())))
  rwa [List.zip_eq_zipWith, List.take_zipWith, List.take_take, min_eq_left size,
    ← List.prefix_iff_eq_take.mp pre, ← List.zip_eq_zipWith, ← List.zip_eq_zipWith] at sub

section Necessity

private def labels (m : ℕ) : Finset (Word Bool) :=
  (Finset.univ : Finset (Fin m → Bool)).image List.ofFn

private theorem mem_labels {u : Word Bool} {m : ℕ} : u ∈ labels m ↔ u.length = m := by
  constructor
  · intro hu
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hu
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.mpr ⟨u.get, Finset.mem_univ _, List.ofFn_get _⟩

private theorem labels_size (m : ℕ) : (labels m).card = 2^m := by
  rw [labels, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

private def extend (n : ℕ) (u : Word Bool) := u ++ List.replicate (n-u.length) false

private theorem extend_length {u : Word Bool} {m n : ℕ} (hu : u ∈ labels m) (le : m ≤ n) :
    (extend n u).length = n := by
  rw [extend, List.length_append, List.length_replicate, mem_labels.mp hu]
  omega

private def forest (m n : ℕ) := (labels m).biUnion fun u => chain (extend n u)

/-- Share the complete binary tree down to `m`, then continue each leaf
with a single chain of zeros. -/
private theorem forest_size {m n : ℕ} (le : m ≤ n) :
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

private theorem forest_lower (A : Advice Unit β) {m n : ℕ} (le : m ≤ n) :
    2^m * (interval A m n).card ≤
      (trie ((forest m n).image (A.lift (fun _ : Bool => ())).retainInput)).card := by
  let attach := fun pair : Word Bool × Word β => labelled (extend n pair.1) pair.2
  let read := fun v : Word (Bool × β) => ((v.map Prod.fst).take m, v.map Prod.snd)
  have inverse (pair) (hp : pair ∈ labels m ×ˢ interval A m n) : read (attach pair) = pair := by
    obtain ⟨u, y⟩ := pair
    obtain ⟨hu, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨lower, upper⟩ := interval_length hy
    have len : ((extend n u).take y.length).length = y.length :=
      List.length_take_of_le (by rw [extend_length hu le]; exact upper)
    simp only [read, attach, labelled]
    rw [List.map_fst_zip len.le, List.map_snd_zip len.ge, List.take_take, min_eq_left lower,
      extend, List.take_append_of_le_length (mem_labels.mp hu).ge,
      List.take_of_length_le (mem_labels.mp hu).le]
  rw [← labels_size m, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn attach
  · rintro ⟨u, y⟩ hp
    obtain ⟨hu, hy⟩ := Finset.mem_product.mp hp
    have sub : chain (extend n u) ⊆ forest m n :=
      fun _ h => Finset.mem_biUnion.mpr ⟨u, hu, h⟩
    exact trie_mono (Finset.image_mono _ sub)
      (labelled_mem _ _ (m := m) (by rw [extend_length hu le]; exact hy))
  · intro a ha b hb eq
    exact (inverse a ha).symm.trans ((congrArg read eq).trans (inverse b hb))

/-- Retaining just a Boolean label suffices to force every interval bound. -/
theorem LinearOnBatches.intervals
    (h : LinearOnBatches (A.lift (fun _ : Bool => ())).retainInput) : LinearOnIntervals A := by
  obtain ⟨K, bound⟩ := h
  refine ⟨2*K, fun m n => ?_⟩
  by_cases le : m ≤ n
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
    calc
      2^m * (interval A m n).card ≤ _ := forest_lower A le
      _ ≤ _ := bound (forest m n)
      _ ≤ (2^m + 2^m*(n+1-m))*K := Nat.mul_le_mul_right K (forest_size le)
      _ ≤ (2^m*(n+1-m) + 2^m*(n+1-m))*K := Nat.mul_le_mul_right K
        (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _)
      _ = _ := by ring
  · have empty : interval A m n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun _ hy => by have := interval_length hy; omega)
    simp [empty]

end Necessity

section Sufficiency

variable [Alphabet σ]

private def choices (A : Advice Unit β) (w : Word σ) :=
  (interval A 0 w.length).image (labelled w)

private theorem labelled_cover (A : Advice Unit β) (π : σ → Unit) (batch : Finset (Word σ)) :
    trie (batch.image (A.lift π).retainInput) ⊆ batch.biUnion (choices A) := by
  intro u hu
  obtain ⟨v, hv, pre⟩ := mem_trie.mp hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  have len : u.length ≤ w.length := by simpa using pre.length_le
  rw [Advice.retainInput_apply, unary_lift] at pre
  let y := (A (List.replicate w.length ())).take u.length
  have size : y.length = u.length := List.length_take_of_le (by simpa using len)
  refine Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨y,
    mem_interval.mpr ⟨Nat.zero_le _, w.length, le_rfl, List.take_prefix _ _⟩, ?_⟩⟩
  rw [labelled, size, List.zip_eq_zipWith]
  simpa only [List.zip_eq_zipWith, List.take_zipWith] using (List.prefix_iff_eq_take.mp pre).symm

/-- If one prefix is new then all longer prefixes are new. -/
private theorem fresh_depth {batch : Finset (Word σ)} {w : Word σ} {j : ℕ}
    (fresh : w.take j ∉ trie batch) :
    w.length+1-(chain w \ trie batch).card ≤ j := by
  have cost : (Finset.Icc j w.length).card ≤ (chain w \ trie batch).card := by
    apply Finset.card_le_card_of_injOn (fun i => w.take i)
    · intro i hi
      refine Finset.mem_sdiff.mpr ⟨mem_chain.mpr (List.take_prefix _ _), ?_⟩
      intro old
      obtain ⟨v, hv, sub⟩ := mem_trie.mp old
      exact fresh (mem_trie.mpr ⟨v, hv, (List.take_prefix_take_left
        (Finset.mem_Icc.mp hi).1).trans sub⟩)
    · intro i hi k hk eq
      rw [List.take_eq_take_iff, min_eq_left (Finset.mem_Icc.mp hi).2,
        min_eq_left (Finset.mem_Icc.mp hk).2] at eq
      exact eq
  rw [Nat.card_Icc] at cost
  omega

private theorem fresh_choices {K : ℕ} (bound : ∀ m n, (interval A m n).card ≤ (n+1-m)*K)
    (w : Word σ) (batch : Finset (Word σ)) (long : ∀ v ∈ batch, w.length ≤ v.length) :
    (choices A w \ batch.biUnion (choices A)).card ≤ (chain w \ trie batch).card*K := by
  let start := w.length+1-(chain w \ trie batch).card
  have cover : choices A w \ batch.biUnion (choices A) ⊆
      (interval A start w.length).image (labelled w) := by
    intro u hu
    obtain ⟨possible, fresh⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp possible
    obtain ⟨_, j, hj, sub⟩ := mem_interval.mp hy
    refine Finset.mem_image.mpr ⟨y, mem_interval.mpr ⟨fresh_depth ?_, j, hj, sub⟩, rfl⟩
    intro shared
    obtain ⟨v, hv, pre⟩ := mem_trie.mp shared
    have same := List.prefix_iff_eq_take.mp pre
    rw [List.length_take_of_le (interval_length hy).2] at same
    apply fresh
    refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨y,
      mem_interval.mpr ⟨Nat.zero_le _, j, hj.trans (long v hv), sub⟩, ?_⟩⟩
    simp only [labelled, same]
  exact (Finset.card_le_card cover).trans <| Finset.card_image_le.trans <|
    (bound start w.length).trans (Nat.mul_le_mul_right K (by unfold start; omega))

/-- Insert words longest first. A shared input prefix already has a longer
extension paying for every possible shorter output there. -/
theorem LinearOnIntervals.stable (h : LinearOnIntervals A) : StableExpansion A := by
  intro σ _ π
  obtain ⟨K, bound⟩ := h
  refine ⟨K, fun batch => ?_⟩
  apply (Finset.card_le_card (labelled_cover A π batch)).trans
  refine Finset.induction_on_min_value (List.length (α := σ)) batch ?_ ?_
  · simp
  · intro w batch _ long ih
    rw [Finset.biUnion_insert, trie_insert, ← Finset.card_sdiff_add_card,
      ← Finset.card_sdiff_add_card (chain w), Nat.add_mul]
    exact Nat.add_le_add (fresh_choices bound w batch long) ih

end Sufficiency

theorem stable_iff_intervals (A : Advice Unit β) : StableExpansion A ↔ LinearOnIntervals A :=
  ⟨fun h => (h Bool (fun _ => ())).intervals, LinearOnIntervals.stable⟩

end CellularAutomata.UniformLocal
