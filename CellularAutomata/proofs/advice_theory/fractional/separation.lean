import CellularAutomata.proofs.advice_theory.fractional.classes
import CellularAutomata.proofs.advice_theory.future_variation_closure

namespace CellularAutomata.Fractional

open MarkedPrefix RevNotFiniteFutureVariation

variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

/-- Even a band with lower ratio zero has unbounded canonical prefix lengths:
eventually each is a *positive* multiple of any prescribed power of two. -/
theorem exists_long_prefix (band : Band) (k : ℕ) :
    ∃ n, k ≤ band.selector.lengths n := by
  obtain ⟨n, aligned⟩ := band.grid.eventually_aligned k
  obtain ⟨positive, divides⟩ := aligned n le_rfl
  exact ⟨n, (Nat.lt_two_pow_self (n := k)).le.trans (Nat.le_of_dvd positive divides)⟩

omit [Alphabet Γ] in
/-- Keep `p` fixed and place `v.reverse` at the right edge of the selected
prefix. Prefix reversal exposes `v` over `p`, regardless of either padding. -/
theorem expose_word (l : BoundedSelector) (code : α → Γ) (blank : Γ)
    (p v : Word α) (hlen : v.length = p.length) {n : ℕ} (hroom : 2 * p.length ≤ l n) :
    ∃ tail, (p ++ tail).length = n ∧
      rel_repr (prefixTransform l ((Advice.rev α).map code) blank) p tail = v.map code := by
  let gap := List.replicate (l n - 2 * p.length) (default : α)
  let selected := (p ++ gap) ++ v.reverse
  let suffix := List.replicate (n - l n) (default : α)
  have size : selected.length = l n := by
    simp only [selected, gap, List.length_append, List.length_replicate, List.length_reverse, hlen]
    omega
  have total : (selected ++ suffix).length = n := by
    simp only [suffix, List.length_append, List.length_replicate, size]
    have := l.bound n
    omega
  refine ⟨gap ++ v.reverse ++ suffix, by simpa only [selected,List.append_assoc] using total, ?_⟩
  unfold rel_repr
  rw [show p ++ (gap ++ v.reverse ++ suffix) = selected ++ suffix by
    simp only [selected, List.append_assoc], prefixTransform_apply, total, List.take_left' size]
  change ((selected.reverse.map code ++ _).take p.length) = v.map code
  simp only [selected, List.reverse_append, List.reverse_reverse, List.map_append, List.append_assoc]
  exact List.take_left' (by simpa only [List.length_map] using hlen)

/-- A nonconstant output coding suffices. A putative variation bound `N`
is contradicted by `N+1` distinct outputs on the same prefix of length `N`. -/
private theorem coded_reversal_not_twoStage (band : Band) (code : α → Γ) (blank : Γ)
    (a b : α) (hne : code a ≠ code b) :
    prefixTransform band.selector.lengths ((Advice.rev α).map code) blank ∉
      Advice.twoStageAdvices α Γ := by
  classical
  rintro ⟨h⟩
  obtain ⟨N, bound⟩ := h.finite_future_variation
  let p := List.replicate N a
  let family := suffixFamily (code a) (code b) N
  let outputs := (Finset.range (N+1)).image family
  obtain ⟨n, hroom⟩ := exists_long_prefix band (2*N)
  have covers : (outputs : Set (Word Γ)) ⊆
      Set.univ.image (fun tail => rel_repr
        (prefixTransform band.selector.lengths ((Advice.rev α).map code) blank) p tail) := by
    intro value hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (show value ∈ outputs from hv)
    have size := suffixFamily_length a b (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    obtain ⟨tail, _, ht⟩ := expose_word band.selector.lengths code blank p (suffixFamily a b N k)
      (by simpa [p] using size) (n := n) (by simpa [p] using hroom)
    exact ⟨tail, Set.mem_univ _, by simpa [family, suffixFamily] using ht⟩
  have injective := (suffixFamily_injective (code a) (code b) hne N).mono
    (show (Finset.range (N+1) : Set ℕ) ⊆ Set.Iic N from
      fun _ hk => Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have count : outputs.card = N+1 := by
    rw [show outputs.card = (Finset.range (N+1)).card from Finset.card_image_of_injOn injective,
      Finset.card_range]
  have impossible := (Set.encard_mono covers).trans (bound p)
  rw [Set.encard_coe_eq_coe_finsetCard, count] at impossible
  exact Nat.not_succ_le_self N (ENat.coe_le_coe.mp impossible)

/-- The separator is itself a band-prefix LT advice. Strictness cannot be
claimed for arbitrary alphabets: a singleton output admits only one advice. -/
theorem prefixLT_not_subset_twoStage (band : Band)
    (hα : 2 ≤ Fintype.card α) (hΓ : 2 ≤ Fintype.card Γ) :
    ¬ prefixLTAdvices band α Γ ⊆ Advice.twoStageAdvices α Γ := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card α from hα)
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card Γ from hΓ)
  let code := fun c : α => if c = a then x else y
  have distinct : code a ≠ code b := by simpa [code, hab.symm] using hxy
  intro inclusion
  apply coded_reversal_not_twoStage band code x a b distinct
  apply inclusion
  have realTime : ((Advice.rev α).map code).IsRtAdvice := Advice.rev_is_rt_advice.map code
  exact ⟨(Advice.rev α).map code, x, ⟨realTime.toLtAdvice⟩, rfl⟩

theorem twoStage_ssubset_singleStageAt (band : Band)
    (hα : 2 ≤ Fintype.card α) (hΓ : 2 ≤ Fintype.card Γ) :
    Advice.twoStageAdvices α Γ ⊂ singleStageAdvicesAt band α Γ := by
  refine ⟨twoStage_subset_singleStageAt band, ?_⟩
  intro reverseInclusion
  exact prefixLT_not_subset_twoStage band hα hΓ ((prefixLT_subset_singleStageAt band).trans reverseInclusion)

theorem twoStage_ssubset_singleStage (hα : 2 ≤ Fintype.card α) (hΓ : 2 ≤ Fintype.card Γ) :
    Advice.twoStageAdvices α Γ ⊂ singleStageAdvices α Γ := by
  let band : Band := ⟨1, 2, 4, by decide, by decide⟩
  exact Set.ssubset_of_ssubset_of_subset (twoStage_ssubset_singleStageAt band hα hΓ)
    (singleStageAt_subset_singleStage band)

theorem twoStage_ssubset_finiteStage (hα : 2 ≤ Fintype.card α) (hΓ : 2 ≤ Fintype.card Γ) :
    Advice.twoStageAdvices α Γ ⊂ finiteStageAdvices α Γ :=
  Set.ssubset_of_ssubset_of_subset (twoStage_ssubset_singleStage hα hΓ) singleStage_subset_finiteStage

end CellularAutomata.Fractional
