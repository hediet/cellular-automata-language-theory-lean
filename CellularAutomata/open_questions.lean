import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Basic
import Mathlib.Computability.Language
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Fintype.Prod
import CellularAutomata.defs
import CellularAutomata.proofs.advice_theory.chunks.binary_narrow
import CellularAutomata.proofs.advice_theory.chunks.effective_links
import CellularAutomata.proofs.advice_theory.chunks.factor
import CellularAutomata.proofs.advice_theory.chunks.indexed.voting
import CellularAutomata.proofs.advice_theory.chunks.near
import CellularAutomata.proofs.advice_theory.chunks.pair_reader
import CellularAutomata.proofs.advice_theory.chunks.two
import CellularAutomata.proofs.advice_theory.finite_future_variation_iff_free_disclosure
import CellularAutomata.proofs.advice_theory.fractional.collapse
import CellularAutomata.proofs.advice_theory.fractional.log_marker
import CellularAutomata.proofs.advice_theory.fractional.strict
import CellularAutomata.proofs.advice_theory.fuel.diagonal
import CellularAutomata.proofs.advice_theory.fuel.lengths
import CellularAutomata.proofs.uniform_local.pipelines

namespace CellularAutomata

/-- A named open proposition. `conjectured : Conjecture P` records the
question, but supplies no term of `P` and introduces no axiom. -/
inductive Conjecture (statement : Prop) : Type where
  | conjectured

abbrev Conjecture.statement {P : Prop} (_ : Conjecture P) : Prop := P

namespace Fractional
open Conjecture (conjectured)

/-- Can one band (chosen per presentation) and one backward scan suffice? -/
def singleStageMaximality (α Γ : Type) [Alphabet α] [Alphabet Γ] :
    Conjecture (singleStageAdvices α Γ = Advice.rtClosedAdvices α Γ) := conjectured

/-- Allow bands to differ between stages. `singleStage_eq_finiteStage`
shows that even this freedom does not enlarge the class. -/
def finiteStageMaximality (α Γ : Type) [Alphabet α] [Alphabet Γ] :
    Conjecture (finiteStageAdvices α Γ = Advice.rtClosedAdvices α Γ) := conjectured

private theorem single_of_subsingleton {α Γ : Type} [Alphabet α] [Alphabet Γ]
    (h : Subsingleton Γ) : Advice.rtClosedAdvices α Γ ⊆ singleStageAdvices α Γ := by
  intro A _
  let M := FiniteStateTransducer.M_map (fun _ : α => (default : Γ))
  have eq : A = M.advice := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro i _ _
    exact h.elim _ _
  rw [eq]
  exact ⟨_,scan_singleStageAt ⟨1,2,4,by decide,by decide⟩ M⟩

/-- Even on a unary input alphabet the only positive case is the
degenerate output alphabet. The counterexample depends on length alone. -/
theorem finiteStageMaximality_iff (α Γ : Type) [Alphabet α] [Alphabet Γ] :
    (finiteStageMaximality α Γ).statement ↔ Subsingleton Γ := by
  change finiteStageAdvices α Γ = Advice.rtClosedAdvices α Γ ↔ _
  constructor
  · intro eq
    refine ⟨fun a b => ?_⟩
    by_contra ne
    obtain ⟨A,stage,_,out⟩ := Fuel.length_strict α (Γ := Γ)
      (Fintype.one_lt_card_iff.mpr ⟨a,b,ne⟩)
    apply out
    rw [eq]
    exact ⟨stage.uniform.toRtClosed⟩
  · exact fun h => Set.Subset.antisymm finiteStage_subset_rtClosed
      ((single_of_subsingleton h).trans singleStage_subset_finiteStage)

/-- Iteration collapses, so both maximality questions have the same answer. -/
theorem singleStageMaximality_iff (α Γ : Type) [Alphabet α] [Alphabet Γ] :
    (singleStageMaximality α Γ).statement ↔ Subsingleton Γ := by
  change singleStageAdvices α Γ = Advice.rtClosedAdvices α Γ ↔ _
  rw [singleStage_eq_finiteStage]
  exact finiteStageMaximality_iff α Γ

theorem finiteStageMaximality_refuted : ¬(finiteStageMaximality Bool Bool).statement :=
  finiteStage_ssubset_rtClosed.ne

theorem singleStageMaximality_refuted : ¬(singleStageMaximality Bool Bool).statement :=
  singleStage_ssubset_rtClosed.ne

end Fractional

open Conjecture (conjectured)
variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

/-!
## Refutations of the two-stage conjectures

The same example works on every finite inhabited input alphabet, including
`Unit`. It marks the one-based position `⌊log₂ n⌋`. The divider gives the
spatial LT witness; the canonical fractional cut gives the opaque compiler.
The obstruction to two stages is unbounded future variation.
-/

private theorem log_uniform : (Advice.log_marker α).IsUniformlyLocallySimulatable :=
  (Fractional.logMarker_singleStage α).simulatable

theorem open_question_1_refuted :
    ¬∀ A : Advice α Bool, Nonempty A.weak_rt_closed → Nonempty A.is_two_stage_advice := by
  intro claim
  obtain ⟨presentation⟩ := claim (Advice.log_marker α) ⟨log_uniform.toNatural.weak_rt_closed⟩
  exact Advice.log_marker_not_two_stage.false presentation

theorem open_question_1a_refuted :
    ¬∀ A : Advice α Bool, Nonempty A.weak_rt_closed → A.finite_future_variation :=
  fun claim => Advice.log_marker_not_finite_future_variation
    (claim (Advice.log_marker α) ⟨log_uniform.toNatural.weak_rt_closed⟩)

theorem conjecture_U_refuted :
    ¬∀ A : Advice α Bool, Nonempty A.NaturalWeakRtClosed → Nonempty A.is_two_stage_advice := by
  intro claim
  obtain ⟨presentation⟩ := claim (Advice.log_marker α) ⟨log_uniform.toNatural⟩
  exact Advice.log_marker_not_two_stage.false presentation

theorem rt_closed_and_lt_advice_implies_two_stage_refuted :
    ¬∀ A : Advice α Bool, Nonempty A.rt_closed → Nonempty A.IsLtAdvice →
      Nonempty A.is_two_stage_advice := by
  intro claim
  obtain ⟨presentation⟩ := claim (Advice.log_marker α) ⟨log_uniform.toRtClosed⟩
    ⟨Fractional.LogCounter.logLinear α⟩
  exact Advice.log_marker_not_two_stage.false presentation

/-!
## Refutation at finite future variation

The universal marker is uniformly simulatable and has at most two
reachable outputs on each prefix. No finite disclosure has a computable
probe, not just the canonical counterfactual table.
-/

def open_question_1b_upgrade_free_probe_to_rt (A : Advice α Γ) :
    Conjecture (Nonempty A.weak_rt_closed → A.finite_future_variation →
      Nonempty A.finite_rt_disclosure) := conjectured

theorem open_question_1b_refuted :
    ¬∀ A : Advice Bool Bool, (open_question_1b_upgrade_free_probe_to_rt A).statement := by
  intro claim
  obtain ⟨A,h,_,_,uniform,_,_,no⟩ :=
    Fuel.universal_advice ⟨1,2,4,by decide,by decide⟩
  exact no (claim A ⟨uniform.toNatural.weak_rt_closed⟩ h.finite)

/-! ## Remaining questions -/

/-- Naturality with a prescribed state-space recipe, not just preservation
of homomorphisms. The latter holds even for choice-based witnesses. -/
def open_question_1_uniformize (A : Advice α Γ) :
    Conjecture (Nonempty A.weak_rt_closed → Nonempty A.NaturalWeakRtClosed) := conjectured

/-- The reverse inclusion is proved. Even just this direction for unary
Boolean advice would refute simultaneous RT = LT on all finite alphabets. -/
def opaqueUniformization (α Γ : Type) [Alphabet α] [Alphabet Γ] :
    Conjecture (Advice.rtClosedAdvices α Γ ⊆
      Advice.uniformlyLocallySimulatableAdvices α Γ) := conjectured

def lt_eq_rt (α : Type) [Alphabet α] :
    Conjecture (ℒ (CA_rt α) = ℒ (CA_lt α)) := conjectured

def open_question_rt_closed_implies_lt_advice (A : Advice α Γ) :
    Conjecture (Nonempty A.rt_closed → Nonempty A.IsLtAdvice) := conjectured

/-! ## Do plain prefix menus suffice?

The forward implication is `Advice.IsChunked.closed_and_menu`. In the reverse
direction the menu is purely combinatorial: no tests or links are supplied.
The resulting chunk width need not equal the proposed slope plus one.
For independent interval tests, `Intervals.Schedule.marked_converse_iff`
reduces this question exactly to the boundary flags when there is slack.
-/

def chunkedPrefixMenu : Conjecture
    (∀ (α Γ : Type) [Alphabet α] [Alphabet Γ] (A : Advice α Γ),
      A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c) := conjectured

theorem chunkedPrefixMenu_iff_binary :
    chunkedPrefixMenu.statement ↔
    ∀ A : Advice Bool Bool, A.rt_closed → ∀ K c, A.HasPrefixMenu K c → A.IsChunked :=
  Advice.chunked_menu_iff_binary

/-- It suffices to replace one unrestricted comparison of marked positions
by an RT comparison, possibly changing both the partition and the width. -/
theorem chunkedPrefixMenu_iff_pair_upgrade :
    chunkedPrefixMenu.statement ↔
    ∀ A : Advice Bool Bool, A.rt_closed → A.HasPairMenu Set.univ →
      A.HasPairMenu (ℒ (CA_rt (PairMenu.Marked Bool))) := by
  rw [chunkedPrefixMenu_iff_binary]
  constructor
  · intro h A cl pairs
    obtain ⟨K,c,menu⟩ := Advice.prefixMenu_iff_pairMenu.mpr pairs
    exact (Advice.chunked_iff_closed_and_pairMenu.mp (h A cl K c menu)).2
  · intro h A cl K c menu
    exact Advice.chunked_iff_closed_and_pairMenu.mpr
      ⟨⟨cl⟩,h A cl (Advice.prefixMenu_iff_pairMenu.mp ⟨K,c,menu⟩)⟩

/-- The question is about the existence of *some* real-time family.
It need not use the same entries, tests, or slope as the effective one. -/
theorem chunkedPrefixMenu_iff_edit_upgrade :
    chunkedPrefixMenu.statement ↔
    ∀ A : Advice Bool Bool, A.rt_closed → A.HasMenuIn (Advice.primitiveTests Bool) →
      A.HasMenuIn (ℒ (CA_rt Bool)) := by
  rw [chunkedPrefixMenu_iff_binary]
  constructor
  · intro h A cl edits
    obtain ⟨K,c,menu⟩ := (Advice.prefixMenu_iff_primitiveEdits cl).mpr edits
    exact (h A cl K c menu).menuIn_rt
  · intro h A cl K c menu
    exact Advice.chunked_iff_closed_and_menuIn_rt.mpr
      ⟨⟨cl⟩,h A cl ((Advice.prefixMenu_iff_primitiveEdits cl).mp ⟨K,c,menu⟩)⟩

/-- The split into bounded pieces may change. Only short continuations
need exact forecasts of the labels of these pieces. -/
theorem chunkedPrefixMenu_iff_near_upgrade :
    chunkedPrefixMenu.statement ↔
    ∀ A : Advice Bool Bool, A.rt_closed →
      (∃ (X : Type) (_ : Alphabet X) (B : Advice Bool X), A.IsExpansionOf B ∧ Fractional.Near B) →
      ∃ (X : Type) (_ : Alphabet X) (B : Advice Bool X),
        A.IsExpansionOf B ∧ Fractional.HasNearCover B := by
  rw [chunkedPrefixMenu_iff_binary]
  constructor
  · intro h A cl split
    obtain ⟨K,c,m⟩ := Advice.prefixMenu_iff_near_expansion.mpr split
    exact (h A cl K c m).near_expansion
  · intro h A cl K c m
    exact Advice.chunked_iff_closed_and_near_expansion.mpr
      ⟨⟨cl⟩,h A cl (Advice.prefixMenu_iff_near_expansion.mp ⟨K,c,m⟩)⟩

/-- A second factorization: spatial production, followed by recovery
only for binary advice already equipped with a spatial producer. -/
theorem chunkedPrefixMenu_iff_spatial_and_recovery :
    chunkedPrefixMenu.statement ↔
    (∀ (α Γ : Type) [Alphabet α] [Alphabet Γ] (A : Advice α Γ),
      (open_question_rt_closed_implies_lt_advice A).statement) ∧
    (∀ B : Advice Bool Bool, B.rt_closed → Nonempty B.IsLtAdvice →
      ∀ K c, B.HasPrefixMenu K c → B.IsChunked) := by
  refine Advice.chunked_menu_iff_spatial_and_recovery.trans
    (and_congr (Advice.rt_closed_implies_lt_iff_binary_two.symm.trans ?_) Iff.rfl)
  exact ⟨fun h _ _ _ _ A ⟨cl⟩ => h _ _ A cl,fun h _ _ _ _ A cl => h _ _ A ⟨cl⟩⟩

theorem chunkedPrefixMenu_implies_uniform (h : chunkedPrefixMenu.statement) (A : Advice α Γ) :
    (A.IsChunked ↔ A.IsUniformlyLocallySimulatable) ∧
    (A.IsUniformlyLocallySimulatable ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c) := by
  have eq := h α Γ A
  exact ⟨⟨Advice.IsChunked.uniform,fun u => eq.mpr u.closed_and_menu⟩,
    ⟨Advice.IsUniformlyLocallySimulatable.closed_and_menu,fun m => (eq.mpr m).uniform⟩⟩

/-- The first equivalence above holds unconditionally on unary inputs
and under binary collapse in general. The plain menu supplies no simulator. -/
theorem chunkedPrefixMenu_iff_uniform_of_collapse (collapse : (lt_eq_rt Bool).statement) :
    chunkedPrefixMenu.statement ↔
      ∀ (α Γ : Type) [Alphabet α] [Alphabet Γ] (A : Advice α Γ),
        A.IsUniformlyLocallySimulatable ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c :=
  ⟨fun h _ _ _ _ A => (chunkedPrefixMenu_implies_uniform h A).2,
    fun h α Γ _ _ A => (Advice.chunked_iff_uniform_of_collapse collapse A).trans (h α Γ A)⟩

/-- With the converse, binary collapse would suffice for existential
projection whenever the number of witnesses has a constant bound. -/
theorem chunkedPrefixMenu_bounded_images (h : chunkedPrefixMenu.statement)
    {K : ℕ} (pos : 0 < K) : RtBoundedImages K ↔ (lt_eq_rt Bool).statement :=
  boundedImages_iff_collapse_of_two (fun A cl => chunkedPrefixMenu_iff_binary.mp h A cl 2 0) pos

/-- Under collapse, the question is unchanged if we replace semantic
closure by the apparently weaker requirement of an RT graph test. -/
theorem chunkedPrefixMenu_iff_graph_of_collapse (collapse : (lt_eq_rt Bool).statement) :
    chunkedPrefixMenu.statement ↔
    ∀ (α Γ : Type) [Alphabet α] [Alphabet Γ] (A : Advice α Γ),
      A.IsChunked ↔ A.graph_language ∈ ℒ (CA_rt (α × Γ)) ∧ ∃ K c, A.HasPrefixMenu K c := by
  constructor
  · intro h α Γ _ _ A
    have unique := (chunkedPrefixMenu_bounded_images h Nat.zero_lt_one).mpr collapse
    exact (h α Γ A).trans (and_congr
      ⟨fun ⟨cl⟩ => A.graph_language_in_ca_rt cl,unique.closed_of_graph⟩ Iff.rfl)
  intro h α Γ _ _ A
  exact ⟨Advice.IsChunked.closed_and_menu,fun ⟨⟨cl⟩,menu⟩ =>
    (h α Γ A).mpr ⟨A.graph_language_in_ca_rt cl,menu⟩⟩

/-- The pure language condition is equivalent to the **conjunction**.
It is not known to follow from either conjunct alone. -/
theorem chunkedPrefixMenu_and_collapse_iff_listCover :
    chunkedPrefixMenu.statement ∧ (lt_eq_rt Bool).statement ↔ RtListCover 1 :=
  ⟨fun ⟨h,collapse⟩ => listCover_iff_collapse_and_two.mpr
    ⟨collapse,fun A cl => chunkedPrefixMenu_iff_binary.mp h A cl 2 0⟩,
    fun lists => ⟨fun _ _ _ _ _ => Advice.chunked_iff_closed_and_menu_of_listCover lists,
      lists.images.collapse Nat.zero_lt_one Bool⟩⟩

theorem chunkedPrefixMenu_iff_two_of_collapse (collapse : (lt_eq_rt Bool).statement) :
    chunkedPrefixMenu.statement ↔
      ∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu 2 0 → A.IsChunked :=
  (and_iff_left collapse).symm.trans (chunkedPrefixMenu_and_collapse_iff_listCover.trans
    (listCover_iff_collapse_and_two.trans (and_iff_right collapse)))

/-- Even if the conjecture only supplied *some* width, under collapse
one can match each prescribed positive slope. -/
theorem chunkedPrefixMenu_iff_exact_of_collapse (collapse : (lt_eq_rt Bool).statement)
    {c : ℕ} (pos : 0 < c) :
    chunkedPrefixMenu.statement ↔
      ∀ (α Γ : Type) [Alphabet α] [Alphabet Γ] (A : Advice α Γ),
        A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ ∃ K, A.HasPrefixMenu K c := by
  constructor
  · intro h α Γ _ _ A
    exact Advice.chunkedAt_iff_closed_and_menu_of_listCover
      (chunkedPrefixMenu_and_collapse_iff_listCover.mp ⟨h,collapse⟩) pos
  exact fun h => (chunkedPrefixMenu_iff_two_of_collapse collapse).mpr fun A cl m =>
    ((h Bool Bool A).mpr ⟨⟨cl⟩,2,m.slack (Nat.zero_le c)⟩).chunked

open Chunks.BinaryGuard in
/-- Every guarded reader here already has width three. It is enough
to find width two at *some* spacing, not necessarily the spacing that
gave the slope-one menu. No language-collapse premise is used. -/
theorem chunkedPrefixMenu_iff_guarded_narrowing :
    chunkedPrefixMenu.statement ↔
      ∀ A : Advice Bool Bool, A.rt_closed → (∃ r K, (advice r A).HasPrefixMenu K 1) →
        ∃ r, (advice r A).IsChunkedAt 1 := by
  rw [chunkedPrefixMenu_iff_binary]
  constructor
  · intro h A cl m
    obtain ⟨K,c,menu⟩ := (menu_iff A).mp m
    exact (narrow_iff (A.graph_language_in_ca_rt cl)).mpr (h A cl K c menu)
  intro h A cl K c m
  exact (narrow_iff (A.graph_language_in_ca_rt cl)).mp (h A cl ((menu_iff A).mpr ⟨K,c,m⟩))

theorem chunkedPrefixMenu_of_binary_narrowing
    (shrink : ∀ B : Advice Bool Bool, B.IsChunkedAt 2 → ∀ K, B.HasPrefixMenu K 1 →
      B.IsChunkedAt 1) : chunkedPrefixMenu.statement :=
  chunked_menu_of_binary_narrowing shrink

/-- Under collapse it suffices to handle one prediction besides blanks,
and the input to the narrowing step is already a binary chunk reader. -/
theorem chunkedPrefixMenu_iff_live_narrowing_of_collapse (collapse : (lt_eq_rt Bool).statement) :
    chunkedPrefixMenu.statement ↔
      ∀ B : Advice Bool Bool, B.IsChunkedAt 2 → B.HasLiveMenu false 1 → B.IsChunkedAt 1 :=
  (and_iff_left collapse).symm.trans (chunkedPrefixMenu_and_collapse_iff_listCover.trans
    (listCover_iff_collapse_and_narrowing.trans (and_iff_right collapse)))

/-- Conditional only: `RtSeparatesImages.collapse` shows that even this
separation hypothesis already implies RT = LT on every alphabet. -/
theorem chunkedPrefixMenu_of_separation (sep : RtSeparatesImages) :
    chunkedPrefixMenu.statement :=
  fun _ _ _ _ _ => Advice.chunked_iff_closed_and_menu_of_separation sep

theorem chunkedPrefixMenu_of_letter_images (proj : RtLetterImages) :
    chunkedPrefixMenu.statement :=
  chunkedPrefixMenu_of_separation proj.separates

/-- Without a collapse premise, the two-history part of the conjecture
splits into the live case and the isolated-marker case. -/
theorem chunkedPrefixMenu_two (h : chunkedPrefixMenu.statement) :
    (∀ A : Advice Bool Bool, A.rt_closed → A.HasLiveMenu false 0 → A.IsChunked) ∧
    (∀ M : Advice Bool Bool, M.rt_closed → M.OneSite → M.IsChunked) :=
  Advice.two_converse_iff_live_and_oneSite.mp fun A cl =>
    chunkedPrefixMenu_iff_binary.mp h A cl 2 0

theorem RtSeparatesImages.bounded (sep : RtSeparatesImages) (K : ℕ) : RtBoundedImages K :=
  (sep.listCover K).images

end CellularAutomata
