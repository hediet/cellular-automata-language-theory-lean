import CellularAutomata.proofs.advice_theory.fractional.reader
import CellularAutomata.proofs.advice_theory.fractional.unaligned

/-!
# One ordinary fractional stage suffices

Forecast the first `|p|` letters on `p ++ s` for short suffixes `s`.
For a prefix job, guess the backward state of the mask on the right.
The whole job fits in a slightly larger fractional prefix of `p`, so
each guess is itself an ordinary pipeline. Products of these finite
families handle both parallel and sequential composition.
-/

namespace CellularAutomata.Fractional

open MarkedPrefix

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}

private theorem twoStage_bank (h : A.IsTwoStageAdvice) :
    ∃ (I : Type) (_ : Alphabet I) (B : I → Advice α Γ),
      (∀ i, CutPipeline false (B i)) ∧ ∀ p s, ∃ i, B i p = rel_repr A p s := by
  obtain ⟨T,rfl⟩ := h
  let U := fun i : T.M.Q => TwoStageAdvice.mk T.β T.C {T.M with q0 := i}
  refine ⟨T.M.Q,inferInstance,fun i => (U i).advice,fun _ => .two ⟨_,rfl⟩,fun p s => ?_⟩
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (two_stage_advice_in_possible T p s)
  exact ⟨i,eq⟩

private theorem enclose (b : Band) :
    ∃ (D : ℕ) (outer : Band), ∀ k t : ℕ, 0 < t → D*t ≤ k →
      2 ≤ outer.selector.lengths k ∧ b.selector.lengths (k+t) ≤ outer.selector.lengths k := by
  let r := 2*b.den
  let outer := RTCut.outer r
  let D := b.grid.start+outer.grid.start+r+2
  refine ⟨D,outer,fun k t pos short => ?_⟩
  have big : b.grid.start+outer.grid.start+r+2 ≤ k :=
    (Nat.le_mul_of_pos_right D pos).trans short
  have hr : 0 < r := by have := b.room;unfold r;omega
  have start : outer.grid.start ≤ k := by omega
  have top : b.den*b.selector.lengths (k+t) < b.upper*(k+t) :=
    (b.grid_contains (show b.grid.start ≤ k+t by omega)).2
  have gap : r*b.selector.lengths (k+t)+k ≤ r*k := by
    have price : r*t ≤ k := (Nat.mul_le_mul_right t (show r ≤ D by unfold D;omega)).trans short
    unfold r at *
    nlinarith only [top,price,Nat.mul_le_mul_right (k+t) (show b.upper+1 ≤ b.den from b.room)]
  have fits := Nat.le_of_mul_le_mul_left ((Nat.le_add_right ..).trans gap) hr
  constructor
  · exact RTCut.inside (D := r) (i := 1) start (by
      have := Nat.mul_le_mul_left r (show 2 ≤ k by omega)
      omega)
  · exact (RTCut.inside (D := r) start (by rw [Nat.succ_mul];omega)).le

private def PipelineCover (A : Advice α Γ) : Prop :=
  ∃ (D : ℕ) (I : Type) (_ : Alphabet I) (B : I → Advice α Γ),
    (∀ i, CutPipeline false (B i)) ∧ CoversNear A D B

private theorem job_cover (b : Band) {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    PipelineCover (prefixTransform b.selector.lengths F blank) := by
  let A := prefixTransform b.selector.lengths F blank
  let marker := b.grid.markerTwoStage α
  have control : (mask b.selector.lengths α).IsTwoStageAdvice :=
    maskTwoStage (fun _ => b.selector.lengths) marker.witness
      (fun w => congrArg (fun a : Advice α Bool => a w) marker.spec)
  obtain ⟨I,inst,B,code,hit⟩ := twoStage_bank control
  obtain ⟨D,outer,room⟩ := enclose b
  obtain ⟨G,⟨g⟩,spec⟩ := masked_prefix_take hF blank
  let work := prefixTransform outer.selector.lengths G blank
  refine ⟨D,Option I,inferInstance,fun i => i.elim A (fun j => (B j).retainInput.compose work),
    ?_,fun p s short => ?_⟩
  · rintro (_|i)
    · exact finiteStage_iff_rtCuts.mp ⟨1,.single (prefixLT b hF blank).singleStage⟩
    exact (code i).retain.comp
      (finiteStage_iff_rtCuts.mp ⟨1,.single (prefixLT outer g blank).singleStage⟩)
  by_cases empty : s = []
  · subst s
    exact ⟨none,(rel_repr_nil p).symm⟩
  obtain ⟨large,fit⟩ := room _ _ (List.length_pos_of_ne_nil empty) short
  obtain ⟨i,eq⟩ := hit p s
  refine ⟨some i,?_⟩
  change work (p ⨂ B i p) = _
  rw [eq]
  exact spec _ _ _ _ large (by rw [List.length_append];exact fit)

private theorem CutPipeline.cover (h : CutPipeline false A) : PipelineCover A := by
  induction h with
  | two h =>
    obtain ⟨I,inst,B,code,hit⟩ := twoStage_bank h
    exact ⟨0,I,inst,B,code,fun p s _ => hit p s⟩
  | job b h z => exact job_cover b h.toLtAdvice z
  | restart no => contradiction
  | @comp α β Γ _ _ _ A _ _ _ first next =>
    obtain ⟨a,I,fi,B,left,hit⟩ := first
    obtain ⟨b,J,fj,C,right,get⟩ := next
    refine ⟨max a b,I × J,inferInstance,fun ij => (B ij.1).compose (C ij.2),
      fun ij => (left ij.1).comp (right ij.2),fun p s short => ?_⟩
    obtain ⟨i,eq⟩ := hit p s ((Nat.mul_le_mul_right _ (le_max_left ..)).trans short)
    let t := (A (p ++ s)).drop p.length
    have join : B i p ++ t = A (p ++ s) := by rw [eq,rel_repr];exact List.take_append_drop ..
    have len : t.length = s.length := by simp [t]
    obtain ⟨j,ok⟩ := get (B i p) t (by
      rw [len,advice_len];exact (Nat.mul_le_mul_right _ (le_max_right ..)).trans short)
    rw [rel_repr,join,advice_len] at ok
    exact ⟨(i,j),ok⟩
  | zip _ _ first next =>
    obtain ⟨a,I,fi,B,left,hit⟩ := first
    obtain ⟨b,J,fj,C,right,get⟩ := next
    refine ⟨max a b,I × J,inferInstance,fun ij => (B ij.1).zip (C ij.2),
      fun ij => (left ij.1).zip (right ij.2),fun p s short => ?_⟩
    obtain ⟨i,eq⟩ := hit p s ((Nat.mul_le_mul_right _ (le_max_left ..)).trans short)
    obtain ⟨j,ok⟩ := get p s ((Nat.mul_le_mul_right _ (le_max_right ..)).trans short)
    exact ⟨(i,j),by simp only [Advice.zip_apply,eq,ok,rel_repr,List.zip_eq_zipWith,List.take_zipWith]⟩

theorem nearCover_of_finiteStage (h : A ∈ finiteStageAdvices α Γ) : HasNearCover A := by
  obtain ⟨D,I,inst,B,code,hit⟩ := (finiteStage_iff_rtCuts.mp h).cover
  have stages i := finiteStage_iff_rtCuts.mpr (code i)
  exact ⟨D,I,inst,B,fun i => finiteStage_subset_rtClosed (stages i),
    fun i => (restartable_iff_chunked.mp (.old (stages i))).lt,hit⟩

theorem singleStage_iff_graph_and_nearCover :
    A ∈ singleStageAdvices α Γ ↔ A.graph_language ∈ ℒ (CA_rt (α × Γ)) ∧ HasNearCover A := by
  refine ⟨fun h => ?_,fun ⟨graph,cover⟩ => cover.singleStage graph⟩
  have finite := singleStage_subset_finiteStage h
  exact ⟨A.graph_language_in_ca_rt (finiteStage_subset_rtClosed finite).some,
    nearCover_of_finiteStage finite⟩

/-- The band can change. Neither the number of jobs nor their individual
bands need to be fixed across presentations. -/
theorem singleStage_eq_finiteStage :
    singleStageAdvices α Γ = finiteStageAdvices α Γ := by
  refine Set.Subset.antisymm singleStage_subset_finiteStage fun A h => ?_
  exact (nearCover_of_finiteStage h).singleStage
    (A.graph_language_in_ca_rt (finiteStage_subset_rtClosed h).some)

end CellularAutomata.Fractional
