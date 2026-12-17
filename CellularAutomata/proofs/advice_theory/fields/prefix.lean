import CellularAutomata.proofs.advice_theory.fields.restart
import CellularAutomata.proofs.advice_theory.fractional.unaligned
import CellularAutomata.proofs.advice_theory.intervals.closure
import CellularAutomata.proofs.advice_theory.rt_closed.with_left_neighbor

namespace CellularAutomata

open Intervals MarkedPrefix Fractional

variable {α Γ : Type} {F : Advice α Γ} {blank : Γ} {D K : ℕ}

theorem Intervals.Plan.append {v w : Word (Letter α)} {x y : Word Γ}
    (h : Plan D K F blank v x) (g : Plan D K F blank w y) (len : x.length = v.length) :
    Plan D K F blank (v ++ w) (x ++ y) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hv : i < v.length
  · rw [List.getElem?_append_left hv,List.getElem?_append_left (by omega : i < x.length)]
    rcases h i hv with skip|⟨l,u,s,lo,hup,fit,slack,out⟩
    · exact .inl skip
    right
    refine ⟨l,u,?_,lo,hup,by simp;omega,?_,out⟩
    · intro j hj hj'
      rw [List.getElem?_append_left (by omega : j < v.length),s j hj hj']
    · rw [List.length_append]
      exact slack.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  · rw [List.getElem?_append_right (by omega : v.length ≤ i),
      List.getElem?_append_right (by omega : x.length ≤ i),len]
    rcases g (i-v.length) (by omega) with skip|⟨l,u,s,lo,hup,fit,slack,out⟩
    · exact .inl skip
    right
    refine ⟨v.length+l,u,?_,by omega,by omega,by simp;omega,?_,?_⟩
    · intro j hj hj'
      rw [List.getElem?_append_right (by omega : v.length ≤ j),
        s (j-v.length) (by omega) (by omega)]
      simp only [Nat.sub_sub,show j-v.length = l ↔ j = v.length+l by omega,
        show j-v.length+1 = l+u.length ↔ j+1 = v.length+l+u.length by omega]
    · simpa only [List.length_append,Nat.add_assoc,Nat.add_sub_add_left] using slack
    · simpa only [Nat.sub_sub] using out

namespace Fields

def tags (l : BoundedSelector) (α : Type) : Advice α (Letter α) where
  f w := List.ofFn fun i : Fin w.length =>
    if i.val < l w.length then some (w[i],decide (i.val=0),decide (i.val+1=l w.length))
    else none
  len _ := List.length_ofFn

theorem tags_plan (l : BoundedSelector) (w : Word α)
    (slack : l w.length ≤ D*(w.length-l w.length)+K) :
    Plan D K F blank (tags l α w) (prefixTransform l F blank w) := by
  intro i hi
  rw [advice_len] at hi
  rw [prefixTransform_getElem?_spec l F blank w i hi]
  split
  next h =>
    right
    refine ⟨0,w.take (l w.length),?_,by omega,by simpa only [selectedPrefix_length,
      Nat.zero_add] using h,by simp,by simpa only [selectedPrefix_length,
      Nat.zero_add,advice_len] using slack,by simp⟩
    intro j _ hj
    simp only [selectedPrefix_length,Nat.zero_add] at hj
    have hj' := hj.trans_le (l.bound w.length)
    simp [tags,hj,hj',min_eq_left (l.bound w.length)]
  next h => left; simp [tags,hi,h]

variable [Alphabet α] [Alphabet Γ] {l : BoundedSelector}

private def select : (α × Option α) × Bool × Bool → Letter α
  | ((x,prev),on,last) => if on then some (x,prev.isNone,last) else none

def tagsTwoStage (cut : Word α → BoundedSelector) (h : TwoStageAdvice α Bool)
    (spec : ∀ w, h.advice w = endpoint (cut w) α w) :
    (⟨fun w => tags (cut w) α w,by simp⟩ : Advice α (Letter α)).IsTwoStageAdvice := by
  let first := (with_left_neighbor_is_cart_advice α).is_two_stage
  let both := zip_two_stage (maskTwoStage cut h spec).witness h
  let all := zip_two_stage first.witness both
  refine ⟨⟨all.β,all.C,all.M.map_output select⟩,?_⟩
  apply advice_eq_iff
  funext w
  change (all.M.map_output select).scanr (all.C.trace_rt w) = _
  rw [FiniteStateTransducer.map_output_spec,Function.comp_apply]
  change (all.advice w).map select = _
  rw [zip_spec,first.spec,zip_spec,(maskTwoStage cut h spec).spec,spec w]
  change ((Advice.with_left_neighbor α w ⨂ (mask (cut w) α w ⨂ endpoint (cut w) α w))).map
    select = tags (cut w) α w
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hin : i < w.length := by simpa using hi
  simp only [List.getElem_map,List.getElem_zip,mask_entry (cut w) w i hin,endpoint_get (cut w) w i hin]
  cases i <;> simp [tags,Advice.with_left_neighbor,select,hin]

def dynamic (cut : Word α → BoundedSelector) (F : Advice α Γ) (blank : Γ) : Advice α Γ :=
  ⟨fun w => prefixTransform (cut w) F blank w, fun _ => prefixTransform_length ..⟩

/-- The endpoint can depend on the entire field, not just its length. -/
theorem dynamic_threeStage (cut : Word α → BoundedSelector) (h : TwoStageAdvice α Bool)
    (spec : ∀ w, h.advice w = endpoint (cut w) α w)
    (slack : ∀ w, cut w w.length ≤ D*(w.length-cut w w.length)+K)
    (hF : F.IsLtAdvice) (blank : Γ) :
    (each (dynamic cut F blank)).IsThreeStage := by
  let P : Advice α (Letter α) := ⟨fun w => tags (cut w) α w,by simp⟩
  have prep : (each P).IsTwoStageAdvice := by
    have eq : (tagsTwoStage cut h spec).witness.advice = P := (tagsTwoStage cut h spec).spec
    rw [← eq]
    exact each_twoStage _
  apply Intervals.threeStage (D := D) (K := K) (blank := blank) hF prep
  intro w
  change Plan D K F blank ((split w).flatMap P.f) ((split w).flatMap (dynamic cut F blank).f)
  induction split w with
  | nil => intro i hi; simp at hi
  | cons u us ih =>
    exact (tags_plan (cut u) u (slack _)).append ih (by simp only [advice_len])

theorem prefix_threeStage (h : (endpoint l α).IsTwoStageAdvice)
    (slack : ∀ n, l n ≤ D*(n-l n)+K) (hF : F.IsLtAdvice) (blank : Γ) :
    (each (prefixTransform l F blank)).IsThreeStage :=
  dynamic_threeStage (D := D) (K := K) (fun _ => l) h.witness
    (fun w => congrArg (fun A : Advice α Bool => A w) h.spec) (fun w => slack w.length) hF blank

theorem band_threeStage (band : Band) (hF : F.IsLtAdvice) (blank : Γ) :
    (each (prefixTransform band.grid.selector F blank)).IsThreeStage := by
  apply prefix_threeStage (D := band.upper) (K := band.grid.start)
    (band.grid.markerTwoStage α) _ hF
  intro n
  have hl := band.grid.selector.bound n
  by_cases h : band.grid.start ≤ n
  · have htop := (band.grid_contains h).2
    have hmul := Nat.mul_le_mul_right (band.grid.selector n) band.room
    rw [Nat.mul_sub]
    rw [Nat.succ_mul] at hmul
    omega
  · omega

end Fields

theorem Advice.IsThreeStage.uniform {A : Advice α Γ} [Alphabet α] [Alphabet Γ]
    (h : A.IsThreeStage) : A.IsUniformlyLocallySimulatable :=
  ((Advice.isThreeStage_iff_hasPacketStages_one A).mp h).simulatable

theorem Advice.IsThreeStage.precompose {σ : Type} [Alphabet σ] [Alphabet α] [Alphabet Γ]
    {A : Advice α Γ} (h : A.IsThreeStage) (T : TwoStageAdvice σ α) :
    (T.advice.compose A).IsThreeStage := by
  obtain ⟨P,rfl⟩ := h
  let before := compose_two_stage P.before T
  let c := P.contract.restrict (· ∈ Set.range before.advice) (by
    rintro _ ⟨w,rfl⟩
    exact ⟨T.advice w,by rw [show before.advice.f = _ from compose_two_stage_spec T P.before];rfl⟩)
  refine ⟨⟨_,_,before,P.machine,c,P.after⟩,?_⟩
  apply advice_eq_iff
  funext w
  change P.after.advice (P.contract.readout (before.advice w)) = _
  rw [show before.advice.f = _ from compose_two_stage_spec T P.before]
  rfl

theorem Advice.IsThreeStage.map {Δ : Type} [Alphabet α] [Alphabet Γ] [Alphabet Δ]
    {A : Advice α Γ} (h : A.IsThreeStage) (f : Γ → Δ) : (A.map f).IsThreeStage := by
  obtain ⟨P,rfl⟩ := h
  refine ⟨⟨_,_,P.before,P.machine,P.contract,
    ⟨P.after.β,P.after.C,P.after.M.map_output f⟩⟩,?_⟩
  apply advice_eq_iff
  funext w
  simp [ThreeStageAdvice.advice,Advice.compose,TwoStageAdvice.advice]

end CellularAutomata
