import CellularAutomata.proofs.advice_theory.fractional.instances
import CellularAutomata.proofs.advice_theory.marked_prefix.retain_input

namespace CellularAutomata.Fractional

open CellAutomaton MarkedPrefix

/-! An arbitrary eliminable endpoint need not pack exactly. Enclose it in a
strictly larger aligned fractional prefix, and present everything outside the
requested prefix as real border to the stable LT machine. The surrounding
prefix changes the work space, never the word on which `F` is evaluated. -/

private def suffixOr : FiniteStateTransducer Bool Bool where
  Q := Bool
  δ := (· || ·)
  q0 := false
  f := id

def mask (l : BoundedSelector) (α : Type) : Advice α Bool :=
  (endpoint l α).compose suffixOr.advice

def maskTwoStage (l : Word α → BoundedSelector) [Alphabet α]
    (h : TwoStageAdvice α Bool) (spec : ∀ w, h.advice w = endpoint (l w) α w) :
    (⟨fun w => mask (l w) α w,by simp⟩ : Advice α Bool).IsTwoStageAdvice where
  witness := ⟨h.β,h.C,suffixOr ⊚ h.M⟩
  spec := by
    apply advice_eq_iff
    funext w
    change (suffixOr ⊚ h.M).scanr (h.C.trace_rt w) = _
    rw [FiniteStateTransducer.compose_spec2,Function.comp_apply]
    exact congrArg suffixOr.scanr (spec w)

theorem mask_entry (l : BoundedSelector) (w : Word α) (i : ℕ) (hi : i < w.length) :
    (mask l α w)[i]'(by simpa using hi) = decide (i < l w.length) := by
  let marks := endpoint l α w
  have suffix (j : ℕ) (hj : j ≤ w.length) :
      suffixOr.scanr_reduce (marks.drop j) = decide (j < l w.length) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have hlen : marks.length ≤ w.length := by simp [marks]
      simp [List.drop_eq_nil_of_le hlen,suffixOr,FiniteStateTransducer.scanr_reduce,
        Nat.not_lt_of_ge (l.bound w.length)]
    | of_succ j hj ih =>
      rw [List.drop_eq_getElem_cons (show j < marks.length by simpa [marks] using hj),
        FiniteStateTransducer.scanr_reduce_cons,ih]
      change (decide (j+1 < l w.length) || (endpoint l α w)[j]'(by simpa using hj)) = _
      rw [endpoint_get l w j hj]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega
  have entry := FiniteStateTransducer.scanr_get'_eq2 (M := suffixOr) marks
    ⟨i,by simpa [marks] using hi⟩
  simp only [Fin.getElem_fin] at entry
  exact entry.trans (suffix i hi.le)

variable {f : Band} (s : Selector f) {α Γ Δ : Type} [Alphabet α] [Alphabet Γ] [Alphabet Δ]

noncomputable def maskClosed {l : BoundedSelector} (closed : (endpoint l α).rt_closed) :
    (mask l α).rt_closed := by
  let scan : TwoStageAdvice Bool Bool := ⟨Bool,ca_trace_id_word Bool,suffixOr⟩
  have hs : scan.advice = suffixOr.advice := by
    apply advice_eq_iff
    simp [scan,TwoStageAdvice.advice,FiniteStateTransducer.advice]
  apply Advice.rt_closed_compose_rt_closed _ _ closed
  rw [← hs]
  exact two_stage_is_rt_closed scan

private def eraseOutside (x : Option (α × Bool)) : Option α :=
  x.bind fun (a,inside) => if inside then some a else none

omit [Alphabet α] in
private theorem erase_config (l : BoundedSelector) (w : Word α) (m : ℕ)
    (hlo : l w.length ≤ m) (hhi : m ≤ w.length) :
    eraseOutside ∘ word_to_config (((mask l α).annotate w).take m) =
      word_to_config (w.take (l w.length)) := by
  have hlen : ((mask l α).annotate w).length = w.length := by simp [Advice.annotate]
  funext p
  by_cases hp : 0 ≤ p
  · lift p to ℕ using hp
    by_cases hm : p < m
    · have hin : p < (((mask l α).annotate w).take m).length := by simp [hlen,hm,hm.trans_le hhi]
      rw [Function.comp_apply, word_to_config_natcast_eq hin]
      simp only [List.getElem_take,Advice.annotate,List.getElem_zip,eraseOutside,
        Option.bind_some, mask_entry l w p (hm.trans_le hhi),decide_eq_true_eq]
      by_cases hl : p < l w.length
      · simp [word_to_config,hl,hl.trans_le (l.bound _)]
      · simp [word_to_config,hl]
    · simp [Function.comp_apply,word_to_config,hlen,Nat.min_eq_left hhi,hm,
        Nat.min_eq_left (l.bound _),show ¬ p < l w.length by omega,eraseOutside]
  · simp [Function.comp_apply,word_to_config,hp,eraseOutside]

private def maskedCA {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    CellAutomaton (Option (α × Bool)) Γ :=
  ((LT.StableTransform.C hF).map_embed eraseOutside).map_project (·.getD blank)

private def maskedF {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    Advice (α × Bool) Γ where
  f v := (List.range v.length).map fun (i : ℕ) =>
    (maskedCA hF blank).comp ⟬v⟭ ((2*hF.c)*(v.length-1)) (i : ℤ)
  len _ := by simp

private def maskedLT {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    (maskedF hF blank).IsLtAdvice :=
  ⟨2*hF.c,maskedCA hF blank,fun _ => rfl⟩

private theorem masked_value {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ)
    (l : BoundedSelector) (w : Word α) {m : ℕ} (hm : 2 ≤ m)
    (hlo : l w.length ≤ m) (hhi : m ≤ w.length) (i : ℕ) (hi : i < m) :
    (maskedF hF blank (((mask l α).annotate w).take m))[i]'(by
      simpa [Advice.annotate, Nat.min_eq_left hhi] using hi) =
    (prefixTransform l F blank w)[i]'(by simpa only [advice_len] using hi.trans_le hhi) := by
  let u : Word α := w.take (l w.length)
  let v := ((mask l α).annotate w).take m
  let t := (2*hF.c)*(m-1)
  have hu : u.length = l w.length := selectedPrefix_length l w
  have hv : v.length = m := by simp [v,Advice.annotate,Nat.min_eq_left hhi]
  have ready : hF.c*u.length ≤ t := by
    have h := Nat.mul_le_mul_left hF.c (show u.length ≤ 2*(m-1) by omega)
    simpa [t,Nat.mul_left_comm,Nat.mul_assoc] using h
  change ((List.range v.length).map (fun (j : ℕ) => (maskedCA hF blank).comp ⟬v⟭
    ((2*hF.c)*(v.length-1)) (j : ℤ)))[i]'(by simp [hv,hi]) = _
  simp only [List.getElem_map,List.getElem_range,hv,maskedCA,comp_of_map_project]
  have he : (((LT.StableTransform.C hF).map_embed eraseOutside).comp v t (i:ℤ)) =
      (LT.StableTransform.C hF).comp u t i := by
    change (LT.StableTransform.C hF).comp ⦋eraseOutside ∘ word_to_config v⦌ t i = _
    rw [erase_config l w m hlo hhi]
  rw [he]
  have entry := prefixTransform_getElem?_spec l F blank w i (hi.trans_le hhi)
  rw [List.getElem?_eq_getElem (by simpa only [advice_len] using hi.trans_le hhi)] at entry
  by_cases h : i < l w.length
  · have hin : (i : ℤ) ∈ u.range := by simp [Word.range,hu,h]
    rw [LT.StableTransform.spec hF u (by omega) t i hin,if_pos ready]
    rw [if_pos h,List.getElem?_eq_getElem (by simpa [u,hu] using h)] at entry
    exact Option.some.inj entry.symm
  · have hout : (i : ℤ) ∉ u.range := by simp [Word.range,hu,h]
    rw [LT.StableTransform.outside hF u t i hout]
    rw [if_neg h] at entry
    exact Option.some.inj entry.symm

private theorem masked_prefix {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ)
    (l outer : BoundedSelector) (w : Word α) (hm : 2 ≤ outer w.length)
    (hlo : l w.length ≤ outer w.length) :
    prefixTransform outer (maskedF hF blank) blank ((mask l α).annotate w) =
      prefixTransform l F blank w := by
  let v := (mask l α).annotate w
  have hv : v.length = w.length := by simp [v,Advice.annotate]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · rw [prefixTransform_getElem?_spec outer _ blank v i (hv ▸ hi),hv]
    split
    next h =>
      rw [List.getElem?_eq_getElem (by simp [v,Advice.annotate,h,h.trans_le (outer.bound _)]),
        List.getElem?_eq_getElem (by simpa only [advice_len] using hi)]
      exact congrArg some (masked_value hF blank l w hm hlo (outer.bound _) i h)
    next h => exact (prefixTransform_getElem?_of_selected_le l F blank w i (by omega) hi).symm
  · rw [List.getElem?_eq_none (by simpa only [advice_len,hv] using Nat.le_of_not_gt hi :
      (prefixTransform outer (maskedF hF blank) blank v).length ≤ i),
      List.getElem?_eq_none (by simpa only [advice_len] using Nat.le_of_not_gt hi :
        (prefixTransform l F blank w).length ≤ i)]

/-- If the work prefix fits inside `p`, only the restriction of the mask
to `p` is needed, even when the inner cut was selected on `p ++ s`. -/
theorem masked_prefix_take {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    ∃ G : Advice (α × Bool) Γ, Nonempty G.IsLtAdvice ∧
      ∀ (l outer : BoundedSelector) (p s : Word α), 2 ≤ outer p.length →
        l (p ++ s).length ≤ outer p.length →
        prefixTransform outer G blank (p ⨂ (mask l α (p ++ s)).take p.length) =
          (prefixTransform l F blank (p ++ s)).take p.length := by
  refine ⟨_,⟨maskedLT hF blank⟩,fun l outer p s hm fit => ?_⟩
  have le := fit.trans (outer.bound _)
  let inner : BoundedSelector := ⟨fun n => min (l (p ++ s).length) n,fun _ => min_le_right ..⟩
  have len : inner p.length = l (p ++ s).length := min_eq_left le
  have visible : (mask l α (p ++ s)).take p.length = mask inner α p := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hp : i < p.length := by simpa using hi
    rw [List.getElem_take,mask_entry l _ _ (by simp;omega),mask_entry inner _ _ hp,len]
  rw [visible]
  change prefixTransform outer _ _ ((mask inner α).annotate p) = _
  rw [masked_prefix hF blank inner outer p hm (len.trans_le fit),prefixTransform_apply,len,
    prefixTransform_apply,List.take_append_of_le_length le,List.take_append]
  have size : (F (p.take (l (p ++ s).length))).length = l (p ++ s).length := by
    rw [advice_len,List.length_take,min_eq_left le]
  rw [List.take_of_length_le (size.trans_le le),size,List.take_replicate,
    min_eq_left (Nat.sub_le_sub_right (by simp) _)]

private noncomputable def closed_of_eventual {A B : Advice α Γ} (hB : B.rt_closed)
    (N : ℕ) (same : ∀ w : Word α, N ≤ w.length → A w = B w) : A.rt_closed := by
  intro β _ π
  apply weakRtClosed_of_eventual_simulators (A.lift π) N ((hB β π).map)
  intro target w hn
  change w ∈ ((hB β π).map target).L ↔ _
  rw [(hB β π).spec]
  change target.accepts (w ⨂ B (w.map π)) ↔ target.accepts (w ⨂ A (w.map π))
  rw [same _ (by simpa using hn)]

/-- No exact-packing hypothesis on this selector. Use an independently
eliminable aligned outer work prefix and erase the extra cells. This is a
language closure statement, not an assertion about firing on the inner cut. -/
noncomputable def Selector.tracePrefixClosed (T : CArtTransducer α Δ)
    {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    (Advice.zip T.advice (prefixTransform s.lengths F blank)).rt_closed := by
  let outer : Band := {
    lower := 2*f.upper, upper := f.upper+f.den, den := 2*f.den
    gap := by have := f.room; omega
    room := by have := f.room; omega }
  let l := outer.selector.lengths
  let prepared := (mask s.lengths α).retainInput
  let liftedT : CArtTransducer (α × Bool) Δ := T.map_embed (Option.map Prod.fst)
  let larger := Advice.zip liftedT.advice (prefixTransform l (maskedF hF blank) blank)
  have hlarge : larger.rt_closed := (tracePrefix outer liftedT (maskedLT hF blank) blank).rt_closed
  have hclosed := Advice.rt_closed_compose_rt_closed prepared larger
    (Advice.rt_closed_retainInput _ (maskClosed (s.markerClosed α))) hlarge
  let N := max s.inBand.choose outer.grid.start + 2*f.den
  apply closed_of_eventual hclosed N
  intro w hn
  have hold := (s.inBand.choose_spec w.length (by dsimp [N] at hn; omega)).2
  have hnew := (outer.grid_contains (show outer.grid.start ≤ w.length by dsimp [N] at hn; omega)).1
  change 2*f.upper*w.length < 2*f.den*(l w.length) at hnew
  have hden : 0 < f.den := by have := f.room; omega
  have hul : f.den*(s.lengths w.length) ≤ f.den*(l w.length) := by nlinarith
  have hlo := Nat.le_of_mul_le_mul_left hul hden
  have hupper : 1 ≤ f.upper := by have := f.gap; omega
  have htwo : 2 ≤ l w.length := by
    have hn' : 2*f.den ≤ w.length := by dsimp [N] at hn; omega
    have hx := Nat.le_mul_of_pos_left w.length hupper
    by_contra! h
    have := Nat.mul_le_mul_left f.den (show l w.length ≤ 1 by omega)
    nlinarith
  have hraw : (prepared w).map Prod.fst = w := Advice.retainInput_fst _ _
  have ht : liftedT.advice (prepared w) = T.advice w := by
    simp only [liftedT,CArtTransducer.advice,map_embed_trace_rt,hraw]
  change T.advice w ⨂ _ = liftedT.advice (prepared w) ⨂ _
  rw [ht]
  exact congrArg (List.zip (T.advice w)) (masked_prefix hF blank s.lengths l w htwo hlo).symm

end CellularAutomata.Fractional
