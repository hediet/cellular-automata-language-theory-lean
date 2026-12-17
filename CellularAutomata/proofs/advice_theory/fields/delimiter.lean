import CellularAutomata.proofs.advice_theory.fields.separation
import CellularAutomata.proofs.advice_theory.fractional.echo
import CellularAutomata.proofs.advice_theory.rt_closed.broadcast_last
import CellularAutomata.proofs.advice_theory.marked_prefix.lt.lift

namespace CellularAutomata.Fields.Delimiter

open CellAutomaton MarkedPrefix Fractional

/-- The first delimiter belongs to the work word. Accept it exactly when
the remaining suffix has at least as many cells as precede the delimiter. -/
def cut (v : Word Bool) : BoundedSelector where
  select n := if 2*v.idxOf true < n then v.idxOf true+1 else 0
  bound _ := by split <;> omega

private def guardCA : CArtTransducer Bool Bool :=
  Echo.wave 1 ((idCA (Option Bool)).map_project (·.getD false))

private theorem first (v : Word Bool) (h : true ∈ v) :
    ∃ tail, v = List.replicate (v.idxOf true) false ++ true::tail := by
  induction v with
  | nil => simp at h
  | cons x v ih =>
    cases x
    · obtain ⟨tail,eq⟩ := ih (by simpa using h)
      exact ⟨tail,by rw [List.idxOf_cons_ne _ (by decide),List.replicate_succ,
        List.cons_append,← eq]⟩
    · exact ⟨v,by simp⟩

private theorem guard_eq (v : Word Bool) (hv : 0 < v.length) :
    guardCA.trace v (v.length-1) = true ↔ 2*v.idxOf true < v.length := by
  change (Echo.wave 1 ((idCA (Option Bool)).map_project (·.getD false))).comp v
    (v.length-1) (↑(0:ℕ)) = true ↔ _
  rw [Echo.wave_spec]
  simp only [comp_of_map_project,idCA.comp_spec]
  constructor
  · rintro ⟨b,u,_,hb,ht⟩
    have hin : b < v.length := by omega
    change (word_to_config v b).getD false = true at hb
    rw [word_to_config_natcast_eq hin] at hb
    change v[b] = true at hb
    obtain ⟨tail,eq⟩ := first v (hb ▸ List.getElem_mem hin)
    by_contra! h
    have lt : b < v.idxOf true := by omega
    have hzero : v[b] = false := by
      have key := congrArg (fun xs => xs[b]?) eq
      simpa [List.getElem?_append_left,lt,hin] using key
    simp [hzero] at hb
  · intro h
    have hin : v.idxOf true < v.length := by omega
    refine ⟨v.idxOf true,v.length-1-2*v.idxOf true,by omega,?_,by omega⟩
    change (word_to_config v (v.idxOf true)).getD false = true
    rw [word_to_config_natcast_eq hin,List.getElem_idxOf]
    rfl

private def guardStage : TwoStageAdvice Bool Bool :=
  ⟨Bool,guardCA,fst_broadcast_last Bool⟩

private theorem guard_entry (v : Word Bool) (i : ℕ) (hi : i < v.length) :
    (guardStage.advice v)[i]'(by simpa using hi) = decide (2*v.idxOf true < v.length) := by
  change ((fst_broadcast_last Bool).scanr (guardCA.trace_rt v))[i]'(by simpa using hi) = _
  rw [List.getElem_of_eq (fst_broadcast_last_scanr_eq _),List.getElem_replicate,List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by simp;omega)]
  apply Bool.eq_iff_iff.mpr
  simpa [trace_rt] using guard_eq v (by omega)

private def ends : TwoStageAdvice Bool Bool :=
  let both := zip_two_stage (ca_to_two_stage (firstChange false)) guardStage
  ⟨both.β,both.C,both.M.map_output (fun x => x.1.2 && x.2)⟩

private theorem ends_spec (v : Word Bool) :
    ends.advice v = endpoint (cut v) Bool v := by
  let both := zip_two_stage (ca_to_two_stage (firstChange false)) guardStage
  change (both.M.map_output (fun x => x.1.2 && x.2)).scanr (both.C.trace_rt v) = _
  rw [FiniteStateTransducer.map_output_spec,Function.comp_apply]
  change (both.advice v).map _ = _
  rw [zip_spec,ca_to_two_stage_spec]
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hin : i < v.length := by simpa using hi
  rw [List.getElem_map,List.getElem_zip,guard_entry v i hin,endpoint_get _ _ _ hin]
  by_cases h : 2*v.idxOf true < v.length
  · obtain ⟨tail,eq⟩ := first v (List.idxOf_lt_length_iff.mp (by omega))
    have stream : (firstChange false).trace_rt v =
        List.replicate (v.idxOf true) (false,false) ++
          (true,true)::tail.map (fun x => (x,false)) :=
      (congrArg (firstChange false).trace_rt eq).trans (firstChange_spec (by decide) _ _)
    rw [List.getElem_of_eq stream]
    rcases lt_trichotomy i (v.idxOf true) with lt|eq'|gt
    · simp [cut,h,List.getElem_append_left,lt,lt.ne]
    · simp [cut,h,List.getElem_append_right,eq']
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le gt
      simp [cut,h,List.getElem_append_right,gt.le,gt.ne',show i-v.idxOf true = j+1 by omega]
  · simp [cut,h]

variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

private def observed (α : Type) [Alphabet α] : TwoStageAdvice (α × Bool) Bool :=
  ⟨ends.β,ends.C.map_embed (Option.map Prod.snd),ends.M⟩

def whole (F : Advice α Γ) (blank : Γ) : Advice (α × Bool) Γ :=
  dynamic (fun w => cut (w.map Prod.snd)) (F.lift Prod.fst) blank

omit [Alphabet Γ] in
theorem whole_spec (F : Advice α Γ) (blank : Γ) (w : Word (α × Bool)) :
    let j := (w.map Prod.snd).idxOf true
    whole F blank w = if 2*j < w.length then
        F ((w.take (j+1)).map Prod.fst) ++ List.replicate (w.length-(j+1)) blank
      else List.replicate w.length blank := by
  have nil : F [] = [] := List.eq_nil_of_length_eq_zero (F.len [])
  simp only [whole,dynamic,prefixTransform_apply,Advice.lift,cut]
  split <;> simp [nil]

/-- No promise: every field independently runs the full delimited LT job
or emits blanks, even if other fields have missing or late delimiters. -/
theorem whole_uniform {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    (each (whole F blank)).IsUniformlyLocallySimulatable := by
  apply dynamic_uniform (D := 1) (K := 1) _ (observed α) _ _ (hF.lift Prod.fst)
  · intro w
    change ends.M.scanr ((ends.C.map_embed (Option.map Prod.snd)).trace_rt w) = _
    rw [map_embed_trace_rt]
    exact (ends_spec (w.map Prod.snd)).trans (by simp [endpoint])
  · intro w
    simp only [cut]
    split <;> omega

end CellularAutomata.Fields.Delimiter
