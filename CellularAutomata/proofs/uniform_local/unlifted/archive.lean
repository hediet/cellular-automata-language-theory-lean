import CellularAutomata.proofs.uniform_local.unlifted.separation
import CellularAutomata.proofs.uniform_local.pace.archive
import CellularAutomata.proofs.uniform_local.pace.transcripts

/-!
# All individual prefix readings do not give a transcript

Even with zero suffix cost the unary mirror admits an archive. At a
mark `r`, read a length `k` by rounding it up to a packet boundary and
tripling the part after `r`. The only cases in which the sentinel could
fall outside the first `k` cells are a mark in the last two positions.
A finite scan handles those, and the unmarked case, directly.
-/

namespace CellularAutomata.UniformLocal.Unlifted

open Pace CellAutomaton FiniteStateTransducer

private def near (d : Fin 3) : FiniteStateTransducer Unit (Unit × Bool) where
  Q := Fin 4
  q0 := 0
  δ q _ := ⟨min (q.val+1) 3,by omega⟩
  f q := ((),decide (q.val = d.val))

private theorem near_at (d : Fin 3) (v : Word Unit) (i : ℕ) (lt : i < v.length) :
    ((near d).scanr v)[i]'(by simpa using lt) = ((),decide (v.length-i = d.val)) := by
  have count (x : Word Unit) : ((near d).scanr_reduce x).val = min x.length 3 := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      rw [scanr_reduce_cons,List.length_cons]
      change min (((near d).scanr_reduce x).val+1) 3 = _
      rw [ih];omega
  refine (scanr_get'_eq2 (M := near d) v ⟨i,lt⟩).trans ?_
  change ((),decide (((near d).scanr_reduce (v.drop i)).val = d.val)) = _
  simp only [count,List.length_drop,show min (v.length-i) 3 = d.val ↔ v.length-i = d.val by omega]

private theorem short (w : Word Unit) (k : ℕ) (le : k ≤ w.length)
    (miss : ¬∃ r t, Window w.length r t ∧ r+3 ≤ k) :
    ∃ d, (near d).scanr (w.take k) = (marker.retainInput w).take k := by
  have tag : ∃ d : Fin 3, ∀ i, ∀ hi : i < k,
      (marker w)[i]'(by simp;omega) = decide (k-i = d.val) := by
    by_cases active : ∃ r t, Window w.length r t
    · obtain ⟨r,t,h⟩ := active
      have small := mt (fun b => ⟨r,t,h,b⟩) miss
      refine ⟨⟨k-r,by omega⟩,fun i hi => ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp [marked h,marker_list]
      omega
    exact ⟨0,fun i hi => by simp [blank active,show k-i ≠ 0 by omega]⟩
  obtain ⟨d,matchTag⟩ := tag
  refine ⟨d,List.ext_getElem (by simp) (fun i hi _ => ?_)⟩
  have lt : i < k := by simp at hi;omega
  rw [near_at _ _ _ (by simp;omega),List.length_take_of_le le]
  simp only [Advice.retainInput_apply,List.getElem_take,List.getElem_zip,matchTag i lt]

private theorem stop {n r t k : ℕ} (h : Window n r t) (lo : r+3 ≤ k) (hi : k ≤ n) :
    ∃ j b, r < j ∧ j ≤ t ∧ j < k ∧ 0 < b ∧ r+3*(j-r) = 6*b ∧ k ≤ 6*b ∧ 6*b < k+6 := by
  obtain ⟨m,_,size⟩ := h.aligned
  have := h.times
  exact ⟨t-2*((n-k)/6),m-(n-k)/6,by omega⟩

theorem zero_cost :
    ∃ (I : Type) (_ : Alphabet I) (F : I → Table (Option Unit) (Option (Unit × Bool))),
      Archives marker 0 0 F := by
  obtain ⟨T,read⟩ := prefix_table
  choose U _ run using fun d => (Fractional.scanAsTwoStage (near d)).centered
  choose V crop using fun d : Fin 6 => Mesh.drop_last_table (Unit × Bool) d.val
  let I := Option (Fin 3 ⊕ Fin 6)
  let F : I → Table (Option Unit) (Option (Unit × Bool)) :=
    fun i => i.elim (Mesh.constant Unit []) (Sum.elim U fun d => T.comp (V d))
  refine ⟨I,inferInstance,F,fun p s k paid => ?_⟩
  have le : k ≤ p.length := by simpa using paid
  let w := p ++ s
  have bound : k ≤ w.length := by simp [w];omega
  by_cases empty : k = 0
  · exact ⟨0,Nat.zero_le _,by simp,none,by rw [empty,List.take_zero];exact Mesh.fixed ..⟩
  by_cases hit : ∃ r t, Window w.length r t ∧ r+3 ≤ k
  · obtain ⟨r,t,h,lo⟩ := hit
    obtain ⟨j,b,left,right,early,pos,size,low,high⟩ := stop h lo bound
    let v := (marker.retainInput w).take (6*b)
    have len : v.length = 6*b := by
      have := h.times
      rw [List.length_take,advice_len,min_eq_left (by omega)]
    have ok : endpoint T (p.take (j+1)) = root v := by
      apply Probe.identify
      intro C
      rw [endpoint_eval,eval_root _ _ (List.ne_nil_of_length_pos (by omega)),len,
        List.length_take_of_le (by omega),Nat.add_sub_cancel]
      have out := read Bool C w r t j h left right b pos size
      rw [trace_eq_comp,← Int.natCast_zero,
        LocalHorizon.comp_eq_take_of_cone _ w j 0 (j+1) (by omega),
        show w.take (j+1) = p.take (j+1) from List.take_append_of_le_length (by omega)] at out
      exact out
    let d : Fin 6 := ⟨6*b-k,by omega⟩
    refine ⟨j+1,by omega,by simp,some (.inr d),(endpoint_comp ok (V d)).trans ?_⟩
    rw [crop d v (by unfold d;dsimp;omega),show v.length-d.val = k by unfold d;dsimp;omega]
    unfold v
    rw [List.take_take,min_eq_left low]
  obtain ⟨d,same⟩ := short w k bound hit
  change (near d).advice (w.take k) = _ at same
  refine ⟨k,le,by simp,some (.inl d),Probe.identify fun C => ?_⟩
  change C.project ((endpoint (U d) (p.take k)).eval C) = C.project ((root _).eval C)
  rw [endpoint_eval,← show w.take k = p.take k from List.take_append_of_le_length le,
    run d Bool C _ trivial (List.ne_nil_of_length_pos (by simp;omega)),← same,
    eval_root _ _ (List.ne_nil_of_length_pos (by simp;omega)),advice_len]

theorem archives (rate : ℕ) :
    ∃ (I : Type) (_ : Alphabet I) (F : I → Table (Option Unit) (Option (Unit × Bool))),
      Archives marker rate 0 F := by
  obtain ⟨_,_,_,h⟩ := zero_cost
  exact h.late rate

theorem not_synchronized : ¬Synchronized marker :=
  fun h => not_uniform (h.chunked graph).uniform

end CellularAutomata.UniformLocal.Unlifted
