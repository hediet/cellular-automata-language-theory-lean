import CellularAutomata.proofs.uniform_local.unlifted.marker

/-!
# Recognizing the marker graph

Count the proposed marks up to two. Separately, at each pulse recall the
bit seen at the preceding pulse. The same selector as in the compiler
then checks the bit at the required index, even on false candidates.
-/

namespace CellularAutomata.UniformLocal.Unlifted

open CellAutomaton

namespace Graph

private theorem empty (v : Word Bool) :
    v.count true = 0 ↔ v = List.replicate v.length false := by
  induction v with
  | nil => simp
  | cons a v ih => cases a <;> simp [List.replicate_succ,ih]

private theorem single (v : Word Bool) (r : ℕ) (hr : r < v.length) :
    v[r] = true ∧ v.count true = 1 ↔ v = marker_list v.length (r+1) := by
  induction v generalizing r with
  | nil => simp at hr
  | cons a v ih =>
    cases r with
    | zero =>
      have eq : marker_list (v.length+1) 1 = true :: List.replicate v.length false := by
        simp [marker_list,List.range_succ_eq_map,Function.comp_def,List.map_const']
      cases a <;> simp [eq,empty]
    | succ r =>
      have eq : marker_list (v.length+1) (r+1+1) = false :: marker_list v.length (r+1) := by
        simp [marker_list,List.range_succ_eq_map,Function.comp_def]
      have lt : r < v.length := by simpa using hr
      cases a with
      | false => simpa [eq,List.count_cons] using ih r lt
      | true =>
        simp only [eq,List.length_cons,List.getElem_cons_succ,List.count_cons_self,
          Nat.succ.injEq,List.cons.injEq,Bool.true_eq_false,false_and,iff_false,List.count_eq_zero]
        exact fun h => h.2 (h.1 ▸ List.getElem_mem lt)

private abbrev Letter := Unit × Bool

private def bit (a : Option Letter) := (a.getD default).2

private def cap (n : ℕ) : Fin 3 := ⟨min n 2,by omega⟩

private def add (k : Fin 3) (a : Option Letter) := cap (k.val + (bit a).toNat)

private abbrev clock := Clock.ca Letter

private def reader : CArtTransducer Letter (Bool × Fin 3) where
  Q := clock.Q × Option Letter × Bool × Fin 3
  embed a := (clock.embed a,a,false,cap 0)
  δ l m r := (clock.δ l.1 m.1 r.1,r.2.1,
    if clock.project m.1 then bit m.2.1 else m.2.2.1,add m.2.2.2 m.2.1)
  project m := (m.2.2.1,add m.2.2.2 m.2.1)

variable (w : Word Letter)

private theorem tracks (t : ℕ) (p : ℤ) :
    (reader.nextt w t p).1 = clock.nextt w t p ∧
    (reader.nextt w t p).2.1 = word_to_config w (p+t) := by
  induction t generalizing p with
  | zero => rw [Int.natCast_zero,add_zero]; exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply,← (ih (p-1)).1,← (ih p).1,← (ih (p+1)).1]
    exact ⟨rfl,(ih (p+1)).2.trans (by rw [show p+1+t = p+↑(t+1:ℕ) by omega])⟩

private theorem here (i : ℕ) (hi : i < w.length) :
    (reader.nextt w i 0).2.1 = some w[i] := by
  rw [(tracks w i 0).2,zero_add,word_to_config_natcast_eq hi]

private theorem count (ne : w ≠ []) :
    (reader.trace w (w.length-1)).2 = cap ((w.map Prod.snd).count true) := by
  have step (i : ℕ) (hi : i < w.length) :
      add (cap (((w.take i).map Prod.snd).count true)) (reader.nextt w i 0).2.1 =
      cap (((w.take (i+1)).map Prod.snd).count true) := by
    rw [here w i hi,List.take_succ_eq_append_getElem hi,List.map_append,List.count_append]
    apply Fin.ext
    cases e : w[i].2 <;> simp [add,cap,bit,e]
    omega
  have before (i) (hi : i ≤ w.length) :
      (reader.nextt w i 0).2.2.2 = cap (((w.take i).map Prod.snd).count true) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [nextt_succ,next_apply,← step i hi,← ih (by omega)]
      rfl
  have pos := List.length_pos_of_ne_nil ne
  change add (reader.nextt w (w.length-1) 0).2.2.2 _ = _
  rw [before _ (by omega),step _ (by omega),Nat.sub_add_cancel pos,List.take_length]

private theorem previous {r t} (h : Window w.length r t) :
    (reader.trace w t).1 = (w[r]'(h.times.1.trans h.times.2.1)).2 := by
  have lt := h.times
  have ne := List.ne_nil_of_length_pos (show 0 < w.length by omega)
  have step (i) (hi : i < w.length) :
      (reader.trace w (i+1)).1 =
        if clock.trace w i then w[i].2 else (reader.trace w i).1 := by
    change (reader.nextt w (i+1) 0).2.2.1 = _
    rw [nextt_succ,next_apply,trace_eq_comp clock,comp_apply,← (tracks w i 0).1,←
      show bit (reader.nextt w i 0).2.1 = w[i].2 by rw [here w i hi];rfl]
    rfl
  suffices ∀ i, r < i → i ≤ t → (reader.trace w i).1 = (w[r]'(by omega)).2 from
    this t lt.1 le_rfl
  intro i low
  induction i, low using Nat.le_induction with
  | base =>
    intro _
    rw [step r (by omega),ite_eq_left ((Clock.emits w ne r).mpr h.1.1.left)]
  | succ i lo ih =>
    intro le
    rw [step i (by omega),ite_eq_right (mt (Clock.emits w ne i).mp (h.1.1.gap i lo le))]
    exact ih (by omega)

private def check : CArtTransducer Letter Bool :=
  let echo := (Selector.earlier Letter).compile reader
  (Selector.active Letter ⨂ (echo ⨂ reader)).map_project fun x =>
    if x.1 then x.2.1.1 && decide (x.2.2.2.val = 1) else decide (x.2.2.2.val = 0)

theorem correct (ne : w ≠ []) :
    check.trace w (w.length-1) = true ↔ w ∈ marker.graph_language := by
  rw [check,trace_eq_comp,comp_of_map_project,ca_zip_comp,ca_zip_comp]
  change (if (Selector.active Letter).trace w (w.length-1) then
    (((Selector.earlier Letter).compile reader).trace w (w.length-1)).1 &&
      decide ((reader.trace w (w.length-1)).2.val = 1) else
      decide ((reader.trace w (w.length-1)).2.val = 0)) = true ↔ w.map Prod.snd = marker (w.map Prod.fst)
  rw [count w ne]
  split
  next hit =>
    obtain ⟨r,t,h⟩ := (Selector.fires w ne).mp hit
    have lt := h.times
    rw [Selector.selected _ _ ne h,previous w h,
      marked (w := w.map Prod.fst) (r := r) (t := t) (by simpa using h),List.length_map]
    have one (n : ℕ) : (cap n).val = 1 ↔ n = 1 := by simp [cap];omega
    have test := single (w.map Prod.snd) r (by rw [List.length_map];omega)
    rw [List.getElem_map] at test
    simpa only [List.length_map,Bool.and_eq_true,decide_eq_true_eq,one] using test
  next miss =>
    have off := mt (Selector.fires w ne).mpr miss
    rw [blank (by simpa using off),List.length_map]
    have zero (n : ℕ) : (cap n).val = 0 ↔ n = 0 := by simp [cap]
    simp [zero,empty]

end Graph

theorem graph : marker.graph_language ∈ ℒ (CA_rt (Unit × Bool)) := by
  refine ℒ_CA_rt_iff.mpr ⟨fix_empty true (toRtCa Graph.check),?_⟩
  ext w
  rw [fix_empty_spec]
  by_cases ne : w = []
  · subst w
    exact iff_of_true (by simp) (by change ([] : Word Bool) = marker [];simp)
  · rw [ite_eq_right (by simpa using ne)]
    exact Graph.correct w ne

end CellularAutomata.UniformLocal.Unlifted
