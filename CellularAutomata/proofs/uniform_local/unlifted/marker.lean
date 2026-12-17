import CellularAutomata.proofs.uniform_local.unlifted.selector
import CellularAutomata.proofs.advice_theory.chunks.expanded

/-!
# An endpoint compiler on the original unary alphabet

At length `n = P + Q` for powers of three `3 ≤ Q < P`, mark index
`r = P - Q` (zero based). Otherwise leave the word blank.
The second pulse `t = P - Q/3` already suffices to simulate the
entire marked word: triple the interval `[r,t)` and put a sentinel
at `t`. The unmarked computation continues in parallel.
-/

namespace CellularAutomata.UniformLocal

open CellAutomaton

namespace Table

variable {α Γ β : Type} (T : Table (Option α) (Option Γ)) (D : CArtTransducer α Bool) (f : α → Γ)

/-- Select the table's answer or the ordinary relabelled computation.
Both use the same target. -/
def guarded : Table (Option α) (Option Γ) where
  Control := T.Control × D.Q
  Slot := Option T.Slot
  start a := (((T.start a).1,D.embed a),fun
    | some i => (T.start a).2 i
    | none => .leaf (.inl (a.map f)))
  step d :=
    let s := T.step fun j => (d j).1
    ((s.1,D.δ (d 0).2 (d 1).2 (d 2).2),fun
      | some i => (s.2 i).fill (fun j => .leaf (.inr (j.1,some j.2)))
      | none => .node (.leaf (.inr (0,none))) (.leaf (.inr (1,none))) (.leaf (.inr (2,none))))
  read d := if D.project d.2 then (T.read d.1).fill (fun i => .leaf (.inr (some i)))
    else .leaf (.inr none)

theorem guarded_trace (C : CArtTransducer Γ β) (w : Word α) (t : ℕ) :
    ((T.guarded D f).compile C).trace w t =
      if D.trace w t then (T.compile C).trace w t else C.trace (w.map f) t := by
  let S := (T.guarded D f).compile C
  let main := fun x : S.Q => ((x.1.1,fun i => x.2 (some i)) : (T.compile C).Q)
  let fallback := (relabel β (Option.map f)).compile C
  have run (u : ℕ) (p : ℤ) :
      main (S.nextt w u p) = (T.compile C).nextt w u p ∧
      (S.nextt w u p).1.2 = D.nextt w u p ∧
      (S.nextt w u p).2 none = (fallback.nextt w u p).2 0 := by
    induction u generalizing p with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ u ih =>
      rw [nextt_succ,next_apply,nextt_succ,next_apply,nextt_succ,next_apply,nextt_succ,next_apply]
      let row := Flat.near (S.nextt w u (p-1)) (S.nextt w u p) (S.nextt w u (p+1))
      refine ⟨?_,?_,?_⟩
      · rw [← (ih _).1,← (ih _).1,← (ih _).1]
        change main ((T.guarded D f).update C row) =
          T.update C (Flat.near (main _) (main _) (main _))
        rw [near_map]
        refine Prod.ext rfl ?_
        funext i
        exact Term.plug_fill C (fun j => (row j.1).2 j.2)
          (fun j : Fin 3 × T.Slot => .leaf (.inr (j.1,some j.2)))
          ((T.step fun j => (row j).1.1).2 i)
      · rw [← (ih _).2.1,← (ih _).2.1,← (ih _).2.1];rfl
      · change C.δ ((S.nextt w u (p-1)).2 none) ((S.nextt w u p).2 none)
          ((S.nextt w u (p+1)).2 none) = _
        rw [(ih _).2.2,(ih _).2.2,(ih _).2.2];rfl
  let x := S.nextt w t 0
  rw [trace_eq_comp C,← relabel_word,comp_apply,trace_eq_comp D,comp_apply,
    trace_eq_comp (T.compile C),comp_apply,← (run t 0).1,← (run t 0).2.1]
  change C.project ((if D.project x.1.2 then _ else _ : Term (Option Γ ⊕ Option T.Slot)).plug C x.2) =
    if D.project x.1.2 then _ else _
  split
  · exact congrArg C.project (Term.plug_fill ..)
  · exact congrArg C.project (run t 0).2.2

end Table

namespace Unlifted

open Classical in
noncomputable def position (n : ℕ) : Option ℕ :=
  if h : ∃ r t, Window n r t then some (h.choose+1) else none

noncomputable def marker : Advice Unit Bool := Advice.from_len_marker position

theorem marked {w : Word Unit} {r t} (h : Window w.length r t) :
    marker w = marker_list w.length (r+1) := by
  have yes : ∃ r t, Window w.length r t := ⟨r,t,h⟩
  obtain ⟨_,g⟩ := yes.choose_spec
  apply from_len_marker_eq_marker_list
  rw [position,dite_eq_left yes,(g.unique h).1]

theorem blank {w : Word Unit} (h : ¬∃ r t, Window w.length r t) :
    marker w = List.replicate w.length false := by
  have off : position w.length = none := dite_eq_right h
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [marker,Advice.from_len_marker,Advice.from_marker,off]

private abbrev scan : FiniteStateTransducer Bool (Fin 5) where
  Q := Fin 5
  q0 := 0
  δ q b := if q = 0 then 1 else if q.val ≤ 2 then (if b then 3 else 2) else 4
  f := id

private def emit (i : Fin 5) : Word (Unit × Bool) :=
  if i = 3 then [((),true),((),false),((),false)]
  else if i = 2 then List.replicate 3 ((),false) else [((),false)]

private def prep : TwoStageAdvice Unit (Fin 5) := ⟨_,Clock.ca Unit,scan⟩

private def train (r m : ℕ) : Word (Fin 5) :=
  List.replicate r 4 ++ 3 :: List.replicate m 2

private theorem scanned (u : Word Bool) (m : ℕ) :
    scan.scanr (u ++ true :: (List.replicate m false ++ [true])) =
      train u.length m ++ [1] := by
  open FiniteStateTransducer in
  have gap (k : ℕ) :
      (scan.scanr_reduce (List.replicate k false ++ [true]) = 1 ∨
        scan.scanr_reduce (List.replicate k false ++ [true]) = 2) ∧
      scan.scanr (List.replicate k false ++ [true]) = List.replicate k 2 ++ [1] := by
    induction k with
    | zero => exact ⟨.inl rfl,rfl⟩
    | succ k ih =>
      rw [List.replicate_succ,List.cons_append,scanr_cons,scanr_reduce_cons,ih.2,
        List.replicate_succ]
      rcases ih.1 with h|h <;> rw [h] <;> exact ⟨.inr rfl,rfl⟩
  suffices (scan.scanr_reduce (u ++ true :: (List.replicate m false ++ [true])) = 3 ∨
      scan.scanr_reduce (u ++ true :: (List.replicate m false ++ [true])) = 4) ∧
      scan.scanr (u ++ true :: (List.replicate m false ++ [true])) =
      train u.length m ++ [1] from this.2
  induction u with
  | nil =>
    rw [List.nil_append,FiniteStateTransducer.scanr_reduce_cons,FiniteStateTransducer.scanr_cons,
      (gap m).2]
    rcases (gap m).1 with h|h <;> rw [h] <;> exact ⟨.inl rfl,rfl⟩
  | cons a u ih =>
    rw [List.cons_append,FiniteStateTransducer.scanr_reduce_cons,FiniteStateTransducer.scanr_cons,ih.2]
    rcases ih.1 with h|h <;> rw [h] <;> exact ⟨.inr rfl,rfl⟩

private theorem prepared {v : Word Unit} {r t} (size : v.length = t+1)
    (h : Consecutive Pulse r t) :
    prep.advice v = train r (t-r-1) ++ [1] := by
  have ne := List.ne_nil_of_length_pos (show 0 < v.length by omega)
  let u := (Clock.ca Unit).trace_rt v
  have length : u.length = t+1 := (trace_rt_len ..).trans size
  have atIndex (i) (hi : i < u.length) : u[i] = true ↔ Pulse i := by
    simp [u,trace_rt,Clock.emits v ne]
  have lt := h.lt
  have cut : (u.drop (r+1)).take (t-r-1) = List.replicate (t-r-1) false := by
    apply List.ext_getElem (by simp;omega)
    intro j _ hj
    rw [List.getElem_take,List.getElem_drop,List.getElem_replicate]
    exact Bool.eq_false_iff.mpr (mt (atIndex _ _).mp
      (h.gap _ (by omega) (by rw [List.length_replicate] at hj;omega)))
  have endPart : u.drop (r+1) = List.replicate (t-r-1) false ++ [true] := by
    rw [← cut,← List.take_append_drop (t-r-1) (u.drop (r+1))]
    simp only [List.drop_drop,show r+1+(t-r-1) = t by omega]
    have last : u.drop t = [true] := by
      rw [List.drop_eq_getElem_cons (by omega),List.drop_of_length_le (by omega),
        (atIndex _ _).mpr h.right]
    rw [last,List.take_append_of_le_length (by simp;omega),List.take_take,min_self]
  have all : u = u.take r ++ true :: (List.replicate (t-r-1) false ++ [true]) := by
    conv_lhs => rw [← List.take_append_drop r u]
    rw [List.drop_eq_getElem_cons (by omega),endPart,(atIndex _ _).mpr h.left]
  change scan.scanr u = _
  rw [all,scanned,List.length_take_of_le (by omega)]

private theorem expanded {w : Word Unit} {r t} (h : Window w.length r t) :
    (train r (t-r-1)).flatMap emit = marker.retainInput w := by
  have zeros (k : ℕ) :
      (List.replicate k 4).flatMap emit = List.replicate k ((),false) ∧
      (List.replicate k 2).flatMap emit = List.replicate (3*k) ((),false) := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      simp only [List.replicate_succ,List.flatMap_cons,ih.1,ih.2,Nat.mul_succ]
      exact ⟨rfl,rfl⟩
  rw [train,List.flatMap_append,List.flatMap_cons,(zeros _).1,(zeros _).2,
    Advice.retainInput_apply,marked h]
  let tail := 3*(t-r-1)+2
  change List.replicate r ((),false) ++ ((),true) :: List.replicate tail ((),false) = _
  have size := h.times
  apply List.ext_getElem (by simp [marker_list_len,tail];omega)
  intro i hi hj
  apply Prod.ext (Subsingleton.elim ..)
  rw [List.getElem_zip]
  rcases lt_trichotomy i r with lt|rfl|gt
  · rw [List.getElem_append_left (by simp [lt]),List.getElem_replicate]
    simp [marker_list,show i ≠ r by omega]
  · rw [List.getElem_append_right (by simp)]
    simp [marker_list]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i-r ≠ 0 by omega)
    rw [List.getElem_append_right (by simp;omega)]
    simp [hj,marker_list,show i ≠ r by omega]

/-- No extra labels. One projection-independent table handles all finite targets. -/
theorem compiler :
    ∃ T : Table (Option Unit) (Option (Unit × Bool)), ∀ (β : Type) [Alphabet β],
      PreservesRtEndpointOn marker.retainInput (fun _ => True) (T.compile (β := β)) := by
  obtain ⟨U,_,pre⟩ := (show prep.advice.IsTwoStageAdvice from ⟨prep,rfl⟩).centered
  obtain ⟨V,long⟩ := Chunks.expanded_table (q := 6) emit (by decide)
  let T := U.comp V
  refine ⟨((Selector.earlier Unit).comp T).guarded (Selector.active Unit) (fun a => (a,false)),?_⟩
  intro β _ C w _ ne
  rw [Table.guarded_trace]
  split
  next hit =>
    obtain ⟨r,t,h⟩ := (Selector.fires w ne).mp hit
    have lt := h.times
    let v := w.take (t+1)
    have size : v.length = t+1 := List.length_take_of_le (by omega)
    have ok := pre β (V.compile C) v trivial (List.ne_nil_of_length_pos (by omega))
    rw [size,Nat.add_sub_cancel,prepared size h.1.1] at ok
    have same := expanded h
    obtain ⟨b,pos,len⟩ := h.aligned
    have total : ((train r (t-r-1)).flatMap emit).length = 6*b := by
      rw [same,advice_len,len]
    have run := long β C (train r (t-r-1)) 1 b pos total rfl
    rw [same,← len,train,List.length_append,List.length_cons,List.length_replicate,
      List.length_replicate,show r+(t-r-1+1) = t by omega] at run
    rw [← (Table.comp_hom _ _ _).some.trace_eq,Selector.selected _ _ ne h,
      trace_eq_comp,← Int.natCast_zero,LocalHorizon.comp_eq_take_of_cone _ w t 0 (t+1) (by omega)]
    exact (congrFun ((Table.comp_hom V C U).some.trace_eq _) _).symm.trans (ok.trans run)
  next miss =>
    rw [Advice.retainInput_apply,blank (mt (Selector.fires w ne).mpr miss)]
    have eq : w.map (fun a => (a,false)) = w ⨂ List.replicate w.length false := by
      apply List.ext_getElem (by simp)
      intro i _ _
      simp
    rw [eq]

end Unlifted
end CellularAutomata.UniformLocal
