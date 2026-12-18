import CellularAutomata.proofs.uniform_local.pace.arrival
import CellularAutomata.proofs.advice_theory.chunks.guesses

/-!
# Collecting all commands of a frame

Union along the two incoming diagonals. The negative half of frame `j`
arrives at time `j+1`, so a one-letter backward lookahead aligns it.
The final frame has no negative half inside the deadline.
-/

namespace CellularAutomata.UniformLocal.Diagonal

open CellAutomaton FiniteStateTransducer
open Motion (arrival)

variable {α Y : Type} [Alphabet Y] (D : CArtTransducer α (Finset Y))

private abbrev Pair (Y : Type) := Finset Y × Finset Y

private def collect : CArtTransducer α (Pair Y) where
  Q := D.Q × Pair Y × Finset Y
  embed a :=
    let s := D.embed a
    (s,(D.project s,D.project s),∅)
  δ l m r :=
    let s := D.δ l.1 m.1 r.1
    (s,(D.project s ∪ r.2.1.1,D.project s ∪ l.2.1.2),l.2.1.2)
  project s := (s.2.1.1,s.2.2)

variable (w : Word α)

private theorem raw (t : ℕ) (p : ℤ) : ((collect D).nextt w t p).1 = D.nextt w t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    change D.δ _ _ _ = _
    rw [ih,ih,ih]

private def half (r : Bool) (t : ℕ) (p : ℤ) : Finset Y :=
  let pair := ((collect D).nextt w t p).2.1
  if r then pair.1 else pair.2

private theorem extend (r : Bool) (t : ℕ) (p : ℤ) :
    half D w r (t+1) p =
      D.comp w (t+1) p ∪ half D w r t (if r then p+1 else p-1) := by
  have current : D.comp w (t+1) p = D.project (D.δ
      (((collect D).nextt w t (p-1)).1) (((collect D).nextt w t p).1)
      (((collect D).nextt w t (p+1)).1)) := by rw [raw,raw,raw,comp_apply,nextt_succ,next_apply]
  rw [current]
  conv_lhs => unfold half;rw [nextt_succ,next_apply]
  cases r <;> rfl

private theorem half_spec (r : Bool) (t : ℕ) (p : ℤ) (y : Y) :
    y ∈ half D w r t p ↔ ∃ s ≤ t, y ∈ D.comp w s (if r then p+(t:ℤ)-s else p-t+s) := by
  induction t generalizing p with
  | zero =>
    cases r <;> simp [half,collect,embed_config,comp_apply]
  | succ t ih =>
    rw [extend,Finset.mem_union,ih]
    have eq (s : ℕ) :
        (if r then (if r then p+1 else p-1)+(t:ℤ)-s else (if r then p+1 else p-1)-t+s) =
          (if r then p+↑(t+1 : ℕ)-s else p-↑(t+1 : ℕ)+s) := by
      cases r <;> simp <;> omega
    simp only [eq]
    constructor
    · rintro (now|⟨s,le,prev⟩)
      · exact ⟨t+1,le_rfl,by simpa⟩
      · exact ⟨s,by omega,prev⟩
    · rintro ⟨s,le,h⟩
      rcases eq_or_lt_of_le le with rfl|lt
      · left;simpa using h
      · exact .inr ⟨s,by omega,h⟩

def tape (i : ℕ) :=
  ((collect D).trace w i).1 ∪
    if i+1 < w.length then ((collect D).trace w (i+1)).2 else ∅

theorem mem_tape {i : ℕ} (inside : i < w.length) (y : Y) :
    y ∈ tape D w i ↔ ∃ t p, arrival t p < w.length ∧ frame t p = i ∧ y ∈ D.comp w t p := by
  unfold tape
  have late : ((collect D).trace w (i+1)).2 = half D w false i (-1) := by
    rw [trace_eq_comp,comp_apply,nextt_succ,next_apply]
    rfl
  rw [late,trace_eq_comp,comp_apply]
  change y ∈ half D w true i 0 ∪ (if i+1 < w.length then half D w false i (-1) else ∅) ↔ _
  have delayed : y ∈ (if i+1 < w.length then half D w false i (-1) else ∅) ↔
      i+1 < w.length ∧ y ∈ half D w false i (-1) := by split <;> simp_all
  rw [Finset.mem_union,delayed,half_spec,half_spec]
  simp only [ite_true,Bool.false_eq_true,ite_false,zero_add]
  unfold arrival frame
  constructor
  · rintro (⟨s,le,h⟩|⟨_,s,le,h⟩)
    · exact ⟨s,(i:ℤ)-s,by omega,by omega,h⟩
    · exact ⟨s,-1-(i:ℤ)+s,by omega,by omega,h⟩
  · rintro ⟨s,p,le,eq,h⟩
    by_cases right : 0 ≤ p
    · exact .inl ⟨s,by omega,by rwa [show (i:ℤ)-s = p by omega]⟩
    · exact .inr ⟨by omega,s,by omega,by rwa [show -1-(i:ℤ)+s = p by omega]⟩

private def align (Y : Type) [Alphabet Y] : FiniteStateTransducer (Pair Y) (Finset Y) where
  Q := Pair Y
  q0 := (∅,∅)
  δ q x := (x.1 ∪ q.2,x.2)
  f := Prod.fst

private theorem aligned (n : ℕ) (g : ℕ → Pair Y) :
    (align Y).scanr ((List.range n).map g) =
      (List.range n).map (fun i => (g i).1 ∪ if i+1 < n then (g (i+1)).2 else ∅) := by
  apply List.ext_getElem (by simp [scanr,scanr_q_len])
  intro i hi _
  let l := (List.range n).map g
  have idx : i < l.length := by simpa [scanr,scanr_q_len,l] using hi
  refine (scanr_get'_eq1 (M := align Y) l ⟨i,idx⟩).trans ?_
  rw [List.getElem_map,List.getElem_range]
  change l[i].1 ∪ ((align Y).scanr_reduce (l.drop (i+1))).2 = _
  have at_i (j : ℕ) (hj : j < l.length) : l[j] = g j := by simp [l]
  rw [at_i]
  by_cases next : i+1 < n
  · have h : i+1 < l.length := by simpa [l]
    rw [ite_eq_left next,List.drop_eq_getElem_cons h,scanr_reduce_cons,at_i]
    rfl
  · rw [ite_eq_right next,List.drop_eq_nil_of_le (by simp [l];omega)]
    rfl

variable [Alphabet α]

theorem tape_two : ∃ B : Advice α (Finset Y), Nonempty B.IsTwoStageAdvice ∧
    ∀ w, B w = (List.range w.length).map (tape D w) := by
  let U : TwoStageAdvice α (Finset Y) := ⟨_,collect D,align Y⟩
  exact ⟨U.advice,⟨U,rfl⟩,fun w => aligned w.length ((collect D).trace w)⟩

end CellularAutomata.UniformLocal.Diagonal
