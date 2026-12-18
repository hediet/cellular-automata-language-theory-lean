import CellularAutomata.proofs.uniform_local.pace.marked_votes
import CellularAutomata.proofs.advice_theory.chunks.menu
import CellularAutomata.proofs.constructions.right_quotient_rt

/-!
# Exact lists for bounded continuations

Test each fixed continuation by a right quotient. A delayed marker
enforces the slope separately for each test. The number of machines
depends on the cutoff, but the number of distinct answers does not.
-/

namespace CellularAutomata.UniformLocal.Pace

open CellAutomaton

variable {α β X Y : Type} {A : Advice α β} {c K : ℕ}

namespace Votes

private def later (C : CArtTransducer X Bool) : CArtTransducer X Bool where
  Q := C.Q × Bool
  embed a := (C.embed a,false)
  δ l m r := (C.δ l.1 m.1 r.1,C.project m.1)
  project := Prod.snd

def delay (C : CArtTransducer X Bool) : ℕ → CArtTransducer X Bool
  | 0 => C
  | n+1 => later (delay C n)

theorem delay_at (C : CArtTransducer X Bool) (w : Word X) (d t : ℕ) :
    (delay C d).trace w t = (decide (d ≤ t) && C.trace w (t-d)) := by
  have same (D : CArtTransducer X Bool) (s : ℕ) (i : ℤ) :
      ((later D).nextt w s i).1 = D.nextt w s i := by
    induction s generalizing i with
    | zero => rfl
    | succ s ih =>
      rw [nextt_succ,next_apply,nextt_succ,next_apply]
      change D.δ _ _ _ = _
      rw [ih,ih,ih]
  induction d generalizing t with
  | zero => simp [delay]
  | succ d ih =>
    cases t with
    | zero => rfl
    | succ t =>
      rw [delay,trace_eq_comp,comp_apply,nextt_succ,next_apply]
      change (delay C d).project (((later (delay C d)).nextt w t 0).1) = _
      rw [same,← comp_apply,← trace_eq_comp,ih]
      simp

theorem observe (D : CArtTransducer X Y) (w : Word X) {k : ℕ} (pos : 0 < k) :
    D.trace w (k-1) = D.trace (w.take k) (k-1) := by
  rw [trace_eq_comp,trace_eq_comp,← Int.natCast_zero]
  exact LocalHorizon.comp_eq_take_of_cone _ _ _ _ _ (by omega)

theorem menu_bound (h : A.HasPrefixMenu K c) (D : CArtTransducer (α × β) Y)
    [Alphabet Y] (p : Word α) {k : ℕ} (pos : 0 < k) (b : Finset Y)
    (real : ∀ y ∈ b, ∃ s : Word α, k+c*s.length ≤ p.length ∧
      D.trace (A.retainInput (p ++ s)) (k-1) = y) : b.card ≤ K := by
  obtain ⟨m,size,hit⟩ := h p
  apply le_trans _ size
  let f := fun u : Word β => D.trace ((p.take k) ⨂ (u.take k)) (k-1)
  apply le_trans _ (Finset.card_image_le (s := m) (f := f))
  apply Finset.card_le_card
  intro y hy
  obtain ⟨s,le,rfl⟩ := real y hy
  obtain ⟨u,mem,⟨v,eq⟩,len⟩ := hit s
  refine Finset.mem_image.mpr ⟨u,mem,?_⟩
  rw [observe D (A.retainInput _) pos,Advice.retainInput_apply,← eq,List.zip_eq_zipWith,
    List.take_zipWith,List.take_append_of_le_length (by omega),
    List.take_append_of_le_length (by omega)]
  rfl

variable [Alphabet Y]

theorem prod_trace [Alphabet X] (f : X → CArtTransducer α Y) (w : Word α) (t : ℕ) (x : X) :
    (ProdCA f).trace w t x = (f x).trace w t := by
  rw [trace_eq_comp,ProdCA.comp,trace_eq_comp]

variable [Alphabet α] [Alphabet β]

private theorem fixed (cl : A.rt_closed) (D : CArtTransducer (α × β) Y)
    (s : Word α) (y : Y) :
    ∃ R : CA_rt (α × Bool), ∀ (p : Word α) (k : ℕ), 0 < k → k ≤ p.length →
      (R.trace (mark p k) (p.length-1) = true ↔
        D.trace (A.retainInput (p ++ s)) (k-1) = y) := by
  let E := marked D (Prod.fst : α × Bool → α) Prod.snd
  let test := toRtCa (E.map_project fun z => decide (z = y))
  let H := cl (α × Bool) Prod.fst
  refine ⟨(H.map test).rightQuotientWord (mark s 0),fun p k pos le => ?_⟩
  rw [← length_mark p k,trace_L,CA_rt.rightQuotientWord_spec,H.spec]
  let w := mark p k ++ mark s 0
  have tag : (w.map Prod.snd).take w.length = marker_list w.length k := by
    rw [List.take_of_length_le (by simp)]
    simp only [w,List.map_append,bits,List.length_append,length_mark,marker_list,
      List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [show p.length+i+1 ≠ k by omega]
  have hit := marked_at A D Prod.fst Prod.snd w pos (by simp [w];omega) le_rfl tag
  rw [List.take_of_length_le (advice_len ..).le,show w.map Prod.fst = p ++ s by simp [w]] at hit
  let v := (A.lift (Prod.fst : α × Bool → α)).retainInput w
  change (E.map_project fun z => decide (z = y)).trace v (v.length-1) = true ↔ _
  rw [trace_of_map_project,Function.comp_apply,show v.length = w.length from advice_len ..,
    hit,decide_eq_true_eq]

end Votes

open Votes

variable [Alphabet α] [Alphabet β]

theorem short_lists (cl : A.rt_closed) (h : A.HasPrefixMenu K c)
    (g : ℕ) (Y : Type) [Alphabet Y] (D : CArtTransducer (α × β) Y) :
    ∃ M : CArtTransducer (α × Bool) (Finset Y), ∀ (p : Word α) (k : ℕ),
      0 < k → k ≤ p.length →
      let answers := M.trace (mark p k) (p.length-1)
      answers.card ≤ K ∧ ∀ y, y ∈ answers ↔ ∃ s : Word α, s.length ≤ g ∧
        k+c*s.length ≤ p.length ∧ D.trace (A.retainInput (p ++ s)) (k-1) = y := by
  classical
  let S := {s : Word α // s.length ≤ g}
  let _ : Fintype S := (List.finite_length_le _ g).fintype
  let _ : Inhabited S := ⟨⟨[],by simp⟩⟩
  choose R ok using fun s : S => fun y => fixed cl D s.val y
  let C := ProdCA fun s : S =>
    delay (gate α) (c*s.val.length) ⨂ ProdCA fun y => (R s y).toCellAutomaton
  let M := C.map_project fun a => Finset.univ.filter fun y => ∃ s, (a s).1 = true ∧ (a s).2 y = true
  refine ⟨M,fun p k pos le => ?_⟩
  have mem (y) : y ∈ M.trace (mark p k) (p.length-1) ↔ ∃ s : Word α, s.length ≤ g ∧
      k+c*s.length ≤ p.length ∧ D.trace (A.retainInput (p ++ s)) (k-1) = y := by
    rw [trace_of_map_project,Function.comp_apply,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    simp only [C,prod_trace,ca_zip_trac,delay_at,gate_at p pos le,Bool.and_eq_true,
      decide_eq_true_eq,show ∀ s, _ from fun s => ok s y p k pos le]
    exact ⟨fun ⟨s,⟨_,_⟩,eq⟩ => ⟨s.val,s.property,by omega,eq⟩,
      fun ⟨s,hg,room,eq⟩ => ⟨⟨s,hg⟩,by dsimp;omega,eq⟩⟩
  refine ⟨menu_bound h D p pos _ (fun y hy => ?_),mem⟩
  obtain ⟨s,_,rest⟩ := (mem y).mp hy
  exact ⟨s,rest⟩

end CellularAutomata.UniformLocal.Pace
