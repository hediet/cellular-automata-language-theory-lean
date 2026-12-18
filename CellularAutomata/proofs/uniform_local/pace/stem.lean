import CellularAutomata.proofs.uniform_local.pace.arrival
import CellularAutomata.proofs.uniform_local.pace.pins

/-!
# A single table on an input stem predicts every short extension

Leave at most two extra frames at the seam of the folded arrival clock.
No descent is needed for the empty continuation. Once inside, a left
descent stops just above any requested prefix length.
-/

namespace CellularAutomata.UniformLocal.Pace

open Diagonal (Stored frame frame_bounds budget search_spec length_unpack)
open Motion (arrival)

variable {α β : Type} (T : Table (Option α) (Option β))
    {w u : Word α} {v : Word β} {t n d r D : ℕ} {p : ℤ} {i : T.Slot}

theorem run_before (pre : w <+: u) (inside : frame t p < w.length) :
    T.run u t p = T.run w t p := by
  obtain ⟨s,rfl⟩ := pre
  apply UnitRate.local_run
  intro j lo hi
  rw [word_to_config_apply,word_to_config_apply]
  unfold frame at inside
  simp only [List.length_append]
  split_ifs <;> first | rfl | omega | rw [List.getElem_append_left (by omega)]

theorem same_run (pre : w <+: u) (inside : t+p.natAbs < w.length) :
    T.run u t p = T.run w t p :=
  run_before T pre ((frame_bounds ..).1.trans_lt inside)

variable [Alphabet α] [Alphabet β]

private theorem pull (inside : arrival t p < w.length) (hit : Stored T w t p i v)
    (long : (2*budget T+1)*d < v.length) (early : frame t p+2 ≤ n+d) :
    ∃ s q j y, arrival s q < n ∧ Stored T w s q j y ∧ y <+: v ∧
      v.length ≤ y.length+(2*budget T+1)*d := by
  induction d generalizing t p i v with
  | zero =>
    have := frame_bounds t p
    exact ⟨_,_,_,_,by omega,hit,List.prefix_rfl,by simp⟩
  | succ d ih =>
    let C : CArtTransducer α (T.Slot → Unit) :=
      ⟨Unit,fun _ _ _ => (),fun _ => (),fun _ _ => ()⟩
    obtain ⟨x,ref,eq⟩ := search_spec T C w inside hit
    have len := congrArg List.length eq
    rw [List.length_append] at len
    have bound := length_unpack ((Diagonal.search T C).comp w t p i).2
    rw [Nat.mul_succ] at long ⊢
    cases key : ((Diagonal.search T C).comp w t p i).1 with
    | none =>
      rw [key,Option.elim_none] at ref
      rw [ref,List.length_nil] at len
      omega
    | some a =>
      rw [key,Option.elim_some] at ref
      obtain ⟨s,q,j,_,le,gap,_,prev⟩ := ref
      obtain ⟨s',q',j',y,ok,stored,pre,wide⟩ :=
        ih (le.trans_lt inside) prev (by omega) (by omega)
      exact ⟨_,_,_,_,ok,stored,pre.trans ⟨_,eq⟩,by omega⟩

def slope := 2*(2*budget T+1)

theorem on_stem {B : Advice α β} (cover : T.Covers B) (cost : Bounds T D)
    (pre : w <+: u) (pos : 0 < r) (paid : r+slope T*(u.length-w.length) ≤ w.length) :
    ∃ s q j h y, s + Int.natAbs q < w.length ∧ y <+: B u ∧
      r ≤ y.length ∧ y.length ≤ r + 2*D ∧ y.length ≤ h+1 ∧ Holds T w s q j h y := by
  have wide := pre.length_le
  have ne := List.ne_nil_of_length_pos (show 0 < u.length by omega)
  obtain ⟨t,p,inside,i,top⟩ := cover u ne
  change arrival t p < u.length at inside
  have start : Stored T u t p i (B u) := ⟨_,top,by omega⟩
  have stem : ∃ s q j v, arrival s q < w.length ∧ Stored T u s q j v ∧
      v <+: B u ∧ r ≤ v.length := by
    by_cases done : u.length = w.length
    · exact ⟨_,_,_,_,by omega,start,List.prefix_rfl,by rw [advice_len];omega⟩
    let d := u.length-w.length
    have allow : r+(2*budget T+1)*(2*d) ≤ w.length := by
      rwa [← Nat.mul_assoc,mul_comm _ 2]
    have endAt := frame_bounds t p
    obtain ⟨s,q,j,v,ok,prev,sub,size⟩ := pull T (d := 2*d) (n := w.length) inside start
      (by rw [advice_len];omega) (by unfold d;omega)
    rw [advice_len] at size
    exact ⟨_,_,_,_,ok,prev,sub,by omega⟩
  obtain ⟨s,q,j,v,ok,⟨h,hit,cap⟩,sub,len⟩ := stem
  unfold arrival at ok
  obtain ⟨s',q',j',e,y,le,lo,hi,left,right,part,depth,seen⟩ :=
    trim cost (w := u) (t := s) (p := q) (i := j) hit r len (by omega)
  have earlier : s' + q'.natAbs < w.length := by omega
  refine ⟨s',q',j',e,y,earlier,part.trans sub,left,right,by have := part.length_le;omega,?_⟩
  rwa [Holds,← same_run T pre earlier]

end CellularAutomata.UniformLocal.Pace
