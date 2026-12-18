import CellularAutomata.proofs.uniform_local.pace.votes
import CellularAutomata.proofs.advice_theory.packet_restarts.regroup

/-!
# A short list for a marked observation

Use the extra input bit to latch an arbitrary projection at the marked
tick. Every longer affordable prefix now votes for the same value. The
reader works on the marked stem, with neither the advice nor its suffix.
-/

namespace CellularAutomata.UniformLocal.Pace

open CellAutomaton PacketRestarts

variable {α β X Y : Type}

namespace Votes

def mark (p : Word α) (k : ℕ) := p ⨂ marker_list p.length k

@[simp] theorem length_mark (p : Word α) (k : ℕ) : (mark p k).length = p.length := by
  simp [mark,marker_list_len]

@[simp] theorem raw (p : Word α) (k : ℕ) : (mark p k).map Prod.fst = p :=
  List.map_fst_zip (by simp [marker_list_len])

@[simp] theorem bits (p : Word α) (k : ℕ) : (mark p k).map Prod.snd = marker_list p.length k :=
  List.map_snd_zip (by simp [marker_list_len])

variable [Alphabet X] [Alphabet Y]

private def pulse (D : CArtTransducer X Y) (flag : X → Bool) : CArtTransducer X (Option Y) :=
  (ca_trace_id (Option X) ⨂ D).map_project fun z =>
    if z.1.any flag then some z.2 else none

private def save (D : CArtTransducer X Y) (flag : X → Bool) : CArtTransducer X Y :=
  (hold (pulse D flag)).map_project (·.getD default)

private theorem saved (D : CArtTransducer X Y) (flag : X → Bool) (w : Word X) {k : ℕ}
    (pos : 0 < k) (le : k ≤ w.length) (tag : w.map flag = marker_list w.length k) :
    (save D flag).trace w (w.length-1) = D.trace w (k-1) := by
  have one (t : ℕ) : (pulse D flag).comp w t ↑(0 : ℕ) =
      if t = k-1 then some (D.trace w (k-1)) else none := by
    change (pulse D flag).trace w t = _
    rw [pulse,trace_of_map_project,Function.comp_apply,ca_zip_trac,
      ca_trace_id_trace_eq,config_to_trace]
    by_cases inWord : t < w.length
    · have atTick := congrArg (fun v => v[t]?) tag
      have bit : flag w[t] = (t+1 == k) := by
        simpa only [marker_list,List.getElem?_map,List.getElem?_range inWord,
          List.getElem?_eq_getElem inWord,Option.map_some,Option.some.injEq] using atTick
      rw [word_to_config_natcast_eq inWord]
      simp only [Option.any_some,bit,beq_iff_eq,show t+1 = k ↔ t = k-1 by omega]
      split
      next eq => rw [eq]
      · rfl
    · simp [word_to_config,inWord,show t ≠ k-1 by omega]
  rw [save,trace_eq_comp,comp_of_map_project,← Int.natCast_zero,hold_at _ w _ _ _ one,
    ite_eq_left (by omega),Option.getD_some]

end Votes

open Votes

def MarkedLists (A : Advice α β) (c b K : ℕ) : Prop :=
  ∀ (Y : Type) [Alphabet Y] (D : CArtTransducer (α × β) Y),
    ∃ M : CArtTransducer (α × Bool) (Finset Y), ∀ (p : Word α) (k : ℕ),
      0 < k → k ≤ p.length →
      let answers := M.trace (mark p k) (p.length-1)
      answers.card ≤ K ∧ ∀ s : Word α, p.length ≤ b*(p.length+1-(k+c*s.length)) →
        D.trace (A.retainInput (p ++ s)) (k-1) ∈ answers

variable [Alphabet α] [Alphabet β] {A : Advice α β}

theorem marked_lists (h : A.IsUniformlyLocallySimulatable) :
    ∃ c > 0, ∃ K, ∀ b, MarkedLists A c b (b*K) := by
  let B := A.lift (Prod.fst : α × Bool → α)
  have uniform : B.IsUniformlyLocallySimulatable :=
    (letterwise_simulatable (Prod.fst : α × Bool → α)).comp h
  obtain ⟨c,pos,K,all⟩ := frequent_lists uniform
  refine ⟨c,pos,K,fun b Y _ D => ?_⟩
  let strip := fun z : (α × Bool) × β => (z.1.1,z.2)
  let flag := fun z : (α × Bool) × β => z.1.2
  let E := save (D.map_embed (Option.map strip)) flag
  obtain ⟨M,out⟩ := all b Y E
  refine ⟨M,fun p k hk le => ?_⟩
  have ready := out (mark p k) (List.ne_nil_of_length_pos (by simp;omega))
  rw [length_mark] at ready
  refine ⟨ready.1,fun s room => ready.2 (mark s 0) _ ?_⟩
  let w := mark p k ++ mark s 0
  let v := B.retainInput w
  have len : v.length = p.length+s.length := by simp [v,w]
  have letters : w.map Prod.fst = p ++ s := by simp [w]
  have erase : v.map strip = A.retainInput (p ++ s) := by
    rw [← letters]
    apply List.ext_getElem (by simp [v])
    intro i _ _
    simp only [v,B,Advice.retainInput_apply,Advice.lift,List.getElem_map,List.getElem_zip,strip]
  refine ⟨Finset.Icc k (p.length-c*s.length),?_,fun r hr => ?_⟩
  · rw [Nat.card_Icc,length_mark,show p.length-c*s.length+1-k =
      p.length+1-(k+c*s.length) by omega]
    exact room
  obtain ⟨lower,higher⟩ := Finset.mem_Icc.mp hr
  have cut : (v.take r).length = r := List.length_take_of_le (by omega)
  have tags : (v.take r).map flag = marker_list (v.take r).length k := by
    rw [cut,List.map_take,show flag = Prod.snd ∘ Prod.fst from rfl,← List.map_map,
      show v.map Prod.fst = w from Advice.retainInput_fst ..]
    unfold w
    rw [List.map_append,bits,List.take_append_of_le_length (by rw [marker_list_len];omega),
      marker_list_take (by omega)]
  refine ⟨by omega,by simp;omega,?_⟩
  change E.trace (v.take r) (r-1) = _
  unfold E
  rw [← show (v.take r).length-1 = r-1 by rw [cut],
    saved _ _ _ hk (by omega) tags,map_embed_trace,List.map_take,erase,
    trace_eq_comp,trace_eq_comp,← Int.natCast_zero]
  exact (LocalHorizon.comp_eq_take_of_cone _ _ (k-1) 0 r (by omega)).symm

end CellularAutomata.UniformLocal.Pace
