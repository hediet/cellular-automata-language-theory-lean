import CellularAutomata.proofs.uniform_local.unlifted.windows
import CellularAutomata.proofs.uniform_local.centered.gates

/-!
# Selecting an earlier trace value without inspecting target states

The mirror track uses only finite control. Two extra registers carry
the outgoing and reflected target states. Their contents are irrelevant
when the corresponding control bit is off.
-/

namespace CellularAutomata.UniformLocal.Unlifted

open CellAutomaton
open scoped Fin.CommRing

namespace Selector

private structure Control (α : Type) where
  clock : (Clock.ca α).Q
  occupied : Bool
  phase : Fin 3
  box : Box Unit
  deriving DecidableEq, Fintype, Inhabited

variable {α β X : Type}

private def edge (l m : Control α) := !l.occupied && m.occupied

private def signal (b : Bool) (x : X) := if b then some x else none

private def tick (l m r : Control α) : Control α :=
  let clock := (Clock.ca α).δ l.clock m.clock r.clock
  ⟨clock,m.occupied,m.phase+1,
    if edge l m then Box.send (signal ((Clock.ca α).project clock) ()) m.box r.box
    else Box.move l.box m.box r.box⟩

variable [Alphabet α]

private abbrev table (α : Type) [Alphabet α] : Table (Option α) (Option α) where
  Control := Control α
  Slot := Fin 3
  start a := (⟨(Clock.ca α).embed a,a.isSome,0,Box.empty⟩,fun _ => .leaf (.inl a))
  step d :=
    let reg := fun i j => Term.leaf (.inr (i,j))
    let raw := Term.node (reg 0 0) (reg 1 0) (reg 2 0)
    (tick (d 0) (d 1) (d 2),fun i =>
      if i = 0 then raw
      else if i = 1 then
        if edge (d 0) (d 1) then raw else reg 0 1
      else if edge (d 0) (d 1) then reg 2 2
      else if (d 0).box.wait && (d 0).box.out.isSome then reg 0 1 else reg 2 2)
  read _ := .leaf (.inr 2)

private def unpack (s : (table α).Cell X) : Box X :=
  ⟨s.1.box.mirror,s.1.box.wait,s.1.box.out.map (fun _ => s.2 1),
    s.1.box.back.map (fun _ => s.2 2)⟩

private theorem move (l m r : (table α).Cell X) (away : edge l.1 m.1 = false) (a : X) :
    unpack (α := α) (tick l.1 m.1 r.1, fun i : Fin 3 =>
      if i = 0 then a else if i = 1 then l.2 1
      else if l.1.box.wait && l.1.box.out.isSome then l.2 1 else r.2 2) =
      Box.move (unpack l) (unpack m) (unpack r) := by
  simp only [unpack,tick,away,Bool.false_eq_true,ite_false,Box.move]
  cases l.1.box.wait <;> cases l.1.box.out <;> rfl

variable (C : CArtTransducer α β) (w : Word α)

private abbrev cell (t : ℕ) (p : ℤ) : (table α).Cell C.Q :=
  ((table α).compile C).nextt w t p

private theorem tracks (t : ℕ) (p : ℤ) :
    (cell C w t p).1.clock = (Clock.ca α).nextt w t p ∧
    (cell C w t p).1.occupied = (word_to_config w p).isSome ∧
    (cell C w t p).1.phase = t ∧
    (cell C w t p).2 0 = C.nextt w t p := by
  induction t generalizing p with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    rw [cell,nextt_succ,next_apply,nextt_succ,next_apply,nextt_succ,next_apply]
    rw [← (ih (p-1)).1,← (ih p).1,← (ih (p+1)).1,← (ih (p-1)).2.2.2,
      ← (ih p).2.2.2,← (ih (p+1)).2.2.2]
    exact ⟨rfl,(ih p).2.1,by rw [Nat.cast_succ,← (ih p).2.2.1];rfl,rfl⟩

private def input (t : ℕ) := signal ((Clock.ca α).trace w t) (C.nextt w t 0)

variable (ne : w ≠ [])
include ne

private theorem origin (t : ℕ) (p : ℤ) :
    edge (cell C w t (p-1)).1 (cell C w t p).1 = true ↔ p = 0 := by
  have := List.length_pos_of_ne_nil ne
  rw [edge,(tracks C w _ _).2.1,(tracks C w _ _).2.1]
  simp only [word_to_config_apply]
  split_ifs <;> simp <;> omega

private theorem boxes (t p : ℕ) :
    unpack (cell C w t p) = Box.run (input C w) t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    let l := cell C w t (p-1)
    let m := cell C w t p
    let r := cell C w t (p+1)
    let raw := C.δ (l.2 0) (m.2 0) (r.2 0)
    have step : cell C w (t+1) p = (tick l.1 m.1 r.1,fun i : Fin 3 =>
        if i = 0 then raw
        else if i = 1 then if edge l.1 m.1 then raw else l.2 1
        else if edge l.1 m.1 then r.2 2
        else if l.1.box.wait && l.1.box.out.isSome then l.2 1 else r.2 2) := by
      rw [cell,nextt_succ,next_apply]
      refine Prod.ext rfl ?_
      funext i
      change Fin 3 at i
      fin_cases i
      · rfl
      · change Term.plug C _ (if edge l.1 m.1 then _ else _) = if edge l.1 m.1 then _ else _
        rw [apply_ite (Term.plug C _)]
        rfl
      · change Term.plug C _ (if edge l.1 m.1 then _ else if _ then _ else _) =
          if edge l.1 m.1 then _ else if _ then _ else _
        rw [apply_ite (Term.plug C _),apply_ite (Term.plug C _)]
        rfl
    have atEdge : edge l.1 m.1 = true ↔ p = 0 := by simpa [l,m] using origin C w ne t p
    rw [step]
    cases p with
    | zero =>
      have cl := (tracks C w (t+1) 0).1
      have val := (tracks C w (t+1) 0).2.2.2
      rw [Int.natCast_zero] at step
      rw [step] at cl val
      rw [Box.run,← ih 0,← ih 1]
      simp only [unpack,tick,atEdge.mpr rfl,ite_true,input,trace_eq_comp,comp_apply,
        ← cl,← val,Box.send,signal]
      split <;> rfl
    | succ p =>
      have away := Bool.eq_false_iff.mpr (mt atEdge.mp (Nat.succ_ne_zero _))
      simp only [away,Bool.false_eq_true,ite_false]
      rw [move l m r away,Box.run,← ih p,← ih (p+1),← ih (p+2)]
      simp only [l,m,r,show (↑(p+1:ℕ):ℤ)-1 = p by omega,show (↑(p+1:ℕ):ℤ)+1 = ↑(p+2:ℕ) by omega]

private theorem result (n : ℕ) :
    let s := cell C w n 0
    let flag := decide (s.1.phase.val = 0) && s.1.box.back.isSome
    (flag = true ↔ ∃ r t, Window n r t) ∧
    ∀ r t, Window n r t → s.2 2 = C.nextt w t 0 := by
  have fires (t) : Box.on (input C w) t ↔ Pulse t := by
    simp [Box.on,input,signal,Clock.emits w ne]
  have off : input C w 0 = none := by
    simp [input,signal,Clock.emits w ne,show ¬ Pulse 0 from fun h => (pulse_pos h).false]
  have h := Box.delivery (input C w) off n
  rw [show Box.on (input C w) = Pulse from funext fun t => propext (fires t),
    ← boxes C w ne n 0] at h
  simp only [unpack,Int.natCast_zero] at h
  simp only [(tracks C w _ _).2.2.1,Fin.val_natCast,Bool.and_eq_true,decide_eq_true_eq]
  cases eq : (cell C w n 0).1.box.back with
  | none =>
    simp only [eq,Option.map_none] at h
    exact ⟨⟨by simp,by rintro ⟨r,t,g⟩; exact (h _ _ g.1).elim⟩,
      fun _ _ g => (h _ _ g.1).elim⟩
  | some u =>
    simp only [eq,Option.map_some] at h
    obtain ⟨r,t,due,msg⟩ := h
    refine ⟨⟨fun h => ⟨r,t,due,h.1⟩,by rintro ⟨_,_,g⟩; exact ⟨g.2,rfl⟩⟩,?_⟩
    intro a b g
    have same := (g.unique ⟨due,g.2⟩).2
    rw [same]
    simpa [input,signal,Clock.emits w ne,due.1.right] using msg.symm

private def flag (α : Type) [Alphabet α] : CArtTransducer α Bool :=
  { (table α).compile (Clock.ca α) with
    project := fun s => decide (s.1.phase.val = 0) && s.1.box.back.isSome }

variable (α) in
def active : CArtTransducer α Bool := (saveOne α Bool).compile (flag α)

variable (α) in
def earlier := (table α).speed 1

theorem fires :
    (active α).trace w (w.length-1) = true ↔ ∃ r t, Window w.length r t := by
  have pos := List.length_pos_of_ne_nil ne
  rw [active,saveOne_trace _ _ _ (by omega),Nat.sub_add_cancel pos]
  exact (result (Clock.ca α) w ne _).1

theorem selected {r t} (h : Window w.length r t) :
    ((earlier α).compile C).trace w (w.length-1) = C.trace w t := by
  have pos := List.length_pos_of_ne_nil ne
  rw [earlier,Table.speed_trace _ _ _ _ _ (by omega),Nat.sub_add_cancel pos]
  exact congrArg C.project ((result C w ne _).2 r t h)

end Selector
end CellularAutomata.UniformLocal.Unlifted
