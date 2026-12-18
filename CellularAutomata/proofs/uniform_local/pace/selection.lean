import CellularAutomata.proofs.uniform_local.pace.registers

/-!
# Selecting compatible observations

An index that predicts a transcript must answer every finite RT probe
on that transcript. The index can change arbitrarily from cut to cut.
No test for a correct prediction, or for the validity of a cut, is needed.

Remember the answer at the last split. A unanimous step needs no guess
and preserves this memory. At a split the memory tells us the answer,
so only a strictly smaller group of indices needs to predict the *old*
memory. That prediction is itself an RT probe on the transcript.
-/

namespace CellularAutomata.UniformLocal.Readers

open CellAutomaton

variable {X α Y I : Type}

theorem View.pull {f : Word α → α → Y} (h : View f) (π : X → α) :
    View (fun p a => f (p.map π) (π a)) := by
  obtain ⟨D,fin,C,d,read⟩ := h
  refine ⟨_,fin,C.map_embed (Option.map π),d,fun p a => ?_⟩
  simpa only [map_embed_trace,List.map_append,List.map_singleton,List.length_map]
    using read (p.map π) (π a)

def Predicts (π : X → α) (R : Word X → X → I → Prop) : Prop :=
  ∀ (Y : Type) [Alphabet Y] (f : Word X → X → Y), View f →
    ∃ g : Word α → α → I → Y, View g ∧
      ∀ p a i, R p a i → g (p.map π) (π a) i = f p a

namespace Predicts

variable [Alphabet X] [Alphabet α] [Alphabet Y]
  {π : X → α} {R : Word X → X → I → Prop}

private def split (s : Finset I) (v : I → Y) :=
  ∃ i ∈ s, ∃ j ∈ s, v i ≠ v j

open Classical in
private noncomputable def group (s : Finset I) (v : I → Y) (y : Y) :=
  if split s v then s.filter (fun i => v i = y) else ∅

private theorem smaller (s : Finset I) (v : I → Y) (y : Y) (h : split s v) :
    (group s v y).card < s.card := by
  rw [group,ite_eq_left h]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset ..,fun sub => ?_⟩
  obtain ⟨i,hi,j,hj,ne⟩ := h
  exact ne ((Finset.mem_filter.mp (sub hi)).2.trans (Finset.mem_filter.mp (sub hj)).2.symm)

private noncomputable def guess (s : Finset I) (v : I → Y) : Y :=
  if h : s.Nonempty then v h.choose else default

private theorem unanimous {s : Finset I} {v : I → Y} (h : ¬split s v)
    {i : I} (hi : i ∈ s) : guess s v = v i := by
  have ne : s.Nonempty := ⟨i,hi⟩
  rw [guess,dite_eq_left ne]
  exact Classical.byContradiction fun diff => h ⟨_,ne.choose_spec,i,hi,diff⟩

variable [Alphabet I]

open Classical in
private theorem reduce (h : Predicts π R) (f : Word X → X → Y) (seen : View f) (k : ℕ)
    (S : Word X → X → Finset I) (active : View S) :
    ∃ (Z : Type) (_ : Alphabet Z) (state : Word X → Z)
      (read : Word α → α → Finset I → Z → Z × Y), View read ∧
      ∀ p a, (S p a).card ≤ k → ((S p a).Nonempty → ∃ i ∈ S p a, R p a i) →
        let r := read (p.map π) (π a) (S p a) (state (p ++ [a]))
        r.1 = state p ∧ ((S p a).Nonempty → r.2 = f p a) := by
  induction k generalizing f S with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => (),_,
      View.letter.map (fun (_ : α) (_ : Finset I) (_ : Unit) => ((),(default : Y))),
      fun p a size _ => ⟨rfl,fun ne => ?_⟩⟩
    exact False.elim (Nat.not_lt.mpr size (Finset.card_pos.mpr ne))
  | succ k ih =>
    obtain ⟨g,raw,good⟩ := h Y f seen
    let v := fun (p : Word X) a => g (p.map π) (π a)
    let flag := fun p a => decide (split (S p a) (v p a))
    have flags : View flag := active.pair (raw.pull π) (fun s t => decide (split s t))
    let step := fun (old : Y) (data : Bool × Y) => if data.1 then data.2 else old
    let mem := List.reverseRec (motive := fun _ : Word X => Y) default
      (fun p a old => step old (flag p a,f p a))
    have next (p a) : mem (p ++ [a]) = step (mem p) (flag p a,f p a) := by
      simp only [mem,List.reverseRec_concat]
    have prev : View (fun p _ => mem p) := (flags.pair seen Prod.mk).previous mem step next
    let small := fun p a => group (S p a) (v p a) (f p a)
    have live : View small := (active.pair (raw.pull π) group).pair seen (fun b y => b y)
    obtain ⟨Z,inst,state,read,obs,ok⟩ := ih _ prev small live
    let back := fun (t : I → Y) (b : Finset I → Z → Z × Y) (s : Finset I) (z : Y × Z) =>
      let r := b (group s t z.1) z.2
      if split s t then ((r.2,r.1),z.1) else ((z.1,r.1),guess s t)
    refine ⟨Y × Z,inferInstance,fun w => (mem w,state w),_,raw.pair obs back,?_⟩
    intro p a size valid
    change (back (v p a) _ _ _).1 = _ ∧ (_ → (back (v p a) _ _ _).2 = _)
    by_cases diff : split (S p a) (v p a)
    · obtain ⟨i,hi,hit⟩ := valid (by obtain ⟨j,hj,_⟩ := diff;exact ⟨j,hj⟩)
      have member : i ∈ small p a := by
        unfold small
        rw [group,ite_eq_left diff]
        exact Finset.mem_filter.mpr ⟨hi,good p a i hit⟩
      have less := smaller _ _ (f p a) diff
      obtain ⟨old,saved⟩ := ok p a (Nat.le_of_lt_succ (less.trans_le size))
        (fun _ => ⟨i,member,hit⟩)
      have now : mem (p ++ [a]) = f p a := by simp [next,step,flag,diff]
      simp only [back,now,ite_eq_left diff]
      exact ⟨Prod.ext (saved ⟨i,member⟩) old,fun _ => trivial⟩
    · have empty : ∀ y, group (S p a) (v p a) y = ∅ := fun _ => ite_eq_right diff
      have old := (ok p a (by simp [small,empty]) (by simp [small,empty])).1
      have now : mem (p ++ [a]) = mem p := by simp [next,step,flag,diff]
      simp only [small,empty] at old
      simp only [back,now,ite_eq_right diff,empty]
      refine ⟨Prod.ext rfl old,fun ne => ?_⟩
      obtain ⟨i,hi,hit⟩ := valid ne
      exact (unanimous diff hi).trans (good p a i hit)

theorem decoder (h : Predicts π R) (f : Word X → X → Y) (seen : View f) :
    ∃ (Z : Type) (_ : Alphabet Z) (state : Word X → Z)
      (read : Word α → α → Z → Z × Y), View read ∧
      ∀ p a i, R p a i →
        read (p.map π) (π a) (state (p ++ [a])) = (state p,f p a) := by
  obtain ⟨Z,inst,state,read,obs,ok⟩ := h.reduce f seen (Fintype.card I)
    (fun _ _ => Finset.univ) (View.letter.map fun _ => Finset.univ)
  refine ⟨_,inst,state,_,obs.map (· Finset.univ),fun p a i hit => ?_⟩
  obtain ⟨prev,out⟩ := ok p a (Finset.card_le_univ _) (fun _ => ⟨i,Finset.mem_univ _,hit⟩)
  exact Prod.ext prev (out ⟨i,Finset.mem_univ _⟩)

theorem player {β : Type} (h : Predicts π R) (emit : X → Word β) :
    ∃ P : Player α β, ∀ v : Word X, (∀ p a, p ++ [a] <+: v → ∃ i, R p a i) →
      ∃ i, P.val (v.map π) i = v.flatMap emit := by
  obtain ⟨Z,inst,state,read,obs,ok⟩ := h.decoder _ View.letter
  let P : Player α β := {
    R := Z
    cmd := fun p a i => Prod.map id emit (read p a i)
    seen := obs.map fun b i => Prod.map id emit (b i)
  }
  refine ⟨P,fun v cover => ⟨state v,?_⟩⟩
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v a ih =>
    obtain ⟨i,hit⟩ := cover v a List.prefix_rfl
    have step : P.cmd (v.map π) (π a) (state (v ++ [a])) = (state v,emit a) :=
      congrArg (Prod.map id emit) (ok v a i hit)
    rw [List.map_append,List.map_singleton,P.snoc,step,List.flatMap_append,List.flatMap_singleton]
    exact congrArg (· ++ emit a) (ih (fun p b sub => cover p b (sub.trans (List.prefix_append ..))))

end Predicts
end CellularAutomata.UniformLocal.Readers
