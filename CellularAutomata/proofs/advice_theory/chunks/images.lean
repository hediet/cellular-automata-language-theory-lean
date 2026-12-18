import CellularAutomata.proofs.advice_theory.chunks.observable
import CellularAutomata.proofs.uniform_local.pace.selection

/-!
# Resolving a bounded number of annotations

Let `π` erase the annotation of a word in a prefix-closed language `D`.
Assume that at most `K` words lie over each input and that the image
of `D ∩ L` is RT for every RT language `L`. These are existential tests:
they need not give consistent names to the different annotations.

Record the most recent answer at which the possibilities split. Where
they agree, that memory is unchanged. At a split, knowing the answer
leaves strictly fewer annotations from which to recover the old memory.
This is the last-split argument of `Readers.Predicts`, here using exact
images in place of a fixed index predicting every test.
-/

namespace CellularAutomata.MenuLanguage

open UniformLocal.Readers CellAutomaton FiniteStateTransducer

variable {α X Y Z : Type} {π : X → α} {D : Language X} {K : ℕ}

def BoundedFibers (π : X → α) (D : Language X) (K : ℕ) :=
  ∀ w, ∃ t : Finset (Word X), t.card ≤ K ∧ ∀ v ∈ D, v.map π = w → v ∈ t

def ImagesIn [Alphabet X] (π : X → α) (D : Language X) (tests : Set (Language α)) :=
  ∀ L ∈ ℒ (CA_rt X), List.map π '' (D ∩ L) ∈ tests

private def Possible (π : X → α) (D : Language X) (f : Word X → X → Y)
    (p : Word α) (a : α) (y : Y) :=
  ∃ u x, u ++ [x] ∈ D ∧ u.map π = p ∧ π x = a ∧ f u x = y

private def Small (π : X → α) (D : Language X) (k : ℕ)
    (tag : Word X → X → Z) (ask : Word α → α → Z → Bool) :=
  ∀ p a z, ask p a z = true → ∃ t : Finset (Word X), t.card ≤ k ∧
    ∀ u x, u ++ [x] ∈ D → u.map π = p → π x = a → tag u x = z → u ++ [x] ∈ t

private noncomputable def pick [Inhabited Y] (s : Finset Y) :=
  if h : s.Nonempty then h.choose else default

private theorem picked [Inhabited Y] {s : Finset Y} {y : Y}
    (one : s.card ≤ 1) (hy : y ∈ s) : pick s = y := by
  have h : s.Nonempty := ⟨y,hy⟩
  rw [pick,dite_eq_left h]
  exact Finset.card_le_one.mp one _ h.choose_spec y hy

variable [Alphabet X] [Alphabet α]

open Classical in
private theorem possible_view [Alphabet Y] (images : ImagesIn π D (ℒ (CA_rt α)))
    {f : Word X → X → Y} (seen : View f) :
    View (fun p a y => decide (Possible π D f p a y)) := by
  obtain ⟨E,inst,C,read,ok⟩ := seen
  apply View.all
  intro y
  let T := toRtCa (C.map_project fun e => decide (read e = y))
  have matchT (u : Word X) (x : X) : u ++ [x] ∈ T.L ↔ f u x = y := by
    rw [← trace_L]
    change decide (read (C.trace (u ++ [x]) ((u ++ [x]).length-1)) = y) = true ↔ _
    simp [ok]
  obtain ⟨B,eq⟩ := ℒ_CA_rt_iff.mp (images T.L (ℒ_CA_rt_iff.mpr ⟨T,rfl⟩))
  refine ⟨_,inferInstance,B.toCellAutomaton,id,fun p a => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [id,decide_eq_true_eq,← show (p ++ [a]).length-1 = p.length by simp,trace_L,eq]
  constructor
  · rintro ⟨v,⟨hv,test⟩,e⟩
    cases v using List.reverseRecOn with
    | nil => simp at e
    | append_singleton u x =>
      rw [List.map_append,List.map_singleton,List.append_singleton_inj] at e
      exact ⟨u,x,hv,e.1,e.2,(matchT u x).mp test⟩
  · rintro ⟨u,x,hv,rfl,rfl,hit⟩
    exact ⟨_,⟨hv,(matchT u x).mpr hit⟩,by simp⟩

open Classical in
private theorem reduce (images : ImagesIn π D (ℒ (CA_rt α))) (k : ℕ)
    [Alphabet Z] [Alphabet Y] (tag : Word X → X → Z) (tags : View tag)
    (ask : Word α → α → Z → Bool) (asks : View ask) (small : Small π D k tag ask)
    (f : Word X → X → Y) (seen : View f) :
    ∃ (S : Type) (_ : Alphabet S) (state : Word X → S)
      (read : Word α → α → Z → S → S × Y), View read ∧
      ∀ u x, u ++ [x] ∈ D →
        let r := read (u.map π) (π x) (tag u x) (state (u ++ [x]))
        r.1 = state u ∧ (ask (u.map π) (π x) (tag u x) = true → r.2 = f u x) := by
  induction k generalizing Z Y with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => (),_,
      View.letter.map (fun (_ : α) (_ : Z) (_ : Unit) => ((),(default : Y))),
      fun u x hv => ⟨rfl,fun need => ?_⟩⟩
    obtain ⟨t,size,hit⟩ := small _ _ _ need
    exact False.elim (Nat.not_lt.mpr size (Finset.card_pos.mpr ⟨_,hit u x hv rfl rfl rfl⟩))
  | succ k ih =>
    let label := fun u x => (tag u x,f u x)
    let answers := fun p a (z : Z) =>
      Finset.univ.filter fun y => Possible π D label p a (z,y)
    have obs : View answers := by
      have h := (possible_view images (tags.pair seen Prod.mk)).map
        (fun d z => Finset.univ.filter fun y => d (z,y) = true)
      simpa only [decide_eq_true_eq] using h
    let split := fun p a z => ask p a z && decide (1 < (answers p a z).card)
    have flags : View split := asks.pair obs fun b s z => b z && decide (1 < (s z).card)
    let flag := fun u x => split (u.map π) (π x) (tag u x)
    let step := fun (y : Y) (r : Bool × Y) => if r.1 then r.2 else y
    let mem := List.reverseRec (motive := fun _ : Word X => Y) default
      (fun u x y => step y (flag u x,f u x))
    have advance (u x) : mem (u ++ [x]) = step (mem u) (flag u x,f u x) := by
      simp only [mem,List.reverseRec_concat]
    have data : View (fun u x => (flag u x,f u x)) :=
      ((flags.pull π).pair tags (fun g z => g z)).pair seen Prod.mk
    have prev : View (fun u _ => mem u) := data.previous mem step advance
    let key := fun u x => (tag u x,mem (u ++ [x]))
    have keys : View key := by
      simp only [key,advance]
      exact tags.pair (prev.pair data step) Prod.mk
    let need := fun p a (r : Z × Y) => split p a r.1
    have fewer : Small π D k key need := by
      rintro p a ⟨z,y⟩ yes
      have diff : split p a z = true := yes
      simp only [need,split,Bool.and_eq_true,decide_eq_true_eq] at yes
      obtain ⟨old,many⟩ := yes
      obtain ⟨t,size,cover⟩ := small p a z old
      obtain ⟨b,hb,ne⟩ := Finset.exists_mem_ne many y
      obtain ⟨v,l,hv,raw,last,eq⟩ := (Finset.mem_filter.mp hb).2
      obtain ⟨hz,hy⟩ := Prod.mk.inj eq
      have memt := cover v l hv raw last hz
      refine ⟨t.erase (v ++ [l]),Nat.le_of_lt_succ
        ((Finset.card_erase_lt_of_mem memt).trans_le size),fun u x hu left right same => ?_⟩
      obtain ⟨hz',hy'⟩ := Prod.mk.inj same
      refine Finset.mem_erase.mpr ⟨?_,cover u x hu left right hz'⟩
      rintro e
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
      apply ne
      simpa [advance,step,flag,left,right,hz',diff,hy] using hy'
    obtain ⟨S,inst,state,read,hr,ok⟩ := ih key keys need
      (flags.map fun bits (r : Z × Y) => bits r.1) fewer _ prev
    let back := fun (s : Z → Finset Y) (b : Z → Bool) (d : Z × Y → S → S × Y)
        (z : Z) (r : Y × S) =>
      let t := d (z,r.1) r.2
      if b z then ((t.2,t.1),r.1) else ((r.1,t.1),pick (s z))
    refine ⟨Y × S,inferInstance,fun w => (mem w,state w),_,(obs.pair flags back).pair hr
      (fun g d => g d),fun u x hv => ?_⟩
    obtain ⟨rest,saved⟩ := ok u x hv
    change (back _ _ _ _ _).1 = _ ∧ (_ → (back _ _ _ _ _).2 = _)
    by_cases diff : split (u.map π) (π x) (tag u x) = true
    · have now : mem (u ++ [x]) = f u x := by simp [advance,step,flag,diff]
      simp only [back,ite_eq_left diff]
      exact ⟨Prod.ext (saved diff) rest,fun _ => now⟩
    have now : mem (u ++ [x]) = mem u := by simp [advance,step,flag,diff]
    simp only [back,ite_eq_right diff]
    refine ⟨Prod.ext now rest,fun yes => picked ?_ ?_⟩
    · simpa [split,yes] using diff
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,x,hv,rfl,rfl,rfl⟩

theorem resolve (images : ImagesIn π D (ℒ (CA_rt α))) (bound : BoundedFibers π D K)
    (closed : ∀ v ∈ D, ∀ u, u <+: v → u ∈ D) :
    ∃ (I : Type) (_ : Alphabet I) (T : I → TwoStageAdvice α X),
      ∀ v ∈ D, ∃ i, (T i).advice (v.map π) = v := by
  let tag := fun (_ : Word X) (_ : X) => ()
  let ask := fun (_ : Word α) (_ : α) (_ : Unit) => true
  have small : Small π D K tag ask := by
    intro p a _ _
    obtain ⟨t,size,cover⟩ := bound (p ++ [a])
    exact ⟨t,size,fun u x hv left right _ => cover _ hv (by simp [left,right])⟩
  obtain ⟨S,inst,state,read,⟨E,fin,C,d,obs⟩,ok⟩ := reduce images K tag
    (View.letter.map fun _ => ()) ask (View.letter.map fun _ _ => true) small _ View.letter
  let M : FiniteStateTransducer E X :=
    ⟨S × X,fun q e => d e () q.1,default,Prod.snd⟩
  let T := fun i : S => TwoStageAdvice.mk E C {M with q0 := (i,default)}
  refine ⟨S,inst,T,fun v hv => ⟨state v,?_⟩⟩
  suffices ∀ x, M.scanr_q (state v,x) (C.trace_rt (v.map π)) = v from this default
  induction v using List.reverseRecOn with
  | nil => intro x; rfl
  | append_singleton p a ih =>
    intro x
    obtain ⟨old,out⟩ := ok p a hv
    have move : M.δ (state (p ++ [a]),x) (C.trace (p.map π ++ [π a]) (p.map π).length) =
        (state p,a) := by
      change d _ () _ = _
      rw [obs]
      exact Prod.ext old (out rfl)
    rw [List.map_append,List.map_singleton,CArtTransducer.trace_rt_snoc,scanr_q_append]
    change M.scanr_q (M.δ (state (p ++ [a]),x) _) _ ++ [M.f (M.δ _ _)] = _
    rw [move,ih (closed _ hv _ (List.prefix_append ..))]

end CellularAutomata.MenuLanguage
