import CellularAutomata.proofs.uniform_local.pace.registers

/-!
# Selecting compatible observations

Lists may include false positives and need no persistent names. Ask for
one observation, then ask a new question only in the groups that split.
Bound the depth of this process at a *single* cut, not the number of
splits along the word. Exact indexed predictions are one sufficient case.

Remember the answer at the last split. A unanimous step needs no guess
and preserves this memory. At a split the memory tells us the answer;
ask the corresponding group for the *old* memory. That question is
itself an RT probe on the transcript.
-/

namespace CellularAutomata.UniformLocal.Readers

open CellAutomaton

variable {X α Y Z I : Type}

theorem View.pull {f : Word α → α → Y} (h : View f) (π : X → α) :
    View (fun p a => f (p.map π) (π a)) := by
  obtain ⟨D,fin,C,d,read⟩ := h
  refine ⟨_,fin,C.map_embed (Option.map π),d,fun p a => ?_⟩
  simpa only [map_embed_trace,List.map_append,List.map_singleton,List.length_map]
    using read (p.map π) (π a)

namespace Survey

def branch (t : Option Z) (g : Z → Finset Y) (y : Y) :=
  if 1 < (t.elim ∅ g).card then t.map (·,y) else none

/-- `none` means no answer is needed here. After a split the next question
is asked under the old tag paired with the actual answer. `tests` specifies
which observations can be requested, not how to choose the lists. -/
def Depth (π : X → α) (D : Word X → X → Prop)
    (tests : (Y : Type) → (Word X → X → Y) → Prop) :
    ℕ → {Z : Type} → (Word X → X → Option Z) → Prop
  | 0,_,tag => ∀ p a, D p a → tag p a = none
  | k+1,Z,tag => ∀ (Y : Type) [Alphabet Y] (f : Word X → X → Y), tests Y f →
      ∃ g : Word α → α → Z → Finset Y, View g ∧
        (∀ p a z, D p a → tag p a = some z → f p a ∈ g (p.map π) (π a) z) ∧
        Depth π D tests k (fun p a => branch (tag p a) (g (p.map π) (π a)) (f p a))

def Bounded (π : X → α) (D : Word X → X → Prop) :=
  ∃ k, Depth π D (fun _ => View) k (fun _ _ => some ())

variable [Alphabet X] [Alphabet α] [Alphabet Y] {π : X → α} {D : Word X → X → Prop}

private noncomputable def pick (s : Finset Y) : Y :=
  if h : s.Nonempty then h.choose else default

private theorem picked {s : Finset Y} {y : Y} (one : ¬1 < s.card) (inS : y ∈ s) :
    pick s = y := by
  have ne : s.Nonempty := ⟨y,inS⟩
  rw [pick,dite_eq_left ne]
  exact Finset.card_le_one.mp (not_lt.mp one) _ ne.choose_spec _ inS

private theorem reduce {k : ℕ} {tag : Word X → X → Option Z}
    (h : Depth π D (fun _ => View) k tag)
    (tags : View tag) (f : Word X → X → Y) (seen : View f) :
    ∃ (S : Type) (_ : Alphabet S) (state : Word X → S)
      (read : Word α → α → Option Z → S → S × Y), View read ∧
      ∀ p a, D p a →
        let r := read (p.map π) (π a) (tag p a) (state (p ++ [a]))
        r.1 = state p ∧ ((tag p a).isSome → r.2 = f p a) := by
  induction k generalizing Z f with
  | zero =>
    rw [Depth] at h
    refine ⟨Unit,inferInstance,fun _ => (),_,
      View.letter.map (fun (_ : α) (_ : Option Z) (_ : Unit) => ((),(default : Y))),
      fun p a valid => ⟨rfl,?_⟩⟩
    simp [h p a valid]
  | succ k ih =>
    rw [Depth] at h
    obtain ⟨g,raw,good,fewer⟩ := h Y f seen
    let v := fun (p : Word X) a => g (p.map π) (π a)
    let flag := fun p a => decide (1 < ((tag p a).elim ∅ (v p a)).card)
    have flags : View flag := tags.pair (raw.pull π) (fun t s => decide (1 < (t.elim ∅ s).card))
    let step := fun (old : Y) (data : Bool × Y) => if data.1 then data.2 else old
    let mem := List.reverseRec (motive := fun _ : Word X => Y) default
      (fun p a old => step old (flag p a,f p a))
    have next (p a) : mem (p ++ [a]) = step (mem p) (flag p a,f p a) := by
      simp only [mem,List.reverseRec_concat]
    have prev : View (fun p _ => mem p) := (flags.pair seen Prod.mk).previous mem step next
    obtain ⟨S,inst,state,read,obs,ok⟩ := ih fewer
      ((tags.pair (raw.pull π) branch).pair seen (fun b y => b y)) _ prev
    let back := fun (s : Z → Finset Y) (b : Option (Z × Y) → S → S × Y)
        (t : Option Z) (z : Y × S) =>
      let r := b (branch t s z.1) z.2
      if 1 < (t.elim ∅ s).card then ((r.2,r.1),z.1) else ((z.1,r.1),pick (t.elim ∅ s))
    refine ⟨Y × S,inferInstance,fun w => (mem w,state w),_,raw.pair obs back,?_⟩
    intro p a valid
    obtain ⟨old,saved⟩ := ok p a valid
    by_cases diff : 1 < ((tag p a).elim ∅ (v p a)).card
    · have live : (branch (tag p a) (v p a) (f p a)).isSome := by
        rw [branch,ite_eq_left diff]
        cases e : tag p a with
        | none => simp [e] at diff
        | some => rfl
      have now : mem (p ++ [a]) = f p a := by simp [next,step,flag,diff]
      simp only [v] at diff
      simp only [back,now,ite_eq_left diff]
      exact ⟨Prod.ext (saved live) old,fun _ => trivial⟩
    · have empty : ∀ y, branch (tag p a) (v p a) y = none := fun _ => ite_eq_right diff
      have now : mem (p ++ [a]) = mem p := by simp [next,step,flag,diff]
      simp only [v] at diff empty
      rw [empty] at old
      simp only [back,now,ite_eq_right diff,empty]
      refine ⟨Prod.ext rfl old,fun live => picked diff ?_⟩
      obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp live
      rw [eq,Option.elim_some]
      exact good p a z valid eq

theorem Bounded.decoder (h : Bounded π D) (f : Word X → X → Y) (seen : View f) :
    ∃ (Z : Type) (_ : Alphabet Z) (state : Word X → Z)
      (read : Word α → α → Z → Z × Y), View read ∧
      ∀ p a, D p a →
        read (p.map π) (π a) (state (p ++ [a])) = (state p,f p a) := by
  obtain ⟨k,bound⟩ := h
  obtain ⟨Z,inst,state,read,obs,ok⟩ := reduce bound (View.letter.map fun _ => some ()) f seen
  refine ⟨_,inst,state,_,obs.map (· (some ())),fun p a valid => ?_⟩
  obtain ⟨prev,out⟩ := ok p a valid
  exact Prod.ext prev (out rfl)

theorem Bounded.player {β : Type} (h : Bounded π D) (emit : X → Word β) :
    ∃ P : Player α β, ∀ v : Word X, (∀ p a, p ++ [a] <+: v → D p a) →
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
    have step : P.cmd (v.map π) (π a) (state (v ++ [a])) = (state v,emit a) :=
      congrArg (Prod.map id emit) (ok v a (cover v a List.prefix_rfl))
    rw [List.map_append,List.map_singleton,P.snoc,step,List.flatMap_append,List.flatMap_singleton]
    exact congrArg (· ++ emit a) (ih (fun p b sub => cover p b (sub.trans (List.prefix_append ..))))

end Survey

def Predicts (π : X → α) (R : Word X → X → I → Prop) : Prop :=
  ∀ (Y : Type) [Alphabet Y] (f : Word X → X → Y), View f →
    ∃ g : Word α → α → I → Y, View g ∧
      ∀ p a i, R p a i → g (p.map π) (π a) i = f p a

namespace Predicts

open Survey

variable [Alphabet α] [Alphabet I] {π : X → α} {R : Word X → X → I → Prop}

private def group [Alphabet Z] (b : I → Option Z) (z : Z) :=
  Finset.univ.filter fun i => b i = some z

private theorem depth (h : Predicts π R) (k : ℕ) [Alphabet Z] (tag : Word X → X → Option Z)
    (b : Word α → α → I → Option Z) (obs : View b)
    (ok : ∀ p a i, R p a i → b (p.map π) (π a) i = tag p a)
    (size : ∀ p a z, (group (b p a) z).card ≤ k) :
    Depth π (fun p a => ∃ i, R p a i) (fun _ => View) k tag := by
  induction k generalizing Z with
  | zero =>
    rw [Depth]
    rintro p a ⟨i,hit⟩
    cases e : tag p a with
    | none => rfl
    | some z =>
      have mem : i ∈ group (b (p.map π) (π a)) z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ok p a i hit).trans e⟩
      exact False.elim (Nat.not_lt.mpr (size _ _ _) (Finset.card_pos.mpr ⟨i,mem⟩))
  | succ k ih =>
    rw [Depth]
    intro Y _ f seen
    obtain ⟨g,raw,good⟩ := h Y f seen
    let answers := fun p a z => (group (b p a) z).image (g p a)
    have lists : View answers := obs.pair raw (fun s v z => (group s z).image v)
    refine ⟨answers,lists,?_,?_⟩
    · rintro p a z ⟨i,hit⟩ eq
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(ok p a i hit).trans eq⟩,good p a i hit⟩
    let next := fun p a i => branch (b p a i) (answers p a) (g p a i)
    apply ih _ next ((obs.pair lists Prod.mk).pair raw (fun d v i => branch (d.1 i) d.2 (v i)))
    · intro p a i hit
      simp only [next,ok p a i hit,good p a i hit]
    rintro p a ⟨z,y⟩
    let s := group (next p a) (z,y)
    have mem (i) (hi : i ∈ s) : i ∈ group (b p a) z ∧ 1 < (answers p a z).card ∧ g p a i = y := by
      have eq := (Finset.mem_filter.mp hi).2
      change branch (b p a i) (answers p a) (g p a i) = some (z,y) at eq
      cases e : b p a i <;> simp [e,branch,ite_eq_iff] at eq
      obtain ⟨more,rfl,rfl⟩ := eq
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,more,rfl⟩
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi⟩ := ne
      obtain ⟨v,hv,diff⟩ := Finset.exists_mem_ne (mem i hi).2.1 y
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      have less : s.card < (group (b p a) z).card :=
        Finset.card_lt_card ⟨fun l hl => (mem l hl).1,fun sub => diff (mem j (sub hj)).2.2⟩
      exact Nat.le_of_lt_succ (less.trans_le (size p a z))
    · change s.card ≤ k
      simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem bounded (h : Predicts π R) : Bounded π (fun p a => ∃ i, R p a i) :=
  ⟨Fintype.card I,h.depth _ _ _ (View.letter.map fun _ _ => some ())
    (fun _ _ _ _ => rfl) (fun _ _ _ => Finset.card_le_univ _)⟩

variable [Alphabet X]

theorem decoder [Alphabet Y] (h : Predicts π R) (f : Word X → X → Y) (seen : View f) :
    ∃ (Z : Type) (_ : Alphabet Z) (state : Word X → Z)
      (read : Word α → α → Z → Z × Y), View read ∧
      ∀ p a i, R p a i →
        read (p.map π) (π a) (state (p ++ [a])) = (state p,f p a) := by
  obtain ⟨Z,inst,state,read,obs,ok⟩ := h.bounded.decoder f seen
  exact ⟨Z,inst,state,read,obs,fun p a i hit => ok p a ⟨i,hit⟩⟩

theorem player {β : Type} (h : Predicts π R) (emit : X → Word β) :
    ∃ P : Player α β, ∀ v : Word X, (∀ p a, p ++ [a] <+: v → ∃ i, R p a i) →
      ∃ i, P.val (v.map π) i = v.flatMap emit :=
  h.bounded.player emit

end Predicts
end CellularAutomata.UniformLocal.Readers
