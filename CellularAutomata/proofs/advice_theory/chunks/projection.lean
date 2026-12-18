import Mathlib.Data.Set.Finite.List
import CellularAutomata.proofs.advice_theory.rt_closed.of_prefix_mem
import CellularAutomata.proofs.conditional.binary
import CellularAutomata.proofs.constructions.right_quotient_rt
import CellularAutomata.proofs.uniform_local.pace.compare

/-!
# A language-closure reduction for prefix menus

`RtLetterImages` is a hypothesis, not an available closure theorem.
It concerns *direct* images, i.e. existentially forgetting a track.
We first derive bounded right quotients. Pack the prefix and an equally
long witness into adjacent pairs, then check that expanding just the
left tags recovers the proposed prefix. Shorter witnesses are handled by
testing prefixes, not by giving the simulated machine extra time.
-/

namespace CellularAutomata

def RtLetterImages : Prop :=
  ∀ (X Y : Type) [Alphabet X] [Alphabet Y] (f : X → Y) (L : Language X),
    L ∈ ℒ (CA_rt X) → List.map f '' L ∈ ℒ (CA_rt Y)

namespace MenuTests

open CellAutomaton Separation.Blocks

def Test {X : Type} (P : Word X → Prop) :=
  ∃ C : CA_rt X, ∀ w, w ∈ C.L ↔ P w

variable {X Y I : Type} {P Q : Word X → Prop}

namespace Test

theorem iff_rt [Alphabet X] : Test P ↔ {w | P w} ∈ ℒ (CA_rt X) := by
  rw [ℒ_CA_rt_iff]
  exact exists_congr fun _ => Set.ext_iff.symm

theorem congr (h : Test P) (eq : ∀ w, P w ↔ Q w) : Test Q :=
  (funext fun w => propext (eq w)) ▸ h

theorem pull (f : Y → X) (h : Test P) : Test fun w => P (w.map f) := by
  obtain ⟨C,t⟩ := h
  exact ⟨C.map_embed f,fun w => (map_embed_L C f w).trans (t _)⟩

variable [Alphabet X] [Alphabet Y]

theorem conj (h : Test P) (g : Test Q) : Test fun w => P w ∧ Q w := by
  obtain ⟨C,t⟩ := h
  obtain ⟨D,r⟩ := g
  refine ⟨toRtCa ((C.toCellAutomaton ⨂ D.toCellAutomaton).map_project
    fun z => z.1 && z.2),fun w => ?_⟩
  dsimp only
  rw [← t,← r,← trace_L,← trace_L,← trace_L]
  change ((C.toCellAutomaton ⨂ D.toCellAutomaton).map_project
    fun z => z.1 && z.2).trace w _ = true ↔ _
  rw [trace_of_map_project,Function.comp_apply,ca_zip_trac,Bool.and_eq_true]

theorem neg (h : Test P) : Test fun w => ¬P w := by
  obtain ⟨C,t⟩ := h
  refine ⟨toRtCa (C.toCellAutomaton.map_project (!·)),fun w => ?_⟩
  dsimp only
  rw [← t,← trace_L,← trace_L]
  change (!(C.trace w (w.length-1))) = true ↔ _
  simp

theorem disj (h : Test P) (g : Test Q) : Test fun w => P w ∨ Q w := by
  classical
  exact (h.neg.conj g.neg).neg.congr fun w => by tauto

theorem all [Fintype I] {R : Word X → I → Prop} (h : ∀ i, Test fun w => R w i) :
    Test fun w => ∀ i, R w i := by
  classical
  suffices ∀ s : Finset I, Test fun w => ∀ i ∈ s, R w i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨toRtCa ((idCA _).map_project fun _ => true),fun _ => iff_of_true rfl (by simp)⟩
  | @insert a s _ ih => exact ((h a).conj ih).congr fun _ => by simp

theorem any [Fintype I] {R : Word X → I → Prop} (h : ∀ i, Test fun w => R w i) :
    Test fun w => ∃ i, R w i := by
  classical
  exact (all (R := fun w i => ¬R w i) fun i => (h i).neg).neg.congr fun w => by simp

theorem snoc (h : Test P) (a : X) : Test fun w => P (w ++ [a]) := by
  obtain ⟨C,t⟩ := h
  exact ⟨C.rightQuotientLetter a,fun w => (C.rightQuotientLetter_spec a w).trans (t _)⟩

theorem image (proj : RtLetterImages) (f : X → Y) (h : Test P) :
    Test fun v => ∃ w, P w ∧ w.map f = v :=
  iff_rt.mpr (proj X Y f _ (iff_rt.mp h))

theorem read {A : Advice Y X} (cl : A.rt_closed) (h : Test P) : Test fun w => P (A w) := by
  obtain ⟨C,t⟩ := h
  let b := Advice.rt_closed_implies_weak_rt_closed cl
  refine ⟨b.map (C.map_embed Prod.snd),fun w => ?_⟩
  rw [b.spec]
  change A.annotate w ∈ (C.map_embed Prod.snd).L ↔ _
  rw [map_embed_L,Advice.annotate,List.map_snd_zip (by simp),t]

theorem fold [Alphabet I] (step : I → X → I) (start : I) (check : I → Prop) :
    Test fun w => check (w.foldl step start) := by
  classical
  let D : DFA X I := ⟨step,start,{i | check i}⟩
  exact ⟨toRtCa (DFAtoCA D),fun _ => DFAtoCA.accepts_iff _ _⟩

theorem marked (ok : X → Bool) : Test fun w => ∃ x ∈ w, ok x := by
  refine (fold (fun s x => s || ok x) false (· = true)).congr fun w => ?_
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton p a ih => simp [List.foldl_append,ih,or_and_right,exists_or]

theorem somePrefix (h : Test P) : Test fun w => ∃ v, v <+: w ∧ v ≠ [] ∧ P v := by
  obtain ⟨C,t⟩ := h
  refine ((marked id).read (advice_prefix_mem_is_two_stage_advice C).rt_closed).congr ?_
  intro w
  simp [Advice.prefix_mem,List.extract,t]
  constructor
  · rintro ⟨i,hi,hp⟩
    exact ⟨_,List.take_prefix ..,List.ne_nil_of_length_pos (by simp;omega),hp⟩
  · rintro ⟨v,pre,ne,ok⟩
    have := pre.length_le
    have := List.length_pos_of_ne_nil ne
    exact ⟨v.length-1,by omega,by rw [Nat.sub_add_cancel (by omega),
      ← List.prefix_iff_eq_take.mp pre];exact ok⟩

theorem packed (h : Test P) : Test fun w => P (expand w) := by
  obtain ⟨C,t⟩ := h
  obtain ⟨D,d⟩ := Separation.Blocks.pack C
  refine ⟨fix_empty (C.accepts []) D,fun w => ?_⟩
  dsimp only
  rw [fix_empty_spec,← t]
  by_cases hw : w = []
  · simp only [hw,beq_self_eq_true,ite_true];rfl
  simp only [beq_iff_eq,hw,ite_false,decide_eq_true_eq]
  exact Bool.eq_iff_iff.mp (d w (List.length_pos_of_ne_nil hw))

theorem equal (f g : X → Word Y) : Test fun w => w.flatMap f = w.flatMap g := by
  have raw (k : X → Word Y) : Chunks.Guess (fun w => w.flatMap k) := by
    refine ⟨X,_,ca_to_two_stage (ca_trace_id_word X),k,fun w => ?_⟩
    rw [ca_to_two_stage_spec,ca_trace_id_scan_temporal];rfl
  exact iff_rt.mpr ((raw f).equal_rt (raw g))

theorem equalEnds (f g : X → Word Y) (s t : Word Y) :
    Test fun w => w.flatMap f ++ s = w.flatMap g ++ t := by
  have h := (equal (fun x : Option X => x.elim s f) (fun x => x.elim t g)).snoc none
  exact (h.pull some).congr fun w => by simp [List.flatMap_map]

theorem equalAppend (f g : X → Word Y) (t : Word Y) :
    Test fun w => w.flatMap f ++ t = w.flatMap g :=
  (equalEnds f g t []).congr fun _ => by rw [List.append_nil]

end Test

private def Ordered (w : Word (X ⊕ Y)) :=
  ∃ (p : Word X) (s : Word Y), w = p.map Sum.inl ++ s.map Sum.inr

private theorem ordered [Alphabet X] [Alphabet Y] : Test (Ordered (X := X) (Y := Y)) := by
  let step := fun s : Bool × Bool => fun x : X ⊕ Y =>
    (x.isRight,s.2 && (!s.1 || x.isRight))
  have inv (w : Word (X ⊕ Y)) : (w.foldl step (false,true)).2 = true ↔ Ordered w := by
    have last (v : Word (X ⊕ Y)) : (v.foldl step (false,true)).1 =
        (v.getLast?.map Sum.isRight).getD false := by
      induction v using List.reverseRecOn with
      | nil => rfl
      | append_singleton p a _ => simp [List.foldl_append,step]
    induction w using List.reverseRecOn with
    | nil => exact iff_of_true rfl ⟨[],[],rfl⟩
    | append_singleton p a ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      change ((p.foldl step (false,true)).2 &&
        (!(p.foldl step (false,true)).1 || a.isRight)) = true ↔ _
      rw [Bool.and_eq_true,last]
      refine (and_congr ih Iff.rfl).trans ?_
      constructor
      · rintro ⟨⟨v,s,rfl⟩,h⟩
        cases a with
        | inr b => exact ⟨v,s ++ [b],by simp⟩
        | inl b =>
          cases s using List.reverseRecOn with
          | nil => exact ⟨v ++ [b],[],by simp⟩
          | append_singleton _ _ => simp [← List.append_assoc] at h
      · rintro ⟨v,s,eq⟩
        cases s using List.reverseRecOn with
        | append_singleton t b =>
          rw [List.map_append,← List.append_assoc] at eq
          obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
          exact ⟨⟨v,t,rfl⟩,Bool.or_true _⟩
        | nil =>
          rw [List.map_nil,List.append_nil] at eq
          cases v using List.reverseRecOn with
          | nil => simp at eq
          | append_singleton t b =>
            rw [List.map_append] at eq
            obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
            refine ⟨⟨t,[],by simp⟩,?_⟩
            cases t using List.reverseRecOn <;> simp
  exact (Test.fold step (false,true) (fun x => x.2)).congr inv

theorem Test.padded [Alphabet X] : Test fun w : Word (Option X) =>
    ∃ (p : Word X) (k : ℕ), w = p.map some ++ List.replicate k none := by
  let tag := fun a : Option X => a.elim (Sum.inr ()) Sum.inl
  let read := Sum.elim some (fun _ : Unit => (none : Option X))
  have left (a : Option X) : read (tag a) = a := by cases a <;> rfl
  refine (ordered.pull tag).congr fun w => ?_
  constructor
  · rintro ⟨p,s,eq⟩
    refine ⟨p,s.length,?_⟩
    simpa [List.map_map,Function.comp_def,left,read,List.map_const'] using
      congrArg (List.map read) eq
  · rintro ⟨p,k,rfl⟩
    exact ⟨p,List.replicate k (),by simp [List.map_map,Function.comp_def,tag]⟩

private def leftLetters : X ⊕ Y → Word X
  | .inl a => [a]
  | .inr _ => []

private theorem left_eq (p : Word X) (s : Word Y) :
    (p.map Sum.inl ++ s.map Sum.inr).flatMap leftLetters = p := by
  rw [List.flatMap_append,List.flatMap_map,List.flatMap_map]
  have r : s.flatMap (fun _ => ([] : Word X)) = [] := by simp
  change p.flatMap (fun a => [a]) ++ s.flatMap (fun _ => []) = _
  rw [r,List.append_nil,List.flatMap_singleton']

private theorem pair_up (w : Word X) (n : ℕ) (len : w.length = 2*n) :
    ∃ y : Word (X × X), y.length = n ∧ expand y = w := by
  induction n generalizing w with
  | zero => exact ⟨[],rfl,(List.eq_nil_of_length_eq_zero (by omega)).symm⟩
  | succ n ih =>
    match w with
    | [] => simp at len
    | [_] => simp at len; omega
    | x :: y :: w =>
      obtain ⟨v,hv,rfl⟩ := ih w (by simp at len;omega)
      exact ⟨(x,y)::v,by simp [hv],rfl⟩

variable [Alphabet X] [Alphabet Y] {R : Word (X ⊕ Y) → Prop}

theorem Test.splitAt (proj : RtLetterImages) {P : Word (X ⊕ X) → Prop} (h : Test P) :
    Test fun w => ∃ p s : Word X, w = p ++ s ∧ P (p.map Sum.inl ++ s.map Sum.inr) := by
  refine ((ordered.conj h).image proj (Sum.elim id id)).congr ?_
  intro w
  constructor
  · rintro ⟨_,⟨⟨p,s,rfl⟩,ok⟩,rfl⟩
    exact ⟨p,s,by simp [List.map_map,Function.comp_def],ok⟩
  · rintro ⟨p,s,rfl,ok⟩
    exact ⟨_,⟨⟨p,s,rfl⟩,ok⟩,by simp [List.map_map,Function.comp_def]⟩

omit [Alphabet X] [Alphabet Y] in
private theorem roundUp (g : X → Word Y) (b : ℕ) (bound : ∀ x, (g x).length ≤ b)
    (u : Word Y) (w : Word X) (pre : u <+: w.flatMap g) :
    ∃ t : {t : Word Y // t.length ≤ b}, ∃ p s, w = p ++ s ∧ u ++ t.val = p.flatMap g := by
  induction w using List.reverseRecOn with
  | nil =>
    simp at pre
    exact ⟨⟨[],by simp⟩,[],[],rfl,by simp [pre]⟩
  | append_singleton w x ih =>
    rw [List.flatMap_append,List.flatMap_singleton] at pre
    rcases List.prefix_or_prefix_of_prefix pre (List.prefix_append ..) with le | ge
    · obtain ⟨t,p,s,rfl,eq⟩ := ih le
      exact ⟨t,p,s ++ [x],List.append_assoc ..,eq⟩
    obtain ⟨t,eq⟩ := pre
    have h := congrArg List.length eq
    rw [List.length_append,List.length_append] at h
    have := ge.length_le
    exact ⟨⟨t,by have := bound x;omega⟩,w ++ [x],[],by simp,by simpa using eq⟩

/-- Round a cut inside a chunk up to a chunk boundary. The overshoot
is a single bounded word, guessed from a finite alphabet. -/
theorem Test.prefixAppend (proj : RtLetterImages) (f g : X → Word Y) (a : Word Y) :
    Test fun w => w.flatMap f ++ a <+: w.flatMap g := by
  let b := Finset.univ.sup fun x => (g x).length
  let T := {t : Word Y // t.length ≤ b}
  let : Fintype T := (List.finite_length_le Y b).fintype
  have cut (t : T) : Test fun w => ∃ p s, w = p ++ s ∧
      w.flatMap f ++ a ++ t.val = p.flatMap g := by
    have eq := equalAppend (Sum.elim f f) (Sum.elim g (fun _ => [])) (a ++ t.val)
    refine (eq.splitAt proj).congr fun w => exists_congr fun p => exists_congr fun s =>
      and_congr_right fun e => ?_
    have empty : s.flatMap (fun _ => ([] : Word Y)) = [] := by simp
    simp [e,List.flatMap_map,empty]
  refine (any cut).congr fun w => ⟨?_,roundUp g b (fun x =>
    Finset.le_sup (f := fun y => (g y).length) (Finset.mem_univ x)) _ w⟩
  rintro ⟨t,p,s,rfl,eq⟩
  exact (show _ <+: p.flatMap g from ⟨t.val,eq⟩).trans ((List.prefix_append p s).flatMap g)

theorem Test.half (proj : RtLetterImages) (h : Test R) :
    Test fun p => ∃ s : Word Y, s.length = p.length ∧ R (p.map Sum.inl ++ s.map Sum.inr) := by
  let emit := fun x : (X ⊕ Y) × (X ⊕ Y) => leftLetters x.1 ++ leftLetters x.2
  have eq (v : Word ((X ⊕ Y) × (X ⊕ Y))) :
      v.flatMap emit = (expand v).flatMap leftLetters := by
    rw [expand,List.flatMap_assoc];simp [emit]
  have graph : Test fun w : Word (((X ⊕ Y) × (X ⊕ Y)) × X) =>
      w.map Prod.snd = (w.map Prod.fst).flatMap emit := by
    refine (Test.equal (fun x => [x.2]) (fun x => emit x.1)).congr fun w => ?_
    rw [List.flatMap_map,List.map_eq_flatMap]
  have ok := (h.conj ordered).packed
  refine (((ok.pull Prod.fst).conj graph).image proj Prod.snd).congr ?_
  intro p
  constructor
  · rintro ⟨w,⟨⟨r,⟨v,s,e⟩⟩,out⟩,rfl⟩
    rw [eq,e,left_eq] at out
    have size := congrArg List.length e
    rw [length,List.length_map,List.length_append,List.length_map,List.length_map] at size
    rw [e,← out] at r
    exact ⟨s,by have := congrArg List.length out;simp at *;omega,r⟩
  · rintro ⟨s,len,r⟩
    obtain ⟨v,sz,e⟩ := pair_up (p.map Sum.inl ++ s.map Sum.inr) p.length (by simp [len];omega)
    have out : v.flatMap emit = p := by rw [eq,e,left_eq]
    refine ⟨v ⨂ p,?_⟩
    rw [List.map_fst_zip sz.le,List.map_snd_zip sz.ge,e,out]
    exact ⟨⟨⟨r,⟨p,s,rfl⟩⟩,rfl⟩,rfl⟩

theorem Test.shortSuffix (proj : RtLetterImages) (h : Test R) :
    Test fun p => ∃ s : Word Y, s.length ≤ p.length ∧ R (p.map Sum.inl ++ s.map Sum.inr) := by
  have tail := (h.conj (Test.marked Sum.isRight)).somePrefix.half proj
  refine ((h.pull Sum.inl).disj tail).congr ?_
  intro p
  constructor
  · rintro (r | ⟨s,len,v,pre,_,r,x,hx,h⟩)
    · exact ⟨[],by simp,by simpa⟩
    have long : (p.map (Sum.inl : X → X ⊕ Y)).length ≤ v.length := by
      by_contra! lt
      rw [List.prefix_iff_eq_take.mp pre,List.take_append_of_le_length lt.le] at hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
      contradiction
    rw [List.prefix_iff_eq_take.mp pre,List.take_append,List.take_of_length_le long,← List.map_take] at r
    exact ⟨_,(List.length_take_le' ..).trans len.le,r⟩
  · rintro ⟨s,len,r⟩
    rcases s with _|⟨a,s⟩
    · exact .inl (by simpa using r)
    let t := a :: s
    right
    refine ⟨t ++ List.replicate (p.length-t.length) default,by simp [t];simp at len;omega,
      p.map Sum.inl ++ t.map Sum.inr,?_,by simp [t],r,.inr a,by simp [t],rfl⟩
    rw [List.map_append,← List.append_assoc]
    exact List.prefix_append ..

end MenuTests

open MenuTests in
/-- The hypothesis used for suffix search is substantial. Even when
the guessed half consists entirely of padding, removing it in RT
already removes the extra time of every linear-time machine. -/
theorem RtLetterImages.collapse (proj : RtLetterImages) (α : Type) [Alphabet α] :
    ℒ (CA_rt α) = ℒ (CA_lt α) := by
  refine Set.Subset.antisymm ca_rt_subset_ca_lt ?_
  rw [← ca_2n_eq_ca_lt]
  rintro L ⟨C,rfl⟩
  obtain ⟨D,ok⟩ := exists_main_ca_for_Lrev_x C
  have t : Test fun w => w ∈ D.L := ⟨D,fun _ => Iff.rfl⟩
  have half := (t.pull (Sum.elim some (fun _ : Unit => none))).half proj
  suffices h : Test fun w => w ∈ C.L by
    obtain ⟨E,spec⟩ := h
    exact ⟨E,Set.ext fun w => (spec w).symm⟩
  refine half.congr fun w => ?_
  simp only [List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
    List.map_const']
  constructor
  · rintro ⟨s,len,accept⟩
    exact (ok w _ len.ge).mp accept
  · exact fun accept => ⟨List.replicate w.length (),by simp,(ok w _ (by simp)).mpr accept⟩

end CellularAutomata
