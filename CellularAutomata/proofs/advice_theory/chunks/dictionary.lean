import CellularAutomata.proofs.advice_theory.chunks.list_cover
import CellularAutomata.proofs.advice_theory.chunks.converse
import CellularAutomata.proofs.advice_theory.chunks.rows

/-!
# The first matching key of an arbitrary dictionary

After the input put a list of keys. A cut selects the first key that is
a prefix of the answer on some extension. Require that the key fits in
the part promised by the menu. Replacing the answer by that menu entry
preserves the first match, so the number of possible cuts is bounded by
the menu size, independently of the dictionary.

This is a projected RT language: guess the output on the input track and
a short continuation. Compare each key to the guess at its last letter.
-/

namespace CellularAutomata.MenuLanguage.Dictionary

open MenuTests FiniteStateTransducer

set_option synthInstance.maxSize 1024

variable {α β X : Type} {A : Advice α β} {K c : ℕ}

abbrev Token (α β : Type) := α ⊕ Option (β × Bool)
abbrev Tape (α β : Type) := Token α β ⊕ Token α β

scoped instance : Inhabited (Token α β) := ⟨.inr none⟩
scoped instance : Inhabited (Tape α β) := ⟨.inr default⟩

def forget : Tape α β → Token α β := Sum.elim id id

def cut (u v : Word (Token α β)) : Word (Tape α β) := u.map Sum.inl ++ v.map Sum.inr

@[simp] theorem uncut (u v : Word (Token α β)) : (cut u v).map forget = u ++ v := by
  simp [cut,forget,List.map_map,Function.comp_def]

def src (v : Word (Token α β)) := v.flatMap leftLetters

private def letter : Token α β → Option (Option β) :=
  Sum.elim (fun _ => none) (fun x => some (x.map Prod.fst))

private def ended : Token α β → Bool :=
  Sum.elim (fun _ => false) (fun x => (x.map Prod.snd).getD false)

private def block : Word (Option β) → Word β
  | [] => []
  | a :: v => (if v.any Option.isNone then [] else a.toList) ++ block v

def key (v : Word (Token α β)) := block (v.flatMap (fun x => (letter x).toList))

def Matches (v : Word (Token α β)) (y : Word β) :=
  (v.getLast?.map ended).getD false = true ∧ key v <+: y ∧ (key v).length ≤ (src v).length

def First (v : Word (Token α β)) (y : Word β) :=
  Matches v y ∧ ¬∃ u, u <+: v.dropLast ∧ u ≠ [] ∧ Matches u y

def Request (A : Advice α β) (c : ℕ) (z : Word (Tape α β)) :=
  Ordered z ∧ ∃ s, First (z.flatMap leftLetters) (A (src (z.map forget) ++ s)) ∧
    (key (z.flatMap leftLetters)).length + c*s.length ≤ (src (z.map forget)).length

private theorem unique {u v w : Word (Token α β)} {y : Word β}
    (hu : u <+: w) (hv : v <+: w) (a : First u y) (b : First v y) : u = v := by
  have le {s t : Word (Token α β)} (pre : s <+: t) (x : First s y) (z : First t y) : s = t := by
    refine pre.eq_of_length_le (le_of_not_gt fun lt => z.2 ⟨s,?_,?_,x.1⟩)
    · rw [List.dropLast_eq_take]
      exact UniformLocal.prefix_of_shorter pre _ (by omega)
    · rintro rfl;exact Bool.false_ne_true x.1.1
  exact (List.prefix_or_prefix_of_prefix hu hv).elim (fun h => le h a b) (fun h => (le h b a).symm)

theorem bounded (h : A.HasPrefixMenu K c) : BoundedFibers forget {z | Request A c z} K := by
  classical
  intro w
  obtain ⟨s,size,hit⟩ := h (src w)
  let pred := fun y : Word β => fun u => u <+: w ∧ First u y
  let pick := fun y => if h : ∃ u, pred y u then h.choose else []
  refine ⟨s.image (fun y => cut (pick y) (w.drop (pick y).length)),
    Finset.card_image_le.trans size,?_⟩
  rintro _ ⟨⟨u,v,rfl⟩,t,first,cost⟩ rfl
  change First ((cut u v).flatMap leftLetters) _ at first
  simp only [cut,left_eq] at first cost
  obtain ⟨y,hy,pre,len⟩ := hit t
  have ahead : key u <+: y := by
    rcases List.prefix_or_prefix_of_prefix first.1.2.1 pre with sub|sub
    · exact sub
    rw [sub.eq_of_length_le (by omega)]
  have ok : pred y u := by
    refine ⟨by simp [forget,Function.comp_def],⟨first.1.1,ahead,first.1.2.2⟩,?_⟩
    rintro ⟨x,p,ne,stop,sub,le⟩
    exact first.2 ⟨x,p,ne,stop,sub.trans pre,le⟩
  have choice : pick y = u := by
    have some : ∃ r, pred y r := ⟨_,ok⟩
    unfold pick
    rw [dite_eq_left some]
    exact unique some.choose_spec.1 ok.1 some.choose_spec.2 ok.2
  exact Finset.mem_image.mpr ⟨y,hy,by simp [choice,cut,forget,Function.comp_def]⟩

section Tests

variable [Alphabet α] [Alphabet β] [Alphabet X]

private def selector (f : X → Option (Option β)) : FiniteStateTransducer X (Option β) where
  Q := Bool × Option β
  q0 := (false,none)
  δ q x := (q.1 || (f x).toList.any Option.isNone,if q.1 then none else (f x).join)
  f := Prod.snd

omit [Alphabet X] in
private theorem selected (f : X → Option (Option β)) (w : Word X) :
    ((selector f).scanr w).flatMap Option.toList =
      block (w.flatMap (fun a => (f a).toList)) := by
  have state (v : Word X) : ((selector f).scanr_reduce v).1 =
      (v.flatMap (fun a => (f a).toList)).any Option.isNone := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      rw [scanr_reduce_cons,List.flatMap_cons,List.any_append, Bool.or_comm]
      change (((selector f).scanr_reduce v).1 || (f x).toList.any Option.isNone) = _
      rw [ih]
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [scanr_cons,List.flatMap_cons,ih,List.flatMap_cons]
    change (if ((selector f).scanr_reduce w).1 then none else (f x).join).toList ++ _ = _
    rw [state]
    cases e : f x with
    | none => simp
    | some a =>
      simp only [Option.join_some,Option.toList_some,List.singleton_append,block]
      split <;> rfl

private theorem on_block (f : X → Option (Option β)) (P : Word X → Word β → Prop)
    (t : Test fun w : Word (X × Option β) =>
      P (w.map Prod.fst) ((w.map Prod.snd).flatMap Option.toList)) :
    Test fun w => P w (block (w.flatMap (fun a => (f a).toList))) := by
  refine (t.read (Advice.rt_closed_retainInput _ (Fractional.scanAsTwoStage
    (selector f)).rt_closed)).congr ?_
  intro w
  rw [Advice.retainInput_fst,Advice.retainInput_snd]
  exact iff_of_eq (congrArg (P w) (selected f w))

private def Good (w : Word (Token (α × β) β)) :=
  (w.getLast?.map ended).getD false = true ∧ key w <+: (src w).map Prod.snd

private theorem good_test : Test (Good (α := α) (β := β)) := by
  have stop : Test fun v : Word (Token (α × β) β) =>
      (v.getLast?.map ended).getD false = true := by
    refine (Test.fold (fun _ (x : Token (α × β) β) => ended x) false (· = true)).congr fun v => ?_
    cases v using List.reverseRecOn <;> simp [List.foldl_append]
  apply stop.conj
  apply on_block letter (fun v a => a <+: (src v).map Prod.snd)
  simp only [src,List.map_flatMap,List.flatMap_map]
  exact Test.isPrefix _ _

private def lower : Token (α × β) β → Token α β := Sum.map Prod.fst id

private def erase : Tape (α × β) β → Tape α β := Sum.map lower lower

private def raw (v : Word (Tape (α × β) β)) := src (v.map forget)

omit [Alphabet α] [Alphabet β] in
private theorem mapped (v : Word (Token (α × β) β)) :
    src (v.map lower) = (src v).map Prod.fst ∧ key (v.map lower) = key v ∧
    ((v.map lower).getLast?.map ended) = (v.getLast?.map ended) := by
  have a (x : Token (α × β) β) : leftLetters (lower x) = (leftLetters x).map Prod.fst := by
    cases x <;> rfl
  have b (x : Token (α × β) β) : letter (lower x) = letter x := by cases x <;> rfl
  have d (x : Token (α × β) β) : ended (lower x) = ended x := by cases x <;> rfl
  simp only [src,key,List.map_flatMap,List.flatMap_map,List.getLast?_map,Option.map_map,
    Function.comp_def,a,b,d,and_self]

omit [Alphabet α] [Alphabet β] in
private theorem track (z : Word (Tape (α × β) β)) :
    src ((z.map erase).map forget) = (raw z).map Prod.fst ∧
    (z.map erase).flatMap leftLetters = (z.flatMap leftLetters).map lower := by
  have same (x : Tape (α × β) β) : forget (erase x) = lower (forget x) := by cases x <;> rfl
  have left (x : Tape (α × β) β) :
      leftLetters (erase x) = (leftLetters x).map lower := by cases x <;> rfl
  refine ⟨?_,by simp only [List.flatMap_map,List.map_flatMap,left]⟩
  rw [show (z.map erase).map forget = (z.map forget).map lower by
    simp only [List.map_map,Function.comp_def,same]]
  exact (mapped _).1

omit [Alphabet α] [Alphabet β] in
private theorem good_iff {v : Word (Token (α × β) β)} {y : Word β}
    (sub : (src v).map Prod.snd <+: y) : Good v ↔ Matches (v.map lower) y := by
  obtain ⟨a,b,d⟩ := mapped v
  rw [Good,Matches,a,b,d,List.length_map]
  refine and_congr_right fun _ => ⟨fun h => ⟨h.trans sub,by simpa using h.length_le⟩,?_⟩
  rintro ⟨pre,len⟩
  rw [List.prefix_iff_eq_take.mp sub,List.length_map]
  exact UniformLocal.prefix_of_shorter pre _ len

private theorem first_test :
    Test fun v : Word (Token (α × β) β) =>
      First (v.map lower) ((src v).map Prod.snd) := by
  refine (good_test.conj (Chunks.prior good_test.somePrefix).neg).congr fun v => ?_
  rw [First,← good_iff List.prefix_rfl,← List.map_dropLast]
  refine and_congr_right fun _ => not_congr ?_
  have pre {u} (p : u <+: v.dropLast) :
      (src u).map Prod.snd <+: (src v).map Prod.snd :=
    ((p.trans (List.dropLast_prefix _)).flatMap _).map _
  constructor
  · rintro ⟨u,p,ne,yes⟩
    exact ⟨_,p.map lower,by simp [ne],(good_iff (pre p)).mp yes⟩
  rintro ⟨x,p,ne,yes⟩
  obtain ⟨u,h,rfl⟩ := List.prefix_map_iff.mp p
  exact ⟨u,h,by simpa using ne,(good_iff (pre h)).mpr yes⟩

omit [Alphabet α] [Alphabet β] in
private theorem first_extend {v : Word (Token (α × β) β)} {y : Word β}
    (sub : (src v).map Prod.snd <+: y) :
    First (v.map lower) ((src v).map Prod.snd) ↔ First (v.map lower) y := by
  have same (t) (h : t <+: v.map lower) : Matches t ((src v).map Prod.snd) ↔ Matches t y := by
    obtain ⟨u,hu,rfl⟩ := List.prefix_map_iff.mp h
    exact (good_iff ((hu.flatMap leftLetters).map Prod.snd)).symm.trans
      (good_iff (((hu.flatMap leftLetters).map Prod.snd).trans sub))
  refine and_congr (same _ List.prefix_rfl) (not_congr (exists_congr fun u =>
    and_congr_right fun h => and_congr_right fun _ => same _ (h.trans (List.dropLast_prefix _))))

private theorem length_test (f : X → Option (Option β)) (l r : X → Word Unit) :
    Test fun w => (block (w.flatMap fun a => (f a).toList)).length + (w.flatMap l).length ≤
      (w.flatMap r).length := by
  apply on_block f (fun w b => b.length + (w.flatMap l).length ≤ (w.flatMap r).length)
  let emit := fun x : X × Option β => (x.2.toList.map (fun _ => ())) ++ l x.1
  refine (Test.isPrefix emit (fun x => r x.1)).congr fun w => ?_
  have len : (w.flatMap emit).length =
      ((w.map Prod.snd).flatMap Option.toList).length + ((w.map Prod.fst).flatMap l).length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [emit,List.map_cons,List.flatMap_cons,List.length_append,List.length_map]
      omega
  rw [List.flatMap_map Prod.fst r]
  generalize eq : w.flatMap emit = a at len ⊢
  generalize w.flatMap (fun x => r x.1) = b
  have ua := List.eq_replicate_of_mem (l := a) (a := ()) fun _ _ => rfl
  have ub := List.eq_replicate_of_mem (l := b) (a := ()) fun _ _ => rfl
  conv_lhs => rw [ua,ub,List.prefix_replicate_iff]
  simp only [List.length_replicate,len,and_true]

private theorem paid (cl : A.rt_closed) (pos : 0 < c) (read : X → Word (α × β))
    (width : ∀ a, (read a).length ≤ 1) (f : X → Option (Option β)) :
    Projected fun w : Word X => ∃ s : Word α,
      (w.flatMap read).map Prod.snd <+: A ((w.flatMap read).map Prod.fst ++ s) ∧
      (block (w.flatMap fun a => (f a).toList)).length + c*s.length ≤ (w.flatMap read).length := by
  let bit := Sum.elim f (fun _ : α => none)
  let cost := Sum.elim (fun _ : X => []) (fun _ : α => List.replicate c ())
  let count := Sum.elim (fun x => (read x).map (fun _ => ())) (fun _ : α => [])
  let lift := fun a : α × β => (a.1,some a.2)
  let emit := Sum.elim (fun x => (read x).map lift) (fun a : α => [(a,none)])
  let out := fun x : α × Option β => x.2.toList
  have check := (Advice.MenuLinks.output_test cl Prod.fst out []).flatMap emit
  refine ((check.conj (length_test bit cost count)).projectShortSuffix).congr fun w => ?_
  have tape (s : Word α) :
      (w.map Sum.inl ++ s.map Sum.inr).flatMap emit =
        (w.flatMap read).map lift ++ s.map (·,none) := by
    simp [emit,List.map_eq_flatMap,List.flatMap_assoc]
  have value (s : Word α) :
      ((w.flatMap read).map lift ++ s.map (·,none)).flatMap out = (w.flatMap read).map Prod.snd := by
    rw [List.flatMap_append,List.flatMap_map,List.flatMap_map]
    change (w.flatMap read).flatMap (fun a => [a.2]) ++ s.flatMap (fun _ => []) = _
    simp [← List.map_eq_flatMap]
  have empty {Y Z : Type} (v : Word Y) : v.flatMap (fun _ => ([] : Word Z)) = [] := by simp
  have charge (s : Word α) :
      (s.flatMap fun _ => List.replicate c ()).length = c*s.length := by
    simp [List.length_flatMap,List.map_const',Nat.mul_comm]
  refine exists_congr fun s => ?_
  simp only [tape,value,List.append_nil,List.map_append,List.map_map,Function.comp_def,lift,
    List.map_id',List.flatMap_append,List.flatMap_map,bit,cost,count,Sum.elim_inl,Sum.elim_inr,
    Option.toList_none,empty,List.nil_append,List.append_nil,charge,← List.map_flatMap,
    List.length_map]
  refine and_iff_right_of_imp fun h => ?_
  have := Chunks.flatMap_length_le read width w
  have := Nat.le_mul_of_pos_left s.length pos
  omega

private theorem guess (cl : A.rt_closed) (pos : 0 < c) :
    Projected fun z : Word (Tape (α × β) β) =>
      Ordered z ∧ First ((z.flatMap leftLetters).map lower)
        ((src (z.flatMap leftLetters)).map Prod.snd) ∧
      ∃ s, (raw z).map Prod.snd <+: A ((raw z).map Prod.fst ++ s) ∧
        (key (z.flatMap leftLetters)).length + c*s.length ≤ (raw z).length := by
  let read := fun x : Tape (α × β) β => leftLetters (forget x)
  let f : Tape (α × β) β → Option (Option β) := Sum.elim letter (fun _ => none)
  have width (x) : (read x).length ≤ 1 := by
    unfold read
    cases forget x <;> simp [leftLetters]
  refine (Projected.of_test ordered).conj ((Projected.of_test
    (first_test.flatMap leftLetters)).conj ((paid cl pos read width f).congr fun w => ?_))
  have eq (x : Tape (α × β) β) : (f x).toList =
      (leftLetters x).flatMap (fun a => (letter a).toList) := by
    cases x <;> simp [f,leftLetters]
  simp only [raw,src,key,List.flatMap_map,List.flatMap_assoc,read,eq]

omit [Alphabet α] [Alphabet β] in
private theorem label (v : Word (Token α β)) (y : Word β) (len : (src v).length ≤ y.length) :
    ∃ u : Word (Token (α × β) β), u.map lower = v ∧
      (src u).map Prod.snd = y.take (src v).length := by
  induction v generalizing y with
  | nil => exact ⟨[],rfl,by simp [src]⟩
  | cons a v ih =>
    cases a with
    | inl a =>
      cases y with
      | nil => simp [src,leftLetters] at len
      | cons b y =>
        obtain ⟨u,h,e⟩ := ih y (by simpa [src,leftLetters] using len)
        exact ⟨.inl (a,b) :: u,by simp [lower] at h ⊢;exact h,by
          simpa [src,leftLetters] using e⟩
    | inr a =>
      obtain ⟨u,h,e⟩ := ih y (by simpa [src,leftLetters] using len)
      exact ⟨.inr a :: u,by simp [lower] at h ⊢;exact h,by simpa [src,leftLetters] using e⟩

omit [Alphabet α] [Alphabet β] in
private theorem erase_cut (u v : Word (Token (α × β) β)) :
    (cut u v).map erase = cut (u.map lower) (v.map lower) := by
  simp [cut,List.map_map,Function.comp_def,erase]

theorem projected (cl : A.rt_closed) (pos : 0 < c) : Projected (Request A c) := by
  obtain ⟨Z,inst,f,R,test,eq⟩ := guess cl pos
  refine (test.project (erase ∘ f)).congr fun z => ?_
  have spec (v : Word (Tape (α × β) β)) (ord : Ordered v)
      (s : Word α) (sub : (raw v).map Prod.snd <+: A ((raw v).map Prod.fst ++ s)) :
      First ((v.flatMap leftLetters).map lower) ((src (v.flatMap leftLetters)).map Prod.snd) ↔
        First ((v.map erase).flatMap leftLetters) (A (src ((v.map erase).map forget) ++ s)) := by
    rw [(track v).1,(track v).2]
    apply first_extend
    refine List.IsPrefix.trans ?_ sub
    obtain ⟨u,w,rfl⟩ := ord
    rw [left_eq]
    change (src u).map Prod.snd <+: (src ((cut u w).map forget)).map Prod.snd
    rw [uncut]
    exact ((List.prefix_append _ _).flatMap _).map _
  constructor
  · rintro ⟨w,h,rfl⟩
    let v := w.map f
    obtain ⟨ord,first,s,sub,size⟩ := (iff_of_eq (congrFun eq v)).mpr ⟨w,h,rfl⟩
    rw [← List.map_map]
    refine ⟨?_,s,(spec v ord s sub).mp first,?_⟩
    · change Ordered (v.map erase)
      obtain ⟨u,t,hv⟩ := ord
      change v = cut u t at hv
      rw [hv,erase_cut]
      exact ⟨_,_,rfl⟩
    change (key ((v.map erase).flatMap leftLetters)).length + _ ≤
      (src ((v.map erase).map forget)).length
    rwa [(track v).1,(track v).2,(mapped _).2.1,List.length_map]
  rintro ⟨⟨u,t,rfl⟩,s,first,cost⟩
  let y := A (src (u ++ t) ++ s)
  have size : (src u).length + (src t).length ≤ y.length := by simp [y,src]
  obtain ⟨a,ha,ea⟩ := label u y (by omega)
  obtain ⟨b,hb,eb⟩ := label t (y.drop (src u).length) (by rw [List.length_drop];omega)
  let v := cut a b
  have e : v.map erase = cut u t := by rw [erase_cut,ha,hb]
  have srcEq : (raw v).map Prod.fst = src (u ++ t) := by rw [← (track v).1,e,uncut]
  have sub : (raw v).map Prod.snd <+: A ((raw v).map Prod.fst ++ s) := by
    rw [srcEq]
    change (src ((cut a b).map forget)).map Prod.snd <+: y
    rw [uncut,show src (a ++ b) = src a ++ src b from List.flatMap_append,List.map_append,ea,eb]
    exact ⟨(y.drop (src u).length).drop (src t).length,by
      rw [List.append_assoc,List.take_append_drop,List.take_append_drop]⟩
  have ord : Ordered v := ⟨a,b,rfl⟩
  obtain ⟨w,h,hw⟩ := (iff_of_eq (congrFun eq v)).mp ⟨ord,(spec v ord s sub).mpr
    (by rw [e];exact first),s,sub,by
      have := cost
      change (key ((cut u t).flatMap leftLetters)).length + _ ≤
        (src ((cut u t).map forget)).length at this
      rwa [← e,(track v).1,(track v).2,(mapped _).2.1,List.length_map] at this⟩
  exact ⟨w,h,by rw [← List.map_map,hw,e];rfl⟩

end Tests

variable {I : Type}

private def data (b : β) : Token α β := .inr (some (b,false))

private def body (t : Word β × β) : Word (Token α β) := .inr none :: t.1.map data

private def entry (t : Word β × β) : Word (Token α β) :=
  body t ++ [.inr (some (t.2,true))]

private def table (p : Word α) (k : I → Word β × β) (l : List I) : Word (Token α β) :=
  p.map Sum.inl ++ l.flatMap (fun i => entry (k i))

private theorem table_snoc (p : Word α) (k : I → Word β × β) (l : List I) (i : I) :
    table p k (l ++ [i]) = table p k l ++ entry (k i) := by
  simp [table]

private theorem source (p : Word α) (k : I → Word β × β) (l : List I) :
    src (table p k l) = p := by
  have empty (t : Word β × β) : (entry t : Word (Token α β)).flatMap leftLetters = [] := by
    simp [entry,body,data,List.flatMap_map,leftLetters]
  rw [src,table,List.flatMap_append,List.flatMap_assoc]
  simp [empty,List.flatMap_map,leftLetters]

private theorem last_key (p : Word α) (k : I → Word β × β) (l : List I) (i : I) :
    key (table p k (l ++ [i])) = (k i).1 ++ [(k i).2] := by
  have raw (v : Word β) : block (v.map some) = v := by
    induction v with
    | nil => rfl
    | cons a v ih => simp [block,ih]
  have reset (u : Word (Option β)) (v : Word β) : block (u ++ none :: v.map some) = v := by
    induction u with
    | nil => simp [block,raw]
    | cons a u ih =>
      rw [List.cons_append,block,List.any_append]
      simp only [List.any_cons,Option.isNone_none,Bool.true_or,Bool.or_true,ite_true,List.nil_append,ih]
  have code (t : Word β × β) : (entry t : Word (Token α β)).flatMap
      (fun x => (letter x).toList) = none :: (t.1 ++ [t.2]).map some := by
    simp [entry,body,letter,data,List.flatMap_map,← List.map_eq_flatMap]
  rw [key,table_snoc,List.flatMap_append,code,reset]

private theorem trim {u v t : Word (Token α β)}
    (quiet : ∀ a ∈ t, ended a = false)
    (h : u <+: v ++ t) (stop : (u.getLast?.map ended).getD false = true) : u <+: v := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append v t) with le|⟨s,rfl⟩
  · exact le
  cases s using List.reverseRecOn with
  | nil => simp
  | append_singleton s a =>
    have mem := (List.prefix_append_right_inj _).mp h
    have := quiet a (mem.mem (by simp))
    simp [← List.append_assoc,this] at stop

private theorem earlier {p : Word α} {k : I → Word β × β} {l : List I} {u : Word (Token α β)}
    (h : u <+: table p k l) (stop : (u.getLast?.map ended).getD false = true) :
    ∃ j ∈ l, key u = (k j).1 ++ [(k j).2] := by
  induction l using List.reverseRecOn with
  | nil =>
    have : u <+: [] := trim (v := []) (t := p.map Sum.inl)
      (by simp [ended]) (by simpa [table] using h) stop
    rw [this.eq_of_length_le (by simp)] at stop
    contradiction
  | append_singleton l i ih =>
    by_cases e : u = table p k (l ++ [i])
    · exact ⟨i,by simp,by rw [e,last_key]⟩
    have lt := lt_of_le_of_ne h.length_le (fun eq => e (h.eq_of_length eq))
    have sub := UniformLocal.prefix_of_shorter h _ (Nat.le_sub_one_of_lt lt)
    rw [← List.dropLast_eq_take,table_snoc,entry,← List.append_assoc,List.dropLast_concat] at sub
    obtain ⟨j,mem,eq⟩ := ih (trim (by simp [body,data,ended]) sub stop)
    exact ⟨j,List.mem_append_left _ mem,eq⟩

def ticket (p : Word α) (k : I → Word β × β) (l : List I) (i : I) (r : List I) :
    Word (Tape α β) :=
  cut (table p k (l ++ [i])) (r.flatMap fun j => entry (k j))

theorem ticket_word (p : Word α) (k : I → Word β × β) (l : List I) (i : I) (r : List I) :
    (ticket p k l i r).map forget = table p k (l ++ i :: r) := by
  rw [ticket,uncut]
  simp [table]

theorem ticket_inj (p : Word α) (k : I → Word β × β) {l r m n : List I} {i j : I}
    (same : l ++ i :: r = m ++ j :: n)
    (eq : ticket p k l i r = ticket p k m j n) : i = j := by
  have count (s : List I) : (table p k s).countP ended = s.length := by
    induction s using List.reverseRecOn with
    | nil => simp [table,List.countP_map,ended,Function.comp_def]
    | append_singleton t a ih =>
      rw [table_snoc,List.countP_append,ih]
      simp [entry,body,data,ended,List.countP_map,Function.comp_def]
  have len := congrArg (fun z => (z.flatMap leftLetters).countP ended) eq
  simp only [ticket,cut,left_eq,count,List.length_append,List.length_singleton] at len
  exact (List.cons.inj (List.append_inj_right same (by omega))).1

theorem request_ticket (p s : Word α) (k : I → Word β × β) (l : List I) (i : I) (r : List I)
    (pre : (k i).1 ++ [(k i).2] <+: A (p ++ s))
    (len : ((k i).1 ++ [(k i).2]).length + c*s.length ≤ p.length)
    (skip : ∀ j ∈ l, ¬ (k j).1 ++ [(k j).2] <+: A (p ++ s)) :
    Request A c (ticket p k l i r) := by
  refine ⟨⟨_,_,rfl⟩,s,?_⟩
  rw [ticket_word,source]
  simp only [ticket,cut,left_eq,First,Matches,last_key,source]
  refine ⟨⟨⟨?_,pre,by omega⟩,?_⟩,len⟩
  · rw [table_snoc,entry,← List.append_assoc,List.getLast?_concat];rfl
  rintro ⟨u,h,_,stop,sub,_⟩
  rw [table_snoc,entry,← List.append_assoc,List.dropLast_concat] at h
  obtain ⟨j,mem,eq⟩ := earlier (trim (by simp [body,data,ended]) h stop) stop
  exact skip j mem (eq ▸ sub)

theorem ticket_rows (π : X → α) (k : Word X → I → Word β × β)
    (rows : ∀ i, Rows fun w => (k w i).1) (last : ∀ w i, (k w i).2 = (k [] i).2)
    (l : List I) (i : I) (r : List I) :
    Rows fun w => ticket (w.map π) (k w) l i r := by
  have one (j : I) : Rows fun w => (entry (k w j) : Word (Token α β)) := by
    simp only [entry,body,last]
    exact ((Rows.const [.inr none]).append ((rows j).map data)).append (Rows.const _)
  have head : Rows fun w : Word X => ((w.map π).map Sum.inl : Word (Token α β)) := by
    simpa only [List.map_map,← List.map_eq_flatMap,List.append_nil,Function.comp_def] using
      Rows.basic (fun x => [(Sum.inl (π x) : Token α β)]) []
  exact ((head.append (Rows.many _ one)).map Sum.inl).append ((Rows.many _ one).map Sum.inr)

/-- The list bound is chosen *before* the alphabet and number of keys.
A key of highest priority among all matches must survive if it fits. -/
def Screens (A : Advice α β) (c r : ℕ) :=
  ∀ {X I : Type} [Alphabet X] (π : X → α) (s : Finset I) (priority : I → ℕ)
    (k : Word X → I → Word β) (b : I → β), (∀ i, Rows fun w => k w i) →
    ∃ keep : Word X → Finset I, (∀ i, Test fun w => i ∈ keep w) ∧
      (∀ w, (keep w).card ≤ r) ∧
      ∀ w t i, i ∈ s → k w i ++ [b i] <+: A (w.map π ++ t) →
        (k w i ++ [b i]).length + c*t.length ≤ (w.map π).length →
        (∀ j ∈ s, j ≠ i → priority i ≤ priority j → ¬ k w j ++ [b j] <+: A (w.map π ++ t)) →
        i ∈ keep w

theorem screens [Alphabet α] [Alphabet β] (lists : RtListCover 1) (cl : A.rt_closed)
    (pos : 0 < c) (menu : A.HasPrefixMenu K c) : ∃ r, Screens A c r := by
  classical
  obtain ⟨r,D,hit,rt,few,_⟩ := lists.of_unique K _ _ forget _ (projected cl pos) (bounded menu)
  refine ⟨r,?_⟩
  intro X I _ π s priority k b rows
  let le := fun i j => decide (priority j ≤ priority i)
  let l := s.toList.mergeSort le
  have perm : l.Perm s.toList := List.mergeSort_perm ..
  have sorted : l.Pairwise (fun i j => priority j ≤ priority i) := by
    have h := List.pairwise_mergeSort (le := le)
      (by simp [le];intros;omega) (by simp [le];intros;omega) s.toList
    simpa only [le,decide_eq_true_eq] using h
  have place (i) (hi : i ∈ s) : ∃ u v, l = u ++ i :: v :=
    List.mem_iff_append.mp (perm.mem_iff.mpr (Finset.mem_toList.mpr hi))
  choose! u v split using place
  let keys := fun w i => (k w i,b i)
  let ask := fun w i => ticket (w.map π) (keys w) (u i) i (v i)
  let keep := fun w => s.filter fun i => ask w i ∈ D
  refine ⟨keep,fun i => ?_,fun w => ?_,?_⟩
  · by_cases hi : i ∈ s
    · exact ((ticket_rows π keys rows (fun _ _ => rfl) (u i) i (v i)).test lists.images
        (Test.iff_rt.mpr rt)).congr fun w => by simp [keep,hi,ask]
    exact (Test.fold (fun _ _ => ()) () (fun _ => False)).congr fun w => by simp [keep,hi]
  · obtain ⟨t,size,cover⟩ := few (table (w.map π) (keys w) l)
    apply le_trans _ size
    apply Finset.card_le_card_of_injOn (ask w)
    · intro i hi
      obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hi
      exact cover _ yes (by rw [split i mem];exact ticket_word ..)
    intro i hi j hj eq
    exact ticket_inj _ _ ((split i (Finset.mem_filter.mp hi).1).symm.trans
      (split j (Finset.mem_filter.mp hj).1)) eq
  intro w t i mem pre len skip
  refine Finset.mem_filter.mpr ⟨mem,hit _ (request_ticket _ t _ _ _ _ pre len ?_)⟩
  intro j hj
  have nodup := perm.nodup_iff.mpr s.nodup_toList
  have hs : j ∈ s := Finset.mem_toList.mp (perm.mem_iff.mp (by
    rw [split i mem];exact List.mem_append_left _ hj))
  rw [split i mem] at nodup sorted
  exact skip j hs ((List.nodup_append.mp nodup).2.2 j hj i (by simp))
    ((List.pairwise_append.mp sorted).2.2 j hj i (by simp))

end CellularAutomata.MenuLanguage.Dictionary
