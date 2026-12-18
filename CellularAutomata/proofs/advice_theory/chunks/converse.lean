import CellularAutomata.proofs.advice_theory.chunks.observable
import CellularAutomata.proofs.advice_theory.chunks.selection

/-!
# Reducing the prefix-menu converse to separation of disjoint images

On a proposed log of bounded updates, test for a short suffix that was
covered before a move but not after it. One permanent empty entry covers
longer suffixes. Even on histories containing mistakes there is always
a move preserving *all remaining* requests. This totality lets us choose
by separation without deciding whether a given move is correct.
-/

namespace CellularAutomata.Advice

open MenuTests

variable {α β X I : Type} {A : Advice α β} {K c : ℕ}

namespace MenuLinks

def Ready [DecidableEq β] (A : Advice α β) (c : ℕ) (p : Word α)
    (u : I → Word β) := (∃ i, u i = []) ∧ Valid A c p u

theorem ready_iff [DecidableEq β] (pos : 0 < c) (p : Word α) (u : I → Word β) :
    Ready A c p u ↔ (∃ i, u i = []) ∧ (∀ i j, ∃ k, u k = fork (u i) (u j)) ∧
      ∀ s : Word α, s.length ≤ p.length → ∃ i, u i <+: A (p ++ s) ∧
        p.length - c*s.length ≤ (u i).length := by
  unfold Ready Valid
  refine and_congr_right fun un => and_congr_right fun _ => ⟨fun all s _ => all s,?_⟩
  intro hit s
  by_cases short : s.length ≤ p.length
  · exact hit s short
  obtain ⟨i,eq⟩ := un
  have := Nat.le_mul_of_pos_left s.length pos
  exact ⟨i,by rw [eq];exact List.nil_prefix,by omega⟩

theorem fork_eq [DecidableEq β] (z x y : Word β) :
    z = fork x y ↔ (z <+: x ∧ z <+: y) ∧
      ∀ a, ¬ (z ++ [a] <+: x ∧ z ++ [a] <+: y) := by
  simp only [← prefix_fork]
  constructor
  · rintro rfl
    refine ⟨List.prefix_rfl,fun a pre => ?_⟩
    simpa using pre.length_le
  · rintro ⟨⟨t,eq⟩,maximal⟩
    cases t with
    | nil => simpa using eq
    | cons a t => exact (maximal a ⟨t,by simpa using eq⟩).elim

variable [Alphabet α] [Alphabet β] [Alphabet X] [Alphabet I]

def Shape (u : I → Word β) :=
  (∃ i, u i = []) ∧ ∀ i j, ∃ k, u k = fork (u i) (u j)

def Keeps (A : Advice α β) (c : ℕ) (w : Word α) (u v : I → Word β) :=
  Shape u → Shape v ∧ ∀ s, Hits A c w u (c+1) s → Hits A c w v 0 s

omit [Alphabet α] [Alphabet I] in
private theorem Keeps.ready {p : Word α} {a : α} {u v : I → Word β}
    (h : Keeps A c (p ++ [a]) u v) (prev : Ready A c p u) : Ready A c (p ++ [a]) v := by
  obtain ⟨shape,keep⟩ := h ⟨prev.1,prev.2.1⟩
  exact ⟨shape.1,shape.2,fun s => keep s (Hits.prev p a u prev.2 s)⟩

private theorem fork_test (z x y : X → Word β) :
    Test fun w => w.flatMap z = fork (w.flatMap x) (w.flatMap y) := by
  have both (a : Word β) := (Test.prefixAppend z x a).conj (Test.prefixAppend z y a)
  refine ((both []).conj (Test.all fun a => (both [a]).neg)).congr ?_
  exact fun w => by simp only [List.append_nil,fork_eq]

omit [Alphabet β] in
private theorem length_test (f : X → Word β) (r : ℕ) :
    Test fun w => w.length ≤ (w.flatMap f).length + r := by
  refine (Test.prefixEnds (fun _ => [()]) (fun x => (f x).map (fun _ => ())) []
    (List.replicate r ())).congr ?_
  intro w
  rw [List.append_nil,← List.map_flatMap,← List.map_eq_flatMap]
  simp [List.map_const',List.replicate_append_replicate,List.prefix_replicate_iff]

theorem output_test (cl : A.rt_closed)
    (π : X → α) (f : X → Word β) (z : Word β) :
    Test fun w => w.flatMap f ++ z <+: A (w.map π) := by
  obtain ⟨C,ok⟩ := Test.prefixAppend (fun x : X × β => f x.1) (fun x => [x.2]) z
  let elim := cl X π
  refine ⟨elim.map C,fun w => ?_⟩
  rw [elim.spec]
  change (A.lift π).annotate w ∈ C.L ↔ _
  rw [ok]
  dsimp only
  rw [← List.flatMap_map Prod.fst f,← List.map_eq_flatMap,annotate,
    List.map_snd_zip (by simp),List.map_fst_zip (by simp)]
  rfl

theorem hits_test (cl : A.rt_closed) (c r : ℕ)
    (π : X → α) (f : I → X → Word β) (z : I → Word β) :
    ∃ P : Word (X ⊕ α) → Prop, Test P ∧ ∀ (w : Word X) (s : Word α),
      P (w.map Sum.inl ++ s.map Sum.inr) ↔
      Hits A c (w.map π) (fun i => w.flatMap (f i) ++ z i) r s := by
  let emit := fun i => Sum.elim (f i) (fun _ : α => [])
  let pad := fun _ : α => List.replicate (c+1) (default : β)
  let count := fun i => Sum.elim (f i) pad
  have good := Test.any fun i => (output_test cl (Sum.elim π id) (emit i) (z i)).conj
    (length_test (count i) ((z i).length+r))
  refine ⟨_,good,fun w s => exists_congr fun i => ?_⟩
  have empty : s.flatMap (fun _ => ([] : Word β)) = [] := by simp
  have size : (s.flatMap pad).length = (c+1)*s.length := by
    simp [List.length_flatMap,pad,List.map_const',Nat.mul_comm]
  simp only [emit,count,List.flatMap_append,List.flatMap_map,Sum.elim_inl,Sum.elim_inr,
    List.map_append,List.map_map,Function.comp_def,id_eq,List.map_id',empty,List.append_nil,
    List.length_append,List.length_map,size,Nat.succ_mul]
  refine and_congr Iff.rfl ?_
  change w.length + s.length ≤ (w.flatMap (f i)).length + (c*s.length + s.length) +
    ((z i).length + r) ↔ _
  omega

theorem shape_test (f : I → X → Word β) (z : I → Word β) :
    Test fun w => Shape (fun i => w.flatMap (f i) ++ z i) := by
  let F := fun i (x : Option X) => x.elim (z i) (f i)
  have empty : Test fun w => ∃ i, w.flatMap (F i) = [] := by
    apply Test.any
    intro i
    refine (Test.equal (F i) (fun _ => [])).congr fun w => ?_
    rw [show w.flatMap (fun _ => ([] : Word β)) = [] by simp]
  have closed := Test.all fun i => Test.all fun j =>
    Test.any fun k => fork_test (F k) (F i) (F j)
  exact (((empty.conj closed).snoc none).pull some).congr fun w => by
    simp [Shape,F,List.flatMap_map]

attribute [local instance] pieceAlphabet

abbrev Move (I β : Type) (c : ℕ) := I → I × Piece β c

def update (u : I → Word β) (d : Move I β c) (i : I) :=
  u (d i).1 ++ (d i).2.val

private theorem failure (cl : A.rt_closed) (pos : 0 < c)
    (π : X → α) (f : I → X → Word β) (d : Move I β c) :
    Projected fun w : Word X => let u := fun i => w.flatMap (f i)
                                ¬ Keeps A c (w.map π) u (update u d) := by
  let g := fun i => f (d i).1
  let z := fun i => (d i).2.val
  have old := shape_test f (fun _ => [])
  have new := shape_test g z
  obtain ⟨P,p,prev⟩ := hits_test cl c (c+1) π f (fun _ => [])
  obtain ⟨Q,q,next⟩ := hits_test cl c 0 π g z
  simp only [List.append_nil] at old prev
  have missed := (p.conj q.neg).projectShortSuffix
  refine ((Projected.of_test old).conj ((Projected.of_test new.neg).disj missed)).congr ?_
  intro w
  simp only [Keeps,not_imp,prev,next,g,z]
  refine and_congr_right fun _ => ?_
  rw [not_and_or]
  by_cases good : Shape (update (fun i => w.flatMap (f i)) d)
  case neg => exact iff_of_true (.inl good) (.inl good)
  change (¬Shape (update (fun i => w.flatMap (f i)) d) ∨ _) ↔ _
  simp only [good,not_true_eq_false,false_or]
  rw [not_forall]
  simp only [not_imp]
  refine exists_congr fun s => ⟨And.right,fun fail => ⟨?_,fail⟩⟩
  by_contra! long
  obtain ⟨i,eq⟩ := good.1
  have := Nat.le_mul_of_pos_left s.length pos
  exact fail.2 ⟨i,by rw [eq];exact List.nil_prefix,by rw [List.length_map];omega⟩

def play (t : Word (α × Move I β c)) :=
  t.foldl (fun u x => update u x.2) (fun _ => [])

omit [Alphabet α] [Alphabet I] [Alphabet β] in
theorem play_snoc (t : Word (α × Move I β c)) (x : α × Move I β c) :
    play (t ++ [x]) = update (play t) x.2 := by rw [play,List.foldl_append];rfl

/- The final move is the one being selected. Ignore it on the scan,
but retain its input letter and emit an empty piece in every row. -/
private noncomputable def reader (α I β : Type) [Alphabet α] [Alphabet I] [Alphabet β] (c : ℕ) :
    FiniteStateTransducer (α × Move I β c) (α × (I → Piece β c)) where
  Q := Option (I → I) × α × (I → Piece β c)
  q0 := (none,default)
  δ q x := match q.1 with
    | none => (some id,x.1,fun _ => ⟨[],by simp⟩)
    | some j => (some fun i => (x.2 (j i)).1,x.1,fun i => (x.2 (j i)).2)
  f := Prod.snd

open FiniteStateTransducer in
private theorem reader_spec (t : Word (α × Move I β c)) (j : I → I)
    (x : α × (I → Piece β c)) :
    let M := reader α I β c
    (M.scanr_q (some j,x) t).map Prod.fst = t.map Prod.fst ∧
    ∀ i, (M.scanr_q (some j,x) t).flatMap (fun y => (y.2 i).val) = play t (j i) := by
  intro M
  induction t using List.reverseRecOn generalizing j x with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | append_singleton t b ih =>
    let k := fun i => (b.2 (j i)).1
    let y := (b.1,fun i => (b.2 (j i)).2)
    have reduction : M.scanr_reduce_q (some j,x) [b] = (some k,y) := rfl
    rw [scanr_q_append,reduction,List.map_append,List.map_append,(ih k y).1,play_snoc]
    refine ⟨rfl,fun i => ?_⟩
    rw [List.flatMap_append,(ih k y).2]
    exact congrArg (_ ++ ·) (List.flatMap_singleton _ _)

theorem test_play {P : Word α → (I → Word β) → Prop}
    (test : Test fun w : Word (α × (I → Piece β c)) =>
      P (w.map Prod.fst) (fun i => w.flatMap (fun y => (y.2 i).val))) :
    Test fun t : Word (α × Move I β c) => P (t.map Prod.fst) (play t) := by
  let M := reader α I β c
  let N := {M with q0 := (some id,default)}
  refine (test.read (Fractional.scanAsTwoStage N).rt_closed).congr fun t => ?_
  have spec := reader_spec t id default
  change P ((M.scanr_q (some id,default) t).map Prod.fst)
    (fun i => (M.scanr_q (some id,default) t).flatMap (fun y => (y.2 i).val)) ↔ _
  rw [spec.1,funext spec.2]
  rfl

abbrev Slot (K : ℕ) := Option (Index K)

omit [Alphabet α] in
private theorem total (h : A.HasPrefixMenu K c) (w : Word α) (u : Slot K → Word β) :
    ∃ d : Move (Slot K) β c, Keeps A c w u (update u d) := by
  by_cases prev : Shape u
  · obtain ⟨v,closed,keep,grow⟩ := preserve h w u none prev.2
    let row := fun i : Slot K => i.elim [] v
    have ok : Keeps A c w u row := by
      refine fun _ => ⟨⟨⟨none,rfl⟩,fun i j => ?_⟩,fun s old => ?_⟩
      · cases i with
        | none => exact ⟨none,rfl⟩
        | some i =>
          cases j with
          | none => exact ⟨none,by simp [row,fork]⟩
          | some j =>
            obtain ⟨k,e⟩ := closed i j
            exact ⟨some k,e⟩
      · obtain ⟨i,good⟩ := keep s old
        exact ⟨some i,good⟩
    have extend (i : Slot K) : ∃ e : Slot K × Piece β c, row i = u e.1 ++ e.2.val := by
      cases i with
      | none =>
        obtain ⟨j,hj⟩ := prev.1
        exact ⟨(j,⟨[],by simp⟩),by simp [row,hj]⟩
      | some i =>
        obtain ⟨j,⟨z,e⟩,size⟩ := grow i
        rw [← e,List.length_append] at size
        exact ⟨(j,⟨z,by omega⟩),e.symm⟩
    choose d eq using extend
    exact ⟨d,(show row = update u d from funext eq) ▸ ok⟩
  exact ⟨default,fun shape => (prev shape).elim⟩

omit [Alphabet α] in
theorem advance_ready (h : A.HasPrefixMenu K c) (p : Word α) (a : α)
    (u : Slot K → Word β) (prev : Ready A c p u) :
    ∃ d : Move (Slot K) β c, Ready A c (p ++ [a]) (update u d) := by
  obtain ⟨d,keep⟩ := total h (p ++ [a]) u
  exact ⟨d,keep.ready prev⟩

def Policy (A : Advice α β) (c : ℕ) (I : Type) :=
  ∀ {X : Type} [Alphabet X] (π : X → α) (f : I → X → Word β),
    ∃ pick : Word X → Move I β c, (∀ d, Test fun w => pick w = d) ∧
      ∀ w, let u := fun i => w.flatMap (f i)
           Keeps A c (w.map π) u (update u (pick w))

open FiniteStateTransducer in
private theorem policy (moves : Policy A c I) :
    ∃ P : Word (α × Move I β c) → Prop, Test P ∧ P [] ∧
      ∀ t a, (∃ d, P (t ++ [(a,d)])) ∧ ∀ d, P (t ++ [(a,d)]) →
        Keeps A c (t.map Prod.fst ++ [a]) (play t) (update (play t) d) := by
  let D := Move I β c
  let X := α × (I → Piece β c)
  let emit := fun i (x : X) => (x.2 i).val
  obtain ⟨pick,tests,ok⟩ := moves Prod.fst emit
  let M := reader α I β c
  have last (d : D) : Test fun t : Word (α × D) => (t.getLast?.map Prod.snd).getD d = d := by
    refine (Test.fold (fun _ x => x.2) d (· = d)).congr fun t => ?_
    cases t using List.reverseRecOn <;> simp [List.foldl_append]
  have check := Test.any fun d =>
    (last d).conj ((tests d).read (Fractional.scanAsTwoStage M).rt_closed)
  refine ⟨_,check,⟨pick [],rfl,rfl⟩,fun t a => ?_⟩
  let x : X := (a,fun _ => ⟨[],by simp⟩)
  let v := M.scanr_q (some id,x) t ++ [x]
  have same (d : D) : M.advice (t ++ [(a,d)]) = v := by
    change M.scanr_q M.q0 _ = _
    rw [scanr_q_append]
    rfl
  have data : v.map Prod.fst = t.map Prod.fst ++ [a] := by
    unfold v
    rw [List.map_append,(reader_spec t id x).1]
    rfl
  have row (i) : v.flatMap (emit i) = play t i := by
    unfold v
    rw [List.flatMap_append,(reader_spec t id x).2,List.flatMap_singleton]
    exact List.append_nil _
  refine ⟨⟨pick v,pick v,by simp,congrArg pick (same _)⟩,?_⟩
  rintro d ⟨e,last,eq⟩
  have choice : pick v = d := (congrArg pick (same d)).symm.trans (eq.trans (by simpa using last.symm))
  have step := ok v
  change Keeps A c (v.map Prod.fst) (fun i => v.flatMap (emit i))
    (update (fun i => v.flatMap (emit i)) (pick v)) at step
  rwa [data,funext row,choice] at step

omit [Alphabet α] in
theorem observable_of_log (log : Word α → Word (α × Move I β c))
    (key : Word α → Move I β c) (first : log [] = [])
    (step : ∀ p x, log (p ++ [x]) = log p ++ [(x,key (p ++ [x]))])
    (tests : ∀ d, Test fun w => key w = d)
    (live : ∀ w, Ready A c w (play (log w))) : A.HasObservableMenuAt c := by
  let D := Move I β c
  choose C spec using tests
  let probe : A.RtProbe D :=
    { value := key
      recognizer := fun d => (C d).map_embed Prod.fst
      spec := by
        intro d w
        rw [tCellAutomatonWithAdvice.elem_L_iff,map_embed_L,annotate,
          List.map_fst_zip (by simp),spec] }
  refine ⟨I,inferInstance,fun w => play (log w),fun _ => by simp [first,play],fun w => ?_,
    D,inferInstance,probe,fun d i => ⟨(d i).1,(d i).2.val,(d i).2.property,?_⟩⟩
  · obtain ⟨i,pre,len⟩ := (live w).2.2 []
    rw [List.append_nil] at pre
    exact ⟨i,pre.eq_of_length_le (by simpa using len)⟩
  · intro p a eq
    change key _ = d at eq
    dsimp only
    rw [step,eq,play_snoc]
    rfl

theorem Policy.observable (moves : Policy A c I)
    (read : ∀ log : Word α → Word (α × Move I β c), (∀ w, (log w).map Prod.fst = w) →
      Test (fun t => log (t.map Prod.fst) = t) →
      ∀ Q, Test Q → Test fun w => Q (log w)) : A.HasObservableMenuAt c := by
  obtain ⟨P,test,nil,extend⟩ := policy moves
  obtain ⟨log,key,first,pass,input,step,tests⟩ :=
    test.select_with read nil (fun t _ a => (extend t a).1)
  refine observable_of_log log key first step tests fun w => ?_
  induction w using List.reverseRecOn with
  | nil =>
    rw [first]
    exact ⟨⟨default,rfl⟩,fun _ _ => ⟨default,rfl⟩,fun _ => ⟨default,List.nil_prefix,by simp⟩⟩
  | append_singleton p a ih =>
    have accepted := pass (p ++ [a])
    rw [step] at accepted
    have keep := (extend (log p) a).2 _ accepted
    rw [input] at keep
    rw [step,play_snoc]
    exact keep.ready ih

private theorem observable (sep : RtSeparatesImages) (h : A.HasPrefixMenu K c)
    (pos : 0 < c) (cl : A.rt_closed) : A.HasObservableMenuAt c := by
  refine Policy.observable (I := Slot K) ?_ (Test.read_of_separation sep)
  intro X _ π f
  exact Projected.choose sep (failure cl pos π f)
    (fun w => total h (w.map π) (fun i => w.flatMap (f i)))

end MenuLinks

variable [Alphabet α] [Alphabet β]

theorem chunkedAt_iff_closed_and_menu_of_separation (sep : RtSeparatesImages) (pos : 0 < c) :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ ∃ K, A.HasPrefixMenu K c := by
  refine ⟨fun h => ⟨h.chunked.closed_and_menu.1,h.prefixMenu⟩,?_⟩
  rintro ⟨⟨cl⟩,K,h⟩
  exact (MenuLinks.observable sep h pos cl).chunked cl

theorem chunked_iff_closed_and_menu_of_separation (sep : RtSeparatesImages) :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c := by
  refine ⟨IsChunked.closed_and_menu,?_⟩
  rintro ⟨closed,K,c,h⟩
  exact ((chunkedAt_iff_closed_and_menu_of_separation sep (Nat.succ_pos c)).mpr
    ⟨closed,K,h.slack (Nat.le_succ c)⟩).chunked

theorem chunkedAt_iff_closed_and_menu_of_letter_images (proj : RtLetterImages) (pos : 0 < c) :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ ∃ K, A.HasPrefixMenu K c :=
  chunkedAt_iff_closed_and_menu_of_separation proj.separates pos

/-- If RT is closed under existentially forgetting a letter track, the
purely combinatorial menu condition suffices. No effectiveness of the
menus, compatibility of neighboring menus, or bound on the depth of a
backward scan is assumed. -/
theorem chunked_iff_closed_and_menu_of_letter_images (proj : RtLetterImages) :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c :=
  chunked_iff_closed_and_menu_of_separation proj.separates

end CellularAutomata.Advice
