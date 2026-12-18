import CellularAutomata.proofs.advice_theory.chunks.observable
import CellularAutomata.proofs.advice_theory.chunks.selection

/-!
# Reducing the prefix-menu converse to direct letter images

`RtLetterImages` is an explicit hypothesis throughout the reduction.
On a proposed log of bounded updates, a backward scan can recover all
the chunks in any current entry. Test closure under common prefixes and
look for a short suffix missed by every entry. One permanent empty
entry covers longer suffixes. The linking lemma guarantees that a valid
log can always be extended, even if its earlier choices were arbitrary.
-/

namespace CellularAutomata.Advice

open MenuTests

variable {α β X I : Type} {A : Advice α β} {K c : ℕ}

namespace MenuLinks

private def Ready [DecidableEq β] (A : Advice α β) (c : ℕ) (p : Word α)
    (u : I → Word β) := (∃ i, u i = []) ∧ Valid A c p u

private theorem fork_eq [DecidableEq β] (z x y : Word β) :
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

private theorem fork_test (proj : RtLetterImages) (z x y : X → Word β) :
    Test fun w => w.flatMap z = fork (w.flatMap x) (w.flatMap y) := by
  have both (a : Word β) := (Test.prefixAppend proj z x a).conj (Test.prefixAppend proj z y a)
  refine ((both []).conj (Test.all (R := fun w a => ¬ (w.flatMap z ++ [a] <+: w.flatMap x ∧
    w.flatMap z ++ [a] <+: w.flatMap y)) fun a => (both [a]).neg)).congr ?_
  exact fun w => by simp only [List.append_nil,fork_eq]

omit [Alphabet β] in
private theorem length_test (proj : RtLetterImages) (f : X → Word β) :
    Test fun w => w.length ≤ (w.flatMap f).length := by
  refine (Test.prefixAppend proj (fun _ => [()]) (fun x => (f x).map (fun _ => ())) []).congr ?_
  intro w
  rw [List.append_nil,← List.map_flatMap,← List.map_eq_flatMap]
  simp [List.map_const',List.prefix_replicate_iff]

private theorem output_test (proj : RtLetterImages) (cl : A.rt_closed)
    (π : X → α) (f : X → Word β) :
    Test fun w => w.flatMap f <+: A (w.map π) := by
  obtain ⟨C,ok⟩ := Test.prefixAppend proj (fun x : X × β => f x.1) (fun x => [x.2]) []
  let elim := cl X π
  refine ⟨elim.map C,fun w => ?_⟩
  rw [elim.spec]
  change (A.lift π).annotate w ∈ C.L ↔ _
  rw [ok]
  dsimp only
  rw [List.append_nil,← List.flatMap_map Prod.fst f,← List.map_eq_flatMap,annotate,
    List.map_snd_zip (by simp),List.map_fst_zip (by simp)]
  rfl

private theorem covers_test (proj : RtLetterImages) (cl : A.rt_closed) (c : ℕ)
    (π : X → α) (f : I → X → Word β) :
    Test fun w => ∀ s : Word α, s.length ≤ w.length → ∃ i,
      w.flatMap (f i) <+: A (w.map π ++ s) ∧ w.length - c*s.length ≤ (w.flatMap (f i)).length := by
  let emit := fun i => Sum.elim (f i) (fun _ : α => [])
  let pad := fun _ : α => List.replicate (c+1) (default : β)
  let count := fun i => Sum.elim (f i) pad
  have good : Test fun v : Word (X ⊕ α) => ∃ i,
      v.flatMap (emit i) <+: A (v.map (Sum.elim π id)) ∧
      v.length ≤ (v.flatMap (count i)).length := by
    apply Test.any
    exact fun i => (output_test proj cl _ _).conj (length_test proj _)
  refine (good.neg.shortSuffix proj).neg.congr fun w => ?_
  rw [not_exists]
  refine forall_congr' fun s => ?_
  rw [not_and,not_not]
  refine imp_congr_right fun _ => exists_congr fun i => ?_
  have empty : s.flatMap (fun _ => ([] : Word β)) = [] := by simp
  have size : (s.flatMap pad).length = (c+1)*s.length := by
    simp [List.length_flatMap,pad,List.map_const',Nat.mul_comm]
  simp only [emit,count,List.flatMap_append,List.flatMap_map,Sum.elim_inl,Sum.elim_inr,
    List.map_append,List.map_map,Function.comp_def,id_eq,List.map_id',empty,List.append_nil,
    List.length_append,List.length_map,size,Nat.succ_mul]
  refine and_congr Iff.rfl ?_
  change w.length + s.length ≤ (w.flatMap (f i)).length + (c*s.length + s.length) ↔ _
  omega

private theorem ready_test (proj : RtLetterImages) (cl : A.rt_closed) (pos : 0 < c)
    (π : X → α) (f : I → X → Word β) :
    Test fun w => Ready A c (w.map π) (fun i => w.flatMap (f i)) := by
  have empty : Test fun w => ∃ i, w.flatMap (f i) = [] := by
    apply Test.any
    intro i
    refine (Test.equal (f i) (fun _ => [])).congr fun w => ?_
    rw [show w.flatMap (fun _ => ([] : Word β)) = [] by simp]
  have closed : Test fun w => ∀ i j, ∃ k,
      w.flatMap (f k) = fork (w.flatMap (f i)) (w.flatMap (f j)) := by
    apply Test.all
    intro i
    apply Test.all
    intro j
    apply Test.any
    exact fun k => fork_test proj _ _ _
  refine (empty.conj (closed.conj (covers_test proj cl c π f))).congr fun w => ?_
  simp only [Ready,Valid,List.length_map]
  refine and_congr_right fun un => and_congr_right fun _ => ⟨?_,fun all s _ => all s⟩
  intro hit s
  by_cases short : s.length ≤ w.length
  · exact hit s short
  obtain ⟨i,eq⟩ := un
  have := Nat.le_mul_of_pos_left s.length pos
  exact ⟨i,by rw [eq];exact List.nil_prefix,by omega⟩

private abbrev Piece (β : Type) (c : ℕ) := {z : Word β // z.length ≤ c+1}

private noncomputable instance (c : ℕ) : Alphabet (Piece β c) where
  fin := (List.finite_length_le β (c+1)).fintype
  inh := ⟨⟨[],by simp⟩⟩

private abbrev Move (I β : Type) (c : ℕ) := I → I × Piece β c

private def update (u : I → Word β) (d : Move I β c) (i : I) :=
  u (d i).1 ++ (d i).2.val

private def play (t : Word (α × Move I β c)) :=
  t.foldl (fun u x => update u x.2) (fun _ => [])

omit [Alphabet α] [Alphabet I] [Alphabet β] in
private theorem play_snoc (t : Word (α × Move I β c)) (x : α × Move I β c) :
    play (t ++ [x]) = update (play t) x.2 := by rw [play,List.foldl_append];rfl

private noncomputable def reader (α I β : Type) [Alphabet α] [Alphabet I] [Alphabet β] (c : ℕ) :
    FiniteStateTransducer (α × Move I β c) (α × (I → Piece β c)) where
  Q := (I → I) × α × (I → Piece β c)
  q0 := (id,default)
  δ q x := (fun i => (x.2 (q.1 i)).1,x.1,fun i => (x.2 (q.1 i)).2)
  f := Prod.snd

open FiniteStateTransducer in
private theorem play_test (proj : RtLetterImages) (cl : A.rt_closed) (pos : 0 < c) :
    Test fun t : Word (α × Move I β c) => Ready A c (t.map Prod.fst) (play t) := by
  let M := reader α I β c
  let emit := fun i (x : α × (I → Piece β c)) => (x.2 i).val
  refine ((ready_test proj cl pos Prod.fst emit).read (Fractional.scanAsTwoStage M).rt_closed).congr ?_
  intro t
  have run (q : M.Q) : (M.scanr_q q t).map Prod.fst = t.map Prod.fst ∧
      ∀ i, (M.scanr_q q t).flatMap (emit i) = play t (q.1 i) := by
    induction t using List.reverseRecOn generalizing q with
    | nil => exact ⟨rfl,fun _ => rfl⟩
    | append_singleton t a ih =>
      rw [scanr_q_append,List.map_append,List.map_append,(ih _).1,play_snoc]
      refine ⟨rfl,fun i => ?_⟩
      rw [List.flatMap_append,(ih _).2]
      exact congrArg (_ ++ ·) (List.flatMap_singleton (emit i) _)
  change Ready A c ((M.scanr_q M.q0 t).map Prod.fst)
    (fun i => (M.scanr_q M.q0 t).flatMap (emit i)) ↔ _
  rw [(run M.q0).1,funext (run M.q0).2]
  rfl

private abbrev Slot (K : ℕ) := Option (Index K)

omit [Alphabet α] in
private theorem advance_ready (h : A.HasPrefixMenu K c) (p : Word α) (a : α)
    (u : Slot K → Word β) (prev : Ready A c p u) :
    ∃ d : Move (Slot K) β c, Ready A c (p ++ [a]) (update u d) := by
  obtain ⟨v,valid,grow⟩ := advance h p a u prev.2
  let row := fun i : Slot K => i.elim [] v
  have ok : Ready A c (p ++ [a]) row := by
    refine ⟨⟨none,rfl⟩,fun i j => ?_,fun s => ?_⟩
    · cases i with
      | none => exact ⟨none,rfl⟩
      | some i =>
        cases j with
        | none => exact ⟨none,by simp [row,fork]⟩
        | some j =>
          obtain ⟨k,e⟩ := valid.1 i j
          exact ⟨some k,e⟩
    · obtain ⟨i,good⟩ := valid.2 s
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

private theorem observable (proj : RtLetterImages) (h : A.HasPrefixMenu K c)
    (pos : 0 < c) (cl : A.rt_closed) : A.HasObservableMenuAt c := by
  let I := Slot K
  let D := Move I β c
  have test := play_test (I := I) proj cl pos
  have nil : Ready A c ([] : Word α) (fun _ : I => []) :=
    ⟨⟨none,rfl⟩,fun _ _ => ⟨none,rfl⟩,fun _ => ⟨none,List.nil_prefix,by simp⟩⟩
  have extend (t : Word (α × D)) (ok : Ready A c (t.map Prod.fst) (play t)) (a : α) :
      ∃ d, Ready A c ((t ++ [(a,d)]).map Prod.fst) (play (t ++ [(a,d)])) := by
    obtain ⟨d,hd⟩ := advance_ready h _ a _ ok
    exact ⟨d,by rw [List.map_append,play_snoc];exact hd⟩
  obtain ⟨log,key,first,live,input,step,tests⟩ := test.select proj nil extend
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
  · have ok := live w
    rw [input] at ok
    obtain ⟨i,pre,len⟩ := ok.2.2 []
    rw [List.append_nil] at pre
    exact ⟨i,pre.eq_of_length_le (by simpa using len)⟩
  · intro p a eq
    change key _ = d at eq
    dsimp only
    rw [step,eq,play_snoc]
    rfl

end MenuLinks

variable [Alphabet α] [Alphabet β]

theorem chunkedAt_iff_closed_and_menu_of_letter_images (proj : RtLetterImages) (pos : 0 < c) :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ ∃ K, A.HasPrefixMenu K c := by
  refine ⟨fun h => ⟨h.chunked.closed_and_menu.1,h.prefixMenu⟩,?_⟩
  rintro ⟨⟨cl⟩,K,h⟩
  exact (MenuLinks.observable proj h pos cl).chunked cl

/-- If RT is closed under existentially forgetting a letter track, the
purely combinatorial menu condition suffices. No effectiveness of the
menus, compatibility of neighboring menus, or bound on the depth of a
backward scan is assumed. -/
theorem chunked_iff_closed_and_menu_of_letter_images (proj : RtLetterImages) :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c := by
  refine ⟨IsChunked.closed_and_menu,?_⟩
  rintro ⟨⟨cl⟩,K,c,h⟩
  have grow : A.HasPrefixMenu K (c+1) := by
    intro p
    obtain ⟨m,size,hit⟩ := h p
    refine ⟨m,size,fun s => ?_⟩
    obtain ⟨u,mem,pre,len⟩ := hit s
    exact ⟨u,mem,pre,(Nat.sub_le_sub_left (Nat.mul_le_mul_right s.length (Nat.le_succ c)) _).trans len⟩
  exact ((MenuLinks.observable proj grow (Nat.succ_pos c) cl).chunked cl).chunked

end CellularAutomata.Advice
