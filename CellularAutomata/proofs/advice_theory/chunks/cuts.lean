import CellularAutomata.proofs.advice_theory.chunks.observable

/-!
# Languages of actual cuts

Color each split `p | s` of a word and align it with a prefix of the
actual answer. Moving the split one letter right adds zero to `c+1`
letters. Only the final color is prescribed. The alignments and colors
may depend on the complete word.

At `pa | s`, the color requests a previous color and the added piece.
For each color and request, collect the prefixes `pa` making that request
for *some* continuation. There are no predictions for unused colors.
Disjointness of conflicting request languages characterizes plain menus.
RT separability of the same kind of languages characterizes chunks.
-/

namespace CellularAutomata.Advice

open MenuLinks CellAutomaton

variable {α β I X : Type} {A : Advice α β} {c : ℕ}

structure CutColoring (A : Advice α β) (c : ℕ) (I : Type) where
  color : Word α → Word α → I
  last : I
  terminal : ∀ w, color w [] = last
  text : Word α → Word α → Word β
  start : ∀ s, text [] s = []
  finish : ∀ w, text w [] = A w
  piece : Word α → α → Word α → Piece β c
  step : ∀ p a s, text (p ++ [a]) s = text p (a :: s) ++ (piece p a s).val

namespace CutColoring

variable (D : A.CutColoring c I)

def move (p : Word α) (a : α) (s : Word α) := (D.color p (a :: s),D.piece p a s)

def requests (i : I) (r : I × Piece β c) : Language α :=
  {w | ∃ p a s, w = p ++ [a] ∧ D.color (p ++ [a]) s = i ∧ D.move p a s = r}

def Separated (tests : Set (Language α)) : Prop :=
  ∀ i r t, r ≠ t → ∃ L ∈ tests, (∀ w, w ∈ D.requests i r → w ∈ L) ∧
    ∀ w, w ∈ D.requests i t → w ∉ L

end CutColoring

def HasSeparatedCutsAt (A : Advice α β) (tests : Set (Language α)) (c : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (D : A.CutColoring c I), D.Separated tests

def HasSeparatedCuts (A : Advice α β) (tests : Set (Language α)) : Prop :=
  ∃ c, A.HasSeparatedCutsAt tests c

theorem HasSeparatedCutsAt.mono {X Y : Set (Language α)} (h : A.HasSeparatedCutsAt X c)
    (sub : X ⊆ Y) : A.HasSeparatedCutsAt Y c := by
  obtain ⟨I,fin,D,ok⟩ := h
  refine ⟨I,fin,D,fun i r t ne => ?_⟩
  obtain ⟨L,test,sep⟩ := ok i r t ne
  exact ⟨L,sub test,sep⟩

namespace CutColoring

private def back (last : I) (read : Word α → I → I × Piece β c) :
    Word α → Word α → I
  | _,[] => last
  | p,a :: s => (read (p ++ [a]) (back last read (p ++ [a]) s)).1

theorem of_rows [Fintype I] {tests : Set (Language α)}
    (last : I) (u : Word α → I → Word β) (read : Word α → I → I × Piece β c)
    (empty : ∀ i, u [] i = []) (done : ∀ w, u w last = A w)
    (step : ∀ p a i, let r := read (p ++ [a]) i
                     u (p ++ [a]) i = u p r.1 ++ r.2.val)
    (test : ∀ i r, {w | read w i = r} ∈ tests) : A.HasSeparatedCutsAt tests c := by
  let color := back last read
  let D : A.CutColoring c I := {
    color := color
    last := last
    terminal := fun _ => rfl
    text := fun p s => u p (color p s)
    start := fun _ => empty _
    finish := done
    piece := fun p a s => (read (p ++ [a]) (color (p ++ [a]) s)).2
    step := fun p a s => step p a (color (p ++ [a]) s)
  }
  have forced (i r w) (h : w ∈ D.requests i r) : read w i = r := by
    obtain ⟨p,a,s,rfl,rfl,rfl⟩ := h
    rfl
  exact ⟨I,inferInstance,D,fun i r t ne =>
    ⟨_,test i r,forced i r,fun w hw e => ne (e.symm.trans (forced i t w hw))⟩⟩

variable {D : A.CutColoring c I}

def Reads (D : A.CutColoring c I) (signal : Word α → X) :=
  ∀ w v, signal w = signal v → ∀ i r t,
    w ∈ D.requests i r → v ∈ D.requests i t → r = t

attribute [local instance] MenuLinks.pieceAlphabet

theorem Separated.probes [Alphabet β] [Fintype I] {tests : Set (Language α)}
    (h : D.Separated tests) (nonempty : tests.Nonempty) :
    ∃ (n : ℕ) (_ : NeZero n) (b : Word α → Fin n → Bool),
      (∀ i, {w | b w i = true} ∈ tests) ∧ D.Reads b := by
  classical
  let : Inhabited I := ⟨D.last⟩
  let R := I × Piece β c
  let E := I × R × R
  let e := Fintype.equivFin E
  have test (x : E) : ∃ L ∈ tests, x.2.1 ≠ x.2.2 →
      (∀ w, w ∈ D.requests x.1 x.2.1 → w ∈ L) ∧
      ∀ w, w ∈ D.requests x.1 x.2.2 → w ∉ L := by
    by_cases ne : x.2.1 ≠ x.2.2
    · obtain ⟨L,mem,sep⟩ := h x.1 _ _ ne
      exact ⟨L,mem,fun _ => sep⟩
    exact ⟨_,nonempty.choose_spec,fun bad => (ne bad).elim⟩
  choose L mem sep using test
  refine ⟨_,⟨(Fintype.card_pos (α := E)).ne'⟩,fun w i => decide (w ∈ L (e.symm i)),?_,?_⟩
  · intro i
    simp only [decide_eq_true_eq]
    exact mem (e.symm i)
  intro w v same i r t hw hv
  by_contra ne
  obtain ⟨yes,no⟩ := sep (i,r,t) ne
  have eq := congrFun same (e (i,r,t))
  simp only [Equiv.symm_apply_apply,decide_eq_decide] at eq
  exact no v hv (eq.mp (yes w hw))

/-- Fill in arbitrary instructions for unused colors. Every actual
split is reconstructed, regardless of these extra instructions. -/
theorem Reads.rows {signal : Word α → X} (h : D.Reads signal) :
    ∃ u : Word α → I → Word β, (∀ i, u [] i = []) ∧ (∀ w, u w D.last = A w) ∧
      ∀ x i, ∃ j z, z.length ≤ c+1 ∧
        ∀ p a, signal (p ++ [a]) = x → u (p ++ [a]) i = u p j ++ z := by
  have exists_move (x : X) (i : I) : ∃ r, ∀ w t, signal w = x → w ∈ D.requests i t → r = t := by
    by_cases occurs : ∃ v r, signal v = x ∧ v ∈ D.requests i r
    · obtain ⟨v,r,rfl,hr⟩ := occurs
      exact ⟨r,fun w t eq ht => h v w eq.symm i r t hr ht⟩
    exact ⟨(i,⟨[],by simp⟩),fun w t eq ht => (occurs ⟨w,t,eq,ht⟩).elim⟩
  choose read forced using exists_move
  let u := List.reverseRec (motive := fun _ : Word α => I → Word β) (fun _ => [])
    (fun p a row i => let r := read (signal (p ++ [a])) i; row r.1 ++ r.2.val)
  have step (p a i) : u (p ++ [a]) i =
      let r := read (signal (p ++ [a])) i; u p r.1 ++ r.2.val := by
    simp only [u,List.reverseRec_concat]
  have exact_cut (p s) : u p (D.color p s) = D.text p s := by
    induction p using List.reverseRecOn generalizing s with
    | nil => simp [u,D.start]
    | append_singleton p a ih =>
      rw [step,forced _ _ _ (D.move p a s) rfl ⟨p,a,s,rfl,rfl,rfl⟩,D.step]
      exact congrArg (· ++ (D.piece p a s).val) (ih (a :: s))
  refine ⟨u,fun _ => by simp [u],fun w => ?_,fun x i =>
    ⟨(read x i).1,(read x i).2.val,(read x i).2.property,?_⟩⟩
  · simpa only [D.terminal,D.finish] using exact_cut w []
  · rintro p a rfl
    exact step p a i

private theorem free (h : D.Separated Set.univ) : D.Reads id := by
  rintro w v (e : w = v) i r t hw hv
  subst v
  by_contra ne
  obtain ⟨_,_,yes,no⟩ := h i r t ne
  exact no w hv (yes w hw)

end CutColoring

theorem LinkedMenu.terminal {u : Word α → I → Word β} (h : A.LinkedMenu c u) :
    A.LinkedMenu c (fun w (i : Option I) => i.elim (A w) (u w)) := by
  refine ⟨?_,fun _ => ⟨none,rfl⟩,fun p a i => ?_⟩
  · rintro (_|i)
    · simp
    exact h.1 i
  have slot : ∃ k, i.elim (A (p ++ [a])) (u (p ++ [a])) = u (p ++ [a]) k := by
    cases i with
    | none => exact (h.2.1 _).imp fun _ e => e.symm
    | some j => exact ⟨j,rfl⟩
  obtain ⟨k,eq⟩ := slot
  obtain ⟨j,z,small,ok⟩ := h.2.2 p a k
  exact ⟨some j,z,small,eq.trans ok⟩

/-- With unrestricted tests, separation is just disjointness. The
independent menus need not come with any alignment or coloring. -/
theorem prefixMenu_iff_separatedCutsAt :
    (∃ K, A.HasPrefixMenu K c) ↔ A.HasSeparatedCutsAt Set.univ c := by
  constructor
  · rintro ⟨K,h⟩
    obtain ⟨u,linked⟩ := h.link
    let v := fun w (i : Option (Index K)) => i.elim (A w) (u w)
    have extend (w : Word α) (i) : ∃ r : Option (Index K) × Piece β c,
        ∀ p a, w = p ++ [a] → v w i = v p r.1 ++ r.2.val := by
      cases w using List.reverseRecOn with
      | nil => exact ⟨(none,⟨[],by simp⟩),by simp⟩
      | append_singleton p a =>
        obtain ⟨j,z,small,ok⟩ := linked.terminal.2.2 p a i
        refine ⟨(j,⟨z,small⟩),fun q b same => ?_⟩
        obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp same
        exact ok
    choose read step using extend
    exact CutColoring.of_rows none v read linked.terminal.1 (fun _ => rfl)
      (fun p a i => step _ i p a rfl) (fun _ _ => trivial)
  · rintro ⟨I,fin,D,h⟩
    obtain ⟨u,empty,done,step⟩ := (CutColoring.free h).rows
    have linked : A.LinkedMenu c u := by
      refine ⟨empty,fun w => ⟨D.last,done w⟩,fun p a i => ?_⟩
      obtain ⟨j,z,len,eq⟩ := step (p ++ [a]) i
      exact ⟨j,z,len,eq p a rfl⟩
    exact ⟨_,linked.prefixMenu⟩

theorem prefixMenu_iff_separatedCuts :
    (∃ K c, A.HasPrefixMenu K c) ↔ A.HasSeparatedCuts Set.univ := by
  rw [exists_comm]
  exact exists_congr fun _ => prefixMenu_iff_separatedCutsAt

variable [Alphabet α] [Alphabet β]

attribute [local instance] MenuLinks.pieceAlphabet

theorem probe_of_rt_bits [Alphabet X] (A : Advice α β) (b : Word α → X → Bool)
    (test : ∀ i, {w | b w i = true} ∈ ℒ (CA_rt α)) :
    ∃ B : CArtTransducer α (X → Bool), (B.final_output_probe A).value = b := by
  choose C ok using fun i => ℒ_CA_rt_iff.mp (test i)
  let B : CArtTransducer α (X → Bool) := ProdCA fun i => (C i).toCellAutomaton
  refine ⟨B,?_⟩
  funext w i
  apply Bool.eq_iff_iff.mpr
  change B.trace w (w.length-1) i = true ↔ w ∈ {w | b w i = true}
  rw [← ok,trace_eq_comp]
  unfold B
  rw [ProdCA.comp]
  exact trace_L ..

theorem chunkedAt_iff_separatedCuts :
    A.IsChunkedAt c ↔ A.HasSeparatedCutsAt (ℒ (CA_rt α)) c := by
  constructor
  · intro h
    obtain ⟨I,inst,last,u,X,fin,C,move,empty,done,step⟩ := h.table
    refine CutColoring.of_rows last u (fun w => move ((C.final_output_probe A).value w))
      empty done step (fun i r => ℒ_CA_rt_iff.mpr ?_)
    refine ⟨toRtCa (C.map_project fun x => decide (move x i = r)),?_⟩
    ext w
    rw [CA_rt_L_iff]
    change decide (move (C.trace w (w.length-1)) i = r) = true ↔ _
    exact decide_eq_true_iff
  rintro ⟨I,fin,D,h⟩
  classical
  let : Inhabited I := ⟨D.last⟩
  obtain ⟨n,pos,b,test,reads⟩ := h.probes
    ⟨_,ℒ_CA_rt_iff.mpr ⟨toRtCa ((idCA _).map_project fun _ => false),rfl⟩⟩
  obtain ⟨B,obs⟩ := probe_of_rt_bits A b test
  let probe := B.final_output_probe A
  rw [← obs] at reads
  obtain ⟨u,empty,done,step⟩ := reads.rows
  have g := guesses_of_updates empty probe B (fun w => (B.final_output_probe_disclosure A w).symm)
    step D.last
  rwa [show (fun w => u w D.last) = A.f from funext done] at g

theorem chunked_iff_separatedCuts :
    A.IsChunked ↔ A.HasSeparatedCuts (ℒ (CA_rt α)) :=
  isChunked_iff_exists_chunkedAt.trans (exists_congr fun _ => chunkedAt_iff_separatedCuts)

theorem chunked_iff_weak_and_separatedCuts :
    A.IsChunked ↔ Nonempty A.weak_rt_closed ∧ A.HasSeparatedCuts (ℒ (CA_rt (α × β) + A)) := by
  refine ⟨fun h => ⟨⟨rt_closed_implies_weak_rt_closed h.closed_and_menu.1.some⟩,?_⟩,?_⟩
  · rw [(rt_closed_implies_weak_rt_closed h.closed_and_menu.1.some).language_eq]
    exact chunked_iff_separatedCuts.mp h
  · rintro ⟨⟨cl⟩,h⟩
    rw [cl.language_eq] at h
    exact chunked_iff_separatedCuts.mpr h

theorem chunked_iff_closed_and_separatedCuts :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ A.HasSeparatedCuts (ℒ (CA_rt (α × β) + A)) :=
  ⟨fun h => ⟨h.closed_and_menu.1,(chunked_iff_weak_and_separatedCuts.mp h).2⟩,
    fun ⟨⟨cl⟩,h⟩ => chunked_iff_weak_and_separatedCuts.mpr ⟨⟨rt_closed_implies_weak_rt_closed cl⟩,h⟩⟩

end CellularAutomata.Advice
