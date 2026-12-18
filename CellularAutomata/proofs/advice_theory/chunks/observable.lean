import CellularAutomata.proofs.advice_theory.chunks.linked
import CellularAutomata.proofs.uniform_local.pace.compare

/-!
# A language criterion for updating prefix menus

The next entry need only be an extension of *some* previous entry, with
the same choice of parent and appended word throughout a class of a finite
partition into advised RT languages. No test for which entry is correct is
required. Incorrect entries need not even have the right length.
-/

namespace CellularAutomata

namespace Chunks

variable {α β I : Type} [Alphabet α] {g h : Word α → Word β} {c : ℕ}

theorem GuessAt.guess (h : GuessAt g c) : Guess g := by
  obtain ⟨X,inst,T,f,_,eq⟩ := h
  exact ⟨X,inst,T,f,eq⟩

open Classical in
theorem GuessAt.branch (x : GuessAt g c) (y : GuessAt h c) {L : Language α}
    (test : L ∈ ℒ (CA_rt α)) : GuessAt (fun w => if w ∈ L then g w else h w) c := by
  obtain ⟨X,instX,T,f,wf,eq⟩ := x
  obtain ⟨Y,instY,U,k,wk,eq'⟩ := y
  let signal := Advice.broadcastLanguage_two_stage_of_language_rt L test
  let out := fun (b : Bool) (a : X × Y) => if b then f a.1 else k a.2
  refine ⟨_,_,zip_two_stage (zip_two_stage T U) signal.witness,fun a => out a.2 a.1,?_,fun w => ?_⟩
  · intro x
    dsimp only [out]
    split
    · exact wf _
    · exact wk _
  rw [zip_spec,zip_spec,signal.spec]
  let v := T.advice w ⨂ U.advice w
  let b := decide (w ∈ L)
  have run : (v ⨂ List.replicate w.length b).flatMap (fun a => out a.2 a.1) =
      v.flatMap (out b) := by
    conv_rhs =>
      rw [← List.map_fst_zip (l₁ := v) (l₂ := List.replicate w.length b) (by simp [v]),
        List.flatMap_map]
    exact List.flatMap_congr fun a ha => congrArg (out · a.1)
      (List.eq_of_mem_replicate (List.of_mem_zip ha).2)
  refine run.trans ?_
  by_cases hit : w ∈ L
  · simp only [out,b,hit,decide_true,ite_true,v]
    rw [← List.flatMap_map Prod.fst f,List.map_fst_zip (by simp),eq]
  · simp only [out,b,hit,decide_false,Bool.false_eq_true,ite_false,v]
    rw [← List.flatMap_map Prod.snd k,List.map_snd_zip (by simp),eq']

/-- A finite graph-checked choice need not repack the outputs. Once
the unrestricted construction gives a code for `A`, compare it to the
original guesses and broadcast the test before expanding any chunks. -/
theorem of_guesses_at [Alphabet β] [Fintype I] {A : Advice α β}
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β)))
    (u : I → Word α → Word β) (compute : ∀ i, GuessAt (u i) c)
    (hit : ∀ w, ∃ i, u i w = A w) : A.IsChunkedAt c := by
  classical
  have full : Guess A.f := Fractional.restartable_iff_chunked.mp
    (of_guesses graph u (fun i => (compute i).guess) (fun w _ => hit w))
  have partialCover (s : Finset I) : ∃ g, GuessAt g c ∧
      ∀ w, (∃ i ∈ s, u i w = A w) → g w = A w := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨i,_⟩ := hit []
      exact ⟨_,compute i,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,code,spec⟩ := ih
      refine ⟨_,(compute i).branch code ((compute i).guess.equal_rt full),fun w h => ?_⟩
      by_cases eq : u i w = A w
      · exact (ite_eq_left eq).trans eq
      obtain ⟨j,hj,e⟩ := h
      exact (ite_eq_right eq).trans (spec w
        ⟨j,(Finset.mem_insert.mp hj).resolve_left (by rintro rfl;contradiction),e⟩)
  obtain ⟨g,code,ok⟩ := partialCover Finset.univ
  have same : g = A.f := funext fun w => ok w (by simpa using hit w)
  rwa [same] at code

end Chunks

theorem CArtTransducer.trace_rt_snoc {α X : Type} [Alphabet X] (C : CArtTransducer α X)
    (p : Word α) (a : α) :
    C.trace_rt (p ++ [a]) = C.trace_rt p ++ [C.trace (p ++ [a]) p.length] := by
  have size : (C.trace_rt (p ++ [a])).length = p.length+1 := by simp
  have split := List.take_succ_eq_append_getElem
    (show p.length < (C.trace_rt (p ++ [a])).length by omega)
  rw [List.take_of_length_le size.le,LCellAutomaton.scan_temporal_independence] at split
  simpa only [CellAutomaton.trace_rt,List.getElem_map,List.getElem_range] using split

namespace Advice

open FiniteStateTransducer

variable {α β Δ : Type} [Alphabet β] {A : Advice α β} {c : ℕ}

def HasObservableMenuAt (A : Advice α β) (c : ℕ) : Prop :=
  ∃ (I : Type) (_ : Alphabet I) (u : Word α → I → Word β),
    (∀ i, u [] i = []) ∧ (∀ w, ∃ i, u w i = A w) ∧
    ∃ (Δ : Type) (_ : Alphabet Δ) (probe : A.RtProbe Δ),
      ∀ d i, ∃ j z, z.length ≤ c+1 ∧
        ∀ p a, probe.value (p ++ [a]) = d → u (p ++ [a]) i = u p j ++ z

def HasObservableMenu (A : Advice α β) : Prop := ∃ c, A.HasObservableMenuAt c

private theorem linked_of_updates {I : Type} [Alphabet I] [Alphabet Δ]
    {u : Word α → I → Word β} (empty : ∀ i, u [] i = []) (hit : ∀ w, ∃ i, u w i = A w)
    (probe : A.RtProbe Δ) (step : ∀ d i, ∃ j z, z.length ≤ c+1 ∧
      ∀ p a, probe.value (p ++ [a]) = d → u (p ++ [a]) i = u p j ++ z) :
    A.LinkedMenu c u := by
  refine ⟨empty,hit,fun p a i => ?_⟩
  obtain ⟨j,z,len,eq⟩ := step (probe.value (p ++ [a])) i
  exact ⟨j,z,len,eq p a rfl⟩

theorem HasObservableMenu.prefixMenu (h : A.HasObservableMenu) :
    ∃ K c, A.HasPrefixMenu K c := by
  obtain ⟨d,I,inst,u,empty,hit,X,fin,probe,step⟩ := h
  exact ⟨_,d,(linked_of_updates empty hit probe step).prefixMenu⟩

omit [Alphabet β] in
theorem FreeProbe.disclosure_snoc [Alphabet Δ] (probe : A.FreeProbe Δ) (p : Word α) (a : α) :
    probe.disclosure (p ++ [a]) = probe.disclosure p ++ [probe.value (p ++ [a])] := by
  simp only [FreeProbe.disclosure,List.length_append,List.length_singleton,
    List.range_succ,List.map_append,List.map_singleton,
    List.take_of_length_le (by simp : (p ++ [a]).length ≤ p.length + 1)]
  congr 1
  exact List.map_congr_left fun i hi => congrArg probe.value
    (List.take_append_of_le_length (List.mem_range.mp hi))

variable [Alphabet α]

theorem IsChunkedAt.table (h : A.IsChunkedAt c) :
    ∃ (I : Type) (_ : Alphabet I) (last : I) (u : Word α → I → Word β)
      (X : Type) (_ : Alphabet X) (C : CArtTransducer α X)
      (move : X → I → I × MenuLinks.Piece β c),
      (∀ i, u [] i = []) ∧ (∀ w, u w last = A w) ∧
      ∀ p a i, let r := move ((C.final_output_probe A).value (p ++ [a])) i
               u (p ++ [a]) i = u p r.1 ++ r.2.val := by
  obtain ⟨X,inst,T,f,width,run⟩ := h
  let probe := T.C.final_output_probe A
  let u := fun w i => (T.M.scanr_q i (probe.disclosure w)).flatMap f
  refine ⟨T.M.Q,inferInstance,T.M.q0,u,T.β,inferInstance,T.C,
    fun d i => (T.M.δ i d,⟨f (T.M.f (T.M.δ i d)),width _⟩),fun _ => rfl,fun w => ?_,?_⟩
  · unfold u probe
    rw [CArtTransducer.final_output_probe_disclosure]
    exact run w
  · intro p a i
    unfold u
    rw [RtProbe.disclosure,FreeProbe.disclosure_snoc,scanr_q_append,List.flatMap_append]
    exact congrArg (_ ++ ·) (List.flatMap_singleton f _)

theorem IsChunkedAt.observableMenu (h : A.IsChunkedAt c) : A.HasObservableMenuAt c := by
  obtain ⟨I,inst,last,u,X,fin,C,move,empty,done,step⟩ := h.table
  refine ⟨I,inst,u,empty,fun w => ⟨last,done w⟩,X,fin,C.final_output_probe A,fun d i =>
    ⟨(move d i).1,(move d i).2.val,(move d i).2.property,?_⟩⟩
  rintro p a rfl
  exact step p a i

theorem IsChunked.observableMenu (h : A.IsChunked) : A.HasObservableMenu := by
  obtain ⟨d,g⟩ := isChunked_iff_exists_chunkedAt.mp h
  exact ⟨d,g.observableMenu⟩

omit [Alphabet α] [Alphabet β] in
theorem scan_of_updates {I X : Type} [Alphabet I] [Alphabet X]
    {u : Word α → I → Word β} (empty : ∀ i, u [] i = [])
    (probe : A.FreeProbe X)
    (step : ∀ d i, ∃ j z, z.length ≤ c+1 ∧
      ∀ p a, probe.value (p ++ [a]) = d → u (p ++ [a]) i = u p j ++ z)
    (i : I) :
    ∃ (M : FiniteStateTransducer X (I × X)) (out : I × X → Word β),
      (∀ x, (out x).length ≤ c+1) ∧ ∀ w, (M.scanr (probe.disclosure w)).flatMap out = u w i := by
  choose parent emit width link using step
  let M : FiniteStateTransducer X (I × X) :=
    { Q := I × I × X
      q0 := (i,default)
      δ q d := (parent d q.1,q.1,d)
      f := Prod.snd }
  let out := fun z : I × X => emit z.2 z.1
  refine ⟨M,out,fun z => width z.2 z.1,fun w => ?_⟩
  suffices ∀ q : M.Q, (M.scanr_q q (probe.disclosure w)).flatMap out = u w q.1 from this M.q0
  induction w using List.reverseRecOn with
  | nil => intro q;rw [empty];rfl
  | append_singleton p a ih =>
    intro q
    rw [FreeProbe.disclosure_snoc,scanr_q_append,List.flatMap_append,ih,link _ q.1 p a rfl]
    exact congrArg (_ ++ ·) (List.flatMap_singleton out _)

theorem guesses_of_updates {I X : Type} [Alphabet I] [Alphabet X]
    {u : Word α → I → Word β} (empty : ∀ i, u [] i = [])
    (probe : A.RtProbe X) (C : CArtTransducer α X) (trace : ∀ w, C.trace_rt w = probe.disclosure w)
    (step : ∀ d i, ∃ j z, z.length ≤ c+1 ∧
      ∀ p a, probe.value (p ++ [a]) = d → u (p ++ [a]) i = u p j ++ z)
    (i : I) : Chunks.GuessAt (fun w => u w i) c := by
  obtain ⟨M,out,width,run⟩ := scan_of_updates empty probe.toFreeProbe step i
  refine ⟨_,inferInstance,⟨_,C,M⟩,out,width,fun w => ?_⟩
  change (M.scanr (C.trace_rt w)).flatMap out = _
  rw [trace]
  exact run w

theorem HasObservableMenuAt.guesses (h : A.HasObservableMenuAt c) (cl : A.weak_rt_closed) :
    ∃ (I : Type) (_ : Alphabet I) (u : Word α → I → Word β),
      A.LinkedMenu c u ∧ ∀ i, Chunks.GuessAt (fun w => u w i) c := by
  obtain ⟨I,inst,u,empty,hit,X,fin,probe,step⟩ := h
  exact ⟨I,inst,u,linked_of_updates empty hit probe step,guesses_of_updates empty probe (probe.cart cl)
    (probe.cart_trace_spec cl) step⟩

theorem HasObservableMenuAt.chunked (h : A.HasObservableMenuAt c) (closed : A.rt_closed) :
    A.IsChunkedAt c := by
  obtain ⟨I,inst,u,linked,g⟩ := h.guesses (rt_closed_implies_weak_rt_closed closed)
  exact Chunks.of_guesses_at (A.graph_language_in_ca_rt closed) (fun i w => u w i) g linked.2.1

theorem HasObservableMenu.chunked (h : A.HasObservableMenu) (closed : A.rt_closed) :
    A.IsChunked := by
  obtain ⟨_,m⟩ := h
  exact (m.chunked closed).chunked

theorem chunked_iff_closed_and_observableMenu :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ A.HasObservableMenu :=
  ⟨fun h => ⟨h.closed_and_menu.1,h.observableMenu⟩,fun ⟨⟨cl⟩,m⟩ => m.chunked cl⟩

/-- In the one-entry case there is no need to assume observable updates. -/
theorem cart_iff_closed_and_one (c : ℕ) :
    Nonempty A.is_cart_advice ↔ Nonempty A.rt_closed ∧ A.HasPrefixMenu 1 c := by
  rw [hasPrefixMenu_one_iff]
  constructor
  · rintro ⟨h⟩
    refine ⟨⟨h.is_two_stage.rt_closed⟩,?_⟩
    rw [← h.spec]
    exact h.witness.trace_rt_is_causal
  · rintro ⟨⟨cl⟩,causal⟩
    exact ⟨is_cart_advice_of_rt_closed_and_causal A (rt_closed_implies_weak_rt_closed cl) causal⟩

theorem HasPrefixMenu.one_iff_closed {c : ℕ} (h : A.HasPrefixMenu 1 c) :
    A.IsChunked ↔ Nonempty A.rt_closed := by
  refine ⟨fun g => g.closed_and_menu.1,fun cl => ?_⟩
  obtain ⟨t⟩ := (cart_iff_closed_and_one c).mpr ⟨cl,h⟩
  exact (HasPacketStages.twoStage t.is_two_stage).chunked

theorem BoundedAnticipation.chunked_iff_closed_and_menu (h : A.BoundedAnticipation) :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c := by
  refine ⟨IsChunked.closed_and_menu,?_⟩
  rintro ⟨⟨cl⟩,_⟩
  obtain ⟨t⟩ := h.weak_iff_twoStage.mp ⟨rt_closed_implies_weak_rt_closed cl⟩
  exact (HasPacketStages.twoStage t).chunked

end Advice
end CellularAutomata
