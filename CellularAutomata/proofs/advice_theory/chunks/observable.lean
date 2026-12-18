import CellularAutomata.proofs.advice_theory.chunks.linked
import CellularAutomata.proofs.advice_theory.chunks.guesses

/-!
# A language criterion for updating prefix menus

The next entry need only be an extension of *some* previous entry, with
the same choice of parent and appended word throughout a class of a finite
partition into advised RT languages. No test for which entry is correct is
required. Incorrect entries need not even have the right length.
-/

namespace CellularAutomata.Advice

open FiniteStateTransducer

variable {α β Δ : Type} [Alphabet β] {A : Advice α β}

def HasObservableMenu (A : Advice α β) : Prop :=
  ∃ (I : Type) (_ : Alphabet I) (u : Word α → I → Word β),
    (∀ i, u [] i = []) ∧ (∀ w, ∃ i, u w i = A w) ∧
    ∃ (Δ : Type) (_ : Alphabet Δ) (probe : A.RtProbe Δ),
      ∀ d i, ∃ j z, ∀ p a, probe.value (p ++ [a]) = d → u (p ++ [a]) i = u p j ++ z

private theorem linked_of_updates {I : Type} [Alphabet I] [Alphabet Δ]
    {u : Word α → I → Word β} (empty : ∀ i, u [] i = []) (hit : ∀ w, ∃ i, u w i = A w)
    (probe : A.RtProbe Δ) (step : ∀ d i, ∃ j z, ∀ p a, probe.value (p ++ [a]) = d →
      u (p ++ [a]) i = u p j ++ z) : ∃ c, A.LinkedMenu c u := by
  choose parent emit link using step
  let c := Finset.univ.sup fun x : Δ × I => (emit x.1 x.2).length
  refine ⟨c,empty,hit,fun p a i => ?_⟩
  let d := probe.value (p ++ [a])
  refine ⟨parent d i,emit d i,?_,link d i p a rfl⟩
  exact (Finset.le_sup (f := fun x : Δ × I => (emit x.1 x.2).length)
    (Finset.mem_univ (d,i))).trans (Nat.le_succ _)

theorem HasObservableMenu.prefixMenu (h : A.HasObservableMenu) :
    ∃ K c, A.HasPrefixMenu K c := by
  obtain ⟨I,inst,u,empty,hit,X,fin,probe,step⟩ := h
  obtain ⟨c,linked⟩ := linked_of_updates empty hit probe step
  exact ⟨_,c,linked.prefixMenu⟩

private theorem diary_snoc [Alphabet Δ] (probe : A.RtProbe Δ) (p : Word α) (a : α) :
    probe.disclosure (p ++ [a]) = probe.disclosure p ++ [probe.value (p ++ [a])] := by
  simp only [RtProbe.disclosure,FreeProbe.disclosure,List.length_append,List.length_singleton,
    List.range_succ,List.map_append,List.map_singleton,
    List.take_of_length_le (by simp : (p ++ [a]).length ≤ p.length + 1)]
  congr 1
  exact List.map_congr_left fun i hi => congrArg probe.value
    (List.take_append_of_le_length (List.mem_range.mp hi))

variable [Alphabet α]

theorem IsChunked.observableMenu (h : A.IsChunked) : A.HasObservableMenu := by
  obtain ⟨X,inst,T,f,run⟩ := h
  let probe := T.C.final_output_probe A
  let u := fun w i => (T.M.scanr_q i (probe.disclosure w)).flatMap f
  refine ⟨T.M.Q,inferInstance,u,fun _ => rfl,fun w => ⟨T.M.q0,?_⟩,
    T.β,inferInstance,probe,fun d i => ⟨T.M.δ i d,f (T.M.f (T.M.δ i d)),?_⟩⟩
  · unfold u probe
    rw [CArtTransducer.final_output_probe_disclosure]
    exact run w
  · rintro p a rfl
    unfold u
    rw [diary_snoc,scanr_q_append,List.flatMap_append]
    exact congrArg (_ ++ ·) (List.flatMap_singleton f _)

theorem guesses_of_updates {I X : Type} [Alphabet I] [Alphabet X]
    {u : Word α → I → Word β} (empty : ∀ i, u [] i = [])
    (probe : A.RtProbe X) (C : CArtTransducer α X) (trace : ∀ w, C.trace_rt w = probe.disclosure w)
    (step : ∀ d i, ∃ j z, ∀ p a, probe.value (p ++ [a]) = d → u (p ++ [a]) i = u p j ++ z)
    (i : I) : Chunks.Guess (fun w => u w i) := by
  choose parent emit link using step
  let M (i : I) : FiniteStateTransducer X (I × X) :=
    { Q := I × I × X
      q0 := (i,default)
      δ q d := (parent d q.1,q.1,d)
      f := Prod.snd }
  let out := fun z : I × X => emit z.2 z.1
  refine ⟨_,inferInstance,⟨_,C,M i⟩,out,fun w => ?_⟩
  change ((M i).scanr (C.trace_rt w)).flatMap out = _
  rw [trace]
  suffices ∀ q : (M i).Q, ((M i).scanr_q q (probe.disclosure w)).flatMap out = u w q.1 from
    this (M i).q0
  induction w using List.reverseRecOn with
  | nil => intro q;rw [empty];rfl
  | append_singleton p a ih =>
    intro q
    rw [diary_snoc,scanr_q_append,List.flatMap_append,ih,link _ q.1 p a rfl]
    exact congrArg (_ ++ ·) (List.flatMap_singleton out _)

theorem HasObservableMenu.guesses (h : A.HasObservableMenu) (cl : A.weak_rt_closed) :
    ∃ (I : Type) (_ : Alphabet I) (c : ℕ) (u : Word α → I → Word β),
      A.LinkedMenu c u ∧ ∀ i, Chunks.Guess (fun w => u w i) := by
  obtain ⟨I,inst,u,empty,hit,X,fin,probe,step⟩ := h
  obtain ⟨c,linked⟩ := linked_of_updates empty hit probe step
  exact ⟨I,inst,c,u,linked,guesses_of_updates empty probe (probe.cart cl)
    (probe.cart_trace_spec cl) step⟩

theorem HasObservableMenu.chunked (h : A.HasObservableMenu) (closed : A.rt_closed) :
    A.IsChunked := by
  obtain ⟨I,inst,c,u,linked,g⟩ := h.guesses (rt_closed_implies_weak_rt_closed closed)
  exact Fractional.restartable_iff_chunked.mp
    (Chunks.of_guesses (A.graph_language_in_ca_rt closed) (fun i w => u w i) g
      (fun w _ => linked.2.1 w))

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

end CellularAutomata.Advice
