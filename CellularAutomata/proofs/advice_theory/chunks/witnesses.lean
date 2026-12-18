import CellularAutomata.proofs.advice_theory.chunks.forecasts
import CellularAutomata.proofs.advice_theory.packet_restarts.skew
import CellularAutomata.proofs.constructions.right_quotient_rt

/-!
# Menus witnessed by finitely many actual continuations

The witnessing suffix can depend on both the prefix and the continuation.
We are not given a finite-state rule for choosing it, or even a decision
procedure for equality of two predictions. Strong RT closure supplies the
comparisons: it is preserved by appending a fixed suffix and restricting
the answer back to the original length.
-/

namespace CellularAutomata.Advice

open CellAutomaton FiniteStateTransducer

variable {α β σ I : Type} {A : Advice α β}

def fixedFuture (A : Advice α β) (z : Word α) : Advice α β :=
  ⟨fun p => rel_repr A p z,by simp [rel_repr]⟩

def HasFiniteWitnesses (A : Advice α β) : Prop :=
  ∃ m : Finset (Word α), ∀ p s, ∃ z ∈ m, rel_repr A p s = rel_repr A p z

theorem IsFiniteFutureIndex.witnesses (h : A.finite_future_index) :
    A.HasFiniteWitnesses := by
  classical
  refine ⟨Finset.univ.image h.representative,fun p s => ⟨_,
    Finset.mem_image_of_mem _ (Finset.mem_univ (h.index s)),?_⟩⟩
  exact (h.index_eq_iff _ _).mp (h.representative_index _).symm p

theorem HasFiniteWitnesses.variation (h : A.HasFiniteWitnesses) :
    A.finite_future_variation := by
  classical
  obtain ⟨m,hit⟩ := h
  refine finite_future_variation_of_finset_bound m.card (fun p => m.image (rel_repr A p))
    (fun _ => Finset.card_image_le) (fun p s => ?_)
  obtain ⟨z,hz,eq⟩ := hit p s
  exact Finset.mem_image.mpr ⟨z,hz,eq.symm⟩

namespace Witnesses

private def lag [Alphabet α] (d : ℕ) (C : CArtTransducer α β) : CArtTransducer α β :=
  (PacketRestarts.history (d+1) C).map_project (fun r => C.project (r ⟨1,by omega⟩))

private theorem lag_trace [Alphabet α] (d : ℕ) (C : CArtTransducer α β)
    (w : Word α) (t : ℕ) : (lag d C).trace w t = C.trace w (t-d) := by
  rw [lag,trace_eq_comp,comp_of_map_project]
  change C.project ((PacketRestarts.history (d+1) C).comp w t 0 ⟨1,by omega⟩) = _
  rw [PacketRestarts.history_at]
  simp only [Nat.add_sub_add_right]
  rfl

private def raw (π : σ → α) (x : σ) := (some x,π x)

private def pad (σ : Type) (a : α) := ((none : Option σ),a)

private def mask (x : Option ((Option σ × α) × β)) :=
  x.bind fun y => y.1.1.map (·,y.2)

private theorem mask_word (π : σ → α) (w : Word σ) (z : Word α) (y : Word β)
    (len : y.length = w.length + z.length) :
    mask ∘ word_to_config ((w.map (raw π) ++ z.map (pad σ)) ⨂ y) =
      word_to_config (w ⨂ y.take w.length) := by
  funext p
  by_cases inside : 0 ≤ p ∧ p < w.length
  · have hl : p.toNat < (w.map (raw π)).length := by simp;omega
    simp [word_to_config,len,inside.1,inside.2,show p < (w.length:ℤ) + z.length by omega,
      List.getElem_append_left hl,mask,raw]
  by_cases tail : 0 ≤ p ∧ p < (w.length:ℤ) + z.length
  · have hr : (w.map (raw π)).length ≤ p.toNat := by simp;omega
    simp [word_to_config,len,tail.1,tail.2,show ¬ p < (w.length:ℤ) by omega,
      List.getElem_append_right hr,mask,pad]
  simp [word_to_config,len,inside,tail,mask]

variable [Alphabet α] [Alphabet β] [Alphabet σ]

private def consume (α : Type) [Alphabet α] (d : ℕ) (C : CA_rt (σ × β)) :
    CA_rt ((Option σ × α) × β) :=
  toRtCa (lag d (C.toCellAutomaton.map_embed mask))

private theorem consume_spec (π : σ → α) (w : Word σ) (z : Word α) (C : CA_rt (σ × β)) :
    (A.lift (Prod.snd : Option σ × α → α)).annotate (w.map (raw π) ++ z.map (pad σ)) ∈
        (consume α z.length C).L ↔
      ((A.fixedFuture z).lift π).annotate w ∈ C.L := by
  have input : (w.map (raw π) ++ z.map (pad σ)).map Prod.snd = w.map π ++ z := by
    simp [List.map_map,Function.comp_def,raw,pad]
  rw [← trace_L,← trace_L]
  simp only [annotate,lift,input,fixedFuture,rel_repr,List.length_zip,List.length_take,
    advice_len,List.length_append,List.length_map,le_add_iff_nonneg_right,Nat.zero_le,
    min_eq_left,min_self]
  let y := A (w.map π ++ z)
  change (lag z.length (C.toCellAutomaton.map_embed (mask (α := α)))).trace
      (word_to_config ((w.map (raw π) ++ z.map (pad σ)) ⨂ y)) (w.length+z.length-1) = true ↔ _
  rw [lag_trace,show w.length+z.length-1-z.length = w.length-1 by omega]
  change C.trace (mask ∘ word_to_config ((w.map (raw π) ++ z.map (pad σ)) ⨂ y))
    (w.length-1) = true ↔ _
  rw [mask_word π w z y (by simp [y])]

end Witnesses

open Witnesses in
/-- The continuation is visible to the advice, but the consumer sees the
original exterior and the original deadline, even at length zero. -/
def fixedFuture_rt_closed [Alphabet α] [Alphabet β] (cl : A.rt_closed) (z : Word α) :
    (A.fixedFuture z).rt_closed := by
  intro σ _ π
  let elim := cl (Option σ × α) Prod.snd
  refine ⟨fun C => ((elim.map (consume α z.length C)).rightQuotientWord
    (z.map (pad σ))).map_embed (raw π),fun C => ?_⟩
  ext w
  rw [map_embed_L,CA_rt.rightQuotientWord_spec,elim.spec]
  exact consume_spec π w z C

namespace Witnesses

variable [Alphabet α] [Alphabet β] [Alphabet I]

omit [Alphabet α] in
private theorem trace_snoc {X : Type} [Alphabet X] (C : CArtTransducer α X)
    (p : Word α) (a : α) :
    C.trace_rt (p ++ [a]) = C.trace_rt p ++ [C.trace (p ++ [a]) p.length] := by
  have size : (C.trace_rt (p ++ [a])).length = p.length+1 := by simp
  have split := List.take_succ_eq_append_getElem
    (show p.length < (C.trace_rt (p ++ [a])).length by omega)
  rw [List.take_of_length_le size.le,LCellAutomaton.scan_temporal_independence] at split
  simpa only [trace_rt,List.getElem_map,List.getElem_range] using split

theorem twoStage (B : I → Advice α β) (cl : ∀ i, (B i).rt_closed)
    (prev : ∀ p a i, ∃ j, B j p = ((B i).fixedFuture [a]) p) (i : I) :
    Nonempty (B i).IsTwoStageAdvice := by
  refine twoStage_iff_closed_and_prefixCover.mpr
    ⟨⟨cl i⟩,I,inferInstance,B,fun j => ⟨cl j⟩,fun p s => ?_⟩
  induction s using List.reverseRecOn generalizing i with
  | nil => exact ⟨i,(rel_repr_nil p).symm⟩
  | append_singleton s a ih =>
    obtain ⟨j,eq⟩ := prev (p ++ s) a i
    obtain ⟨k,h⟩ := ih j
    exact ⟨k,by simpa [rel_repr,eq,fixedFuture,List.take_take] using h⟩

end Witnesses

variable [Alphabet α] [Alphabet β]

open Witnesses in
/-- At zero slack the whole menu may consist of length-preserving
transformations. If each is strongly closed, mere existence of parents
is enough: no recognizers for the parent relation are required. -/
theorem twoStage_iff_closed_family :
    Nonempty A.IsTwoStageAdvice ↔
      ∃ (I : Type) (_ : Alphabet I) (B : I → Advice α β), (∃ i, B i = A) ∧
        (∀ i, Nonempty (B i).rt_closed) ∧
        ∀ p a i, ∃ j, B j p = (B i (p ++ [a])).take p.length := by
  constructor
  · rintro ⟨⟨T,rfl⟩⟩
    let U := fun i : T.M.Q => TwoStageAdvice.mk T.β T.C {T.M with q0 := i}
    refine ⟨_,inferInstance,fun i => (U i).advice,⟨T.M.q0,rfl⟩,
      fun i => ⟨two_stage_is_rt_closed (U i)⟩,fun p a i => ?_⟩
    let j := T.M.δ i (T.C.trace (p ++ [a]) p.length)
    refine ⟨j,?_⟩
    change T.M.scanr_q j (T.C.trace_rt p) =
      (T.M.scanr_q i (T.C.trace_rt (p ++ [a]))).take p.length
    rw [trace_snoc,scanr_q_append,List.take_left' (by simp)]
    rfl
  · rintro ⟨I,inst,B,⟨i,rfl⟩,cl,prev⟩
    exact twoStage B (fun j => (cl j).some) prev i

/-- All suffixes can be replaced, separately at each prefix, by one of
finitely many fixed suffixes. No effective choice is needed. -/
theorem HasFiniteWitnesses.twoStage (h : A.HasFiniteWitnesses) (cl : A.rt_closed) :
    Nonempty A.IsTwoStageAdvice := by
  obtain ⟨m,hit⟩ := h
  obtain ⟨z,hz,_⟩ := hit [] []
  let : Inhabited ↥m := ⟨⟨z,hz⟩⟩
  refine twoStage_iff_closed_and_prefixCover.mpr ⟨⟨cl⟩,↥m,inferInstance,
    fun i => A.fixedFuture i.val,fun i => ⟨fixedFuture_rt_closed cl _⟩,fun p s => ?_⟩
  obtain ⟨t,ht,eq⟩ := hit p s
  exact ⟨⟨t,ht⟩,eq.symm⟩

theorem HasFiniteWitnesses.chunked_iff_closed_and_menu (h : A.HasFiniteWitnesses) :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c := by
  refine ⟨IsChunked.closed_and_menu,?_⟩
  rintro ⟨⟨cl⟩,_⟩
  exact (HasPacketStages.twoStage (h.twoStage cl).some).chunked

end CellularAutomata.Advice
