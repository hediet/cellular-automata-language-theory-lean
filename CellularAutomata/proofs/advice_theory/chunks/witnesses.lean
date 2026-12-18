import CellularAutomata.proofs.advice_theory.chunks.forecasts
import CellularAutomata.proofs.advice_theory.packet_restarts.skew
import CellularAutomata.proofs.constructions.right_quotient_rt

/-!
# Menus witnessed by finitely many actual continuations

The witnessing suffix can depend on both the prefix and the continuation.
We are not given a finite-state rule for choosing it, or even a decision
procedure for equality of two predictions. Strong RT closure supplies the
comparisons: it is preserved by appending a fixed suffix and restricting
the answer back to the original length. Chunk readers also support this
operation at their original width.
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

open MenuLinks Chunks

variable {c : ℕ} {u : Word α → I → Word β}

private def trial (u : Word α → I → Word β) (w : Word α) (i : I × Piece β c) :=
  (u w i.1 ++ if w.isEmpty then [] else i.2.val).dropLast

private theorem trial_closed [Alphabet α] [Alphabet β] (i : I × Piece β c)
    (g : Guess (fun w => u w i.1)) : ClosedExpansion (fun w => trial u w i) := by
  have drop (v : Word β) : (beforeLast (fun _ => true) v).2 = v.dropLast := by
    cases v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v b => simp [beforeLast_append,beforeLast]
  simpa only [drop,trial] using (g.cutBeforeLast (fun _ => true) i.2.val).closedExpansion

/- A final guessed chunk can overflow the last step. Push just the
excess back by one step, appending a dummy letter that is dropped. -/
private theorem split [Alphabet β] (x y : Word β) (n : ℕ)
    (old : x.length ≤ (c+1)*n) (size : y.length ≤ (c+1)+(c+1))
    (fit : (x ++ y).dropLast.length ≤ (c+1)*(n+1)) :
    ∃ z : Piece β c, ∃ v, (x ++ z.val).dropLast.length ≤ (c+1)*n ∧ v.length ≤ c+1 ∧
      (x ++ y).dropLast = (x ++ z.val).dropLast ++ v := by
  by_cases empty : y = []
  · subst y
    exact ⟨⟨[],by simp⟩,[],by simp;omega,by simp,by simp⟩
  rw [List.dropLast_append_of_ne_nil empty,List.length_append,Nat.mul_succ] at fit
  let d := y.dropLast.length - (c+1)
  have short : d ≤ c := by simp only [d,List.length_dropLast];omega
  refine ⟨⟨y.dropLast.take d ++ [default],by simp;omega⟩,y.dropLast.drop d,?_⟩
  rw [← List.append_assoc,List.dropLast_concat,List.dropLast_append_of_ne_nil empty,
    List.append_assoc,List.take_append_drop,List.length_append,List.length_take,List.length_drop]
  unfold d
  exact ⟨by omega,by omega,rfl⟩

private theorem reachable [Alphabet β] (link : A.LinkedMenu c u)
    (w : Word α) (i : I) (z : Piece β c)
    (fit : (u w i ++ z.val).dropLast.length ≤ (c+1)*w.length) :
    ReachableForecast c (trial u) w (i,z) ∧ trial u w (i,z) = (u w i ++ z.val).dropLast := by
  have bound (p : Word α) (j : I) : (u p j).length ≤ (c+1)*p.length := by
    induction p using List.reverseRecOn generalizing j with
    | nil => simp [link.1]
    | append_singleton p a ih =>
      obtain ⟨k,t,small,step⟩ := link.2.2 p a j
      rw [step,List.length_append,List.length_append,List.length_singleton,Nat.mul_succ]
      exact Nat.add_le_add (ih k) small
  induction w using List.reverseRecOn generalizing i z with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (by simpa using fit :
      (u [] i ++ z.val).dropLast.length ≤ 0))
    rw [empty]
    simp [trial,link.1]
  | append_singleton p a ih =>
    have eq : trial u (p ++ [a]) (i,z) = (u (p ++ [a]) i ++ z.val).dropLast := by
      simp [trial]
    refine ⟨(ReachableForecast.snoc ..).mpr ?_,eq⟩
    obtain ⟨j,t,small,step⟩ := link.2.2 p a i
    rw [step,List.append_assoc,List.length_append,List.length_singleton] at fit
    obtain ⟨r,v,room,width,move⟩ := split _ (t ++ z.val) _ (bound p j)
      (by rw [List.length_append];exact Nat.add_le_add small z.property) fit
    obtain ⟨prev,correct⟩ := ih j r room
    exact ⟨_,_,prev,width,by rw [eq,step,List.append_assoc,move,correct]⟩

attribute [local instance] pieceAlphabet

theorem letter [Alphabet α] [Alphabet β] (h : A.IsChunkedAt c) (a : α) :
    (A.fixedFuture [a]).IsChunkedAt c := by
  have cl := h.chunked.closed_and_menu.1.some
  obtain ⟨I,inst,u,link,guesses⟩ := h.observableMenu.guesses (rt_closed_implies_weak_rt_closed cl)
  refine chunkedAt_iff_closed_and_forecasts.mpr ⟨⟨fixedFuture_rt_closed cl [a]⟩,
    I × Piece β c,inferInstance,trial u,?_,fun i => trial_closed i (guesses i.1).guess⟩
  intro w
  obtain ⟨i,eq⟩ := link.2.1 (w ++ [a])
  obtain ⟨j,t,small,step⟩ := link.2.2 w a i
  have answer : (u w j ++ t).dropLast = A.fixedFuture [a] w := by
    rw [← step,eq,List.dropLast_eq_take,advice_len]
    simp [fixedFuture,rel_repr]
  obtain ⟨ok,out⟩ := reachable link w j ⟨t,small⟩ (by
    rw [answer,advice_len];exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact ⟨_,ok,out.trans answer⟩

variable [Alphabet α] [Alphabet β] [Alphabet I]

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

/-- Appending a fixed input and cutting the output back to the original
length does not increase the maximum number of letters per step. -/
theorem IsChunkedAt.fixedFuture {c : ℕ} (h : A.IsChunkedAt c) (z : Word α) :
    (A.fixedFuture z).IsChunkedAt c := by
  induction z with
  | nil =>
    rwa [show A.fixedFuture [] = A from advice_eq_iff (funext rel_repr_nil)]
  | cons a z ih =>
    have eq : A.fixedFuture (a :: z) = (A.fixedFuture z).fixedFuture [a] := by
      apply advice_eq_iff
      funext w
      simp [Advice.fixedFuture,rel_repr,List.take_take]
    rw [eq]
    exact Witnesses.letter ih a

theorem IsChunked.fixedFuture (h : A.IsChunked) (z : Word α) : (A.fixedFuture z).IsChunked := by
  obtain ⟨_,code⟩ := isChunked_iff_exists_chunkedAt.mp h
  exact (code.fixedFuture z).chunked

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
    rw [CArtTransducer.trace_rt_snoc,scanr_q_append,List.take_left' (by simp)]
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
