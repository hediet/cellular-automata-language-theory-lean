import CellularAutomata.proofs.advice_theory.chunks.cuts
import CellularAutomata.proofs.advice_theory.chunks.edits

/-!
# Forecasts need not all have parents

At each input prefix a finite family supplies candidate words. For each
complete input there must be *some* walk from the empty word to the answer,
appending at most `c+1` letters each time. Unused forecasts can be arbitrary.

No walk, parent or reachability tests are supplied. If the forecasts are
expansions of strongly RT-closed codes, short edits are RT tests. A finite
forward scan of these tests finds the reachable slots. Replacing all other
forecasts by the empty word gives an everywhere linked family at the same
width.
-/

namespace CellularAutomata.Advice

open Chunks MenuLinks MenuTests

variable {α β I X : Type} {A : Advice α β} {c : ℕ} {u : Word α → I → Word β}

def ReachableForecast (c : ℕ) (u : Word α → I → Word β) : Word α → I → Prop :=
  List.reverseRec (motive := fun _ => I → Prop) (fun i => u [] i = [])
    (fun p a live i => ∃ j z, live j ∧ z.length ≤ c+1 ∧ u (p ++ [a]) i = u p j ++ z)

@[simp] theorem ReachableForecast.nil (i : I) :
    ReachableForecast c u [] i ↔ u [] i = [] := by simp [ReachableForecast]

theorem ReachableForecast.snoc (p : Word α) (a : α) (i : I) :
    ReachableForecast c u (p ++ [a]) i ↔
      ∃ j z, ReachableForecast c u p j ∧ z.length ≤ c+1 ∧ u (p ++ [a]) i = u p j ++ z := by
  simp only [ReachableForecast,List.reverseRec_concat]

def HasForecasts (A : Advice α β) (c : ℕ) (u : Word α → I → Word β) :=
  ∀ w, ∃ i, ReachableForecast c u w i ∧ u w i = A w

theorem LinkedMenu.forecasts (h : A.LinkedMenu c u) : A.HasForecasts c u := by
  have all (w : Word α) (i : I) : ReachableForecast c u w i := by
    induction w using List.reverseRecOn generalizing i with
    | nil => exact (ReachableForecast.nil i).mpr (h.1 i)
    | append_singleton p a ih =>
      obtain ⟨j,z,len,eq⟩ := h.2.2 p a i
      exact (ReachableForecast.snoc ..).mpr ⟨j,z,ih j,len,eq⟩
  intro w
  obtain ⟨i,eq⟩ := h.2.1 w
  exact ⟨i,all w i,eq⟩

theorem FreeProbe.cart_of_rt_bits [Alphabet α] [Alphabet β] [Alphabet X]
    (b : A.FreeProbe (X → Bool)) (tests : ∀ i, {w | b.value w i = true} ∈ ℒ (CA_rt α)) :
    Nonempty b.disclosure.is_cart_advice := by
  obtain ⟨C,obs⟩ := probe_of_rt_bits A b.value tests
  have same : (C.final_output_probe A).toFreeProbe = b := congrArg FreeProbe.mk obs
  rw [← same]
  exact ⟨C,advice_eq_iff (funext fun w => (C.final_output_probe_disclosure A w).symm)⟩

namespace Forecasts

open Classical in
noncomputable def prune (c : ℕ) (u : Word α → I → Word β) (w : Word α) (i : Option I) :=
  i.elim [] fun j => if ReachableForecast c u w j then u w j else []

theorem linked (h : A.HasForecasts c u) : A.LinkedMenu c (prune c u) := by
  refine ⟨?_,fun w => ?_,fun p a i => ?_⟩
  · rintro (_|i)
    · rfl
    simp [prune]
  · obtain ⟨i,live,eq⟩ := h w
    exact ⟨some i,by simp [prune,live,eq]⟩
  cases i with
  | none => exact ⟨none,[],by simp,rfl⟩
  | some i =>
    by_cases live : ReachableForecast c u (p ++ [a]) i
    · obtain ⟨j,z,old,len,eq⟩ := (ReachableForecast.snoc ..).mp live
      exact ⟨some j,z,len,by simp [prune,live,old,eq]⟩
    exact ⟨none,[],by simp,by simp [prune,live]⟩

variable [Alphabet α]

open Classical in
private theorem mask {g : Word α → Word β} (h : ClosedExpansion g)
    {P : Word α → Prop} (test : Test P) :
    ClosedExpansion fun w => if P w then g w else [] := by
  obtain ⟨Y,fin,B,cl,f,eq⟩ := h
  let L : Language α := {v | P v}
  let D := broadcastLanguage_two_stage_of_language_rt L (Test.iff_rt.mp test)
  let emit := fun x : Y × Bool => if x.2 then f x.1 else []
  refine ⟨_,_,_,rt_closed_zip B _ cl D.rt_closed,emit,fun w => ?_⟩
  have run (v : Word Y) (b : Bool) : (v ⨂ List.replicate v.length b).flatMap emit =
      if b then v.flatMap f else [] := by
    induction v with
    | nil => simp
    | cons a v ih =>
      rw [List.length_cons,List.replicate_succ,List.zip_cons_cons,List.flatMap_cons,ih]
      cases b <;> simp [emit]
  rw [zip_apply]
  have checked := run (B w) (decide (w ∈ L))
  rw [advice_len] at checked
  exact checked.trans (if_congr (show decide (w ∈ L) = true ↔ P w from decide_eq_true_iff)
    (eq w) rfl)

variable [Alphabet β]

attribute [local instance] pieceAlphabet

private theorem live_rt [Alphabet I] (A : Advice α β)
    (closed : ∀ i, ClosedExpansion fun w => u w i) (c : ℕ) (i : I) :
    Test fun w => ReachableForecast c u w i := by
  let E := I × I × Piece β c
  let b : A.FreeProbe (E → Bool) :=
    ⟨fun w e => decide (u w e.1 = u w.dropLast e.2.1 ++ e.2.2.val)⟩
  have tests (e : E) : {w | b.value w e = true} ∈ ℒ (CA_rt α) := by
    simpa only [b,decide_eq_true_eq] using (closed e.1).edit_rt (closed e.2.1) e.2.2.val
  obtain ⟨tape⟩ := b.cart_of_rt_bits tests
  let start := fun j => decide (u [] j = [])
  let step := fun (q : I → Bool) (x : E → Bool) (j : I) =>
    decide (∃ k z, q k = true ∧ x (j,k,z) = true)
  have run (w : Word α) (j : I) :
      (b.disclosure w).foldl step start j = true ↔ ReachableForecast c u w j := by
    induction w using List.reverseRecOn generalizing j with
    | nil => simp [FreeProbe.disclosure,start]
    | append_singleton p a ih =>
      rw [FreeProbe.disclosure_snoc,List.foldl_append,List.foldl_cons,List.foldl_nil,
        ReachableForecast.snoc]
      simp only [step,decide_eq_true_eq,ih]
      simp only [b,List.dropLast_concat,decide_eq_true_eq]
      exact ⟨fun ⟨k,z,r,e⟩ => ⟨k,_,r,z.property,e⟩,fun ⟨k,z,r,l,e⟩ => ⟨k,⟨z,l⟩,r,e⟩⟩
  exact ((Test.fold step start (fun q => q i)).read tape.is_two_stage.rt_closed).congr
    (fun w => run w i)

theorem prune_closed [Alphabet I] (A : Advice α β)
    (closed : ∀ i, ClosedExpansion fun w => u w i) (c : ℕ) (i : Option I) :
    ClosedExpansion fun w => prune c u w i := by
  cases i with
  | none => exact ⟨_,_,_,two_stage_is_rt_closed (ca_to_two_stage (ca_trace_id_word α)),
      fun _ => [],fun w => by simp [prune]⟩
  | some i => exact mask (closed i) (live_rt A closed c i)

end Forecasts

theorem prefixMenu_iff_forecasts_at [DecidableEq β] :
    (∃ K, A.HasPrefixMenu K c) ↔
      ∃ (I : Type) (_ : Fintype I) (u : Word α → I → Word β), A.HasForecasts c u := by
  constructor
  · rintro ⟨K,h⟩
    obtain ⟨v,linked⟩ := h.link
    exact ⟨_,inferInstance,v,linked.forecasts⟩
  · rintro ⟨I,inst,u,h⟩
    exact ⟨_,(Forecasts.linked h).prefixMenu⟩

variable [Alphabet α] [Alphabet β]

def HasClosedForecastsAt (A : Advice α β) (c : ℕ) : Prop :=
  ∃ (I : Type) (_ : Alphabet I) (u : Word α → I → Word β),
    A.HasForecasts c u ∧ ∀ i, ClosedExpansion fun w => u w i

theorem closedForecasts_iff_rt_edits :
    A.HasClosedForecastsAt c ↔ A.HasMenuInAt (ℒ (CA_rt α)) c := by
  rw [menuIn_rt_iff_closed_family]
  constructor
  · rintro ⟨I,inst,u,h,cl⟩
    exact ⟨_,inferInstance,_,Forecasts.linked h,Forecasts.prune_closed A cl c⟩
  · rintro ⟨I,inst,u,h,cl⟩
    classical
    obtain ⟨i,_⟩ := h.2.1 []
    let : Inhabited I := ⟨i⟩
    exact ⟨I,inferInstance,u,h.forecasts,cl⟩

theorem chunkedAt_iff_closed_and_forecasts :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ A.HasClosedForecastsAt c := by
  rw [closedForecasts_iff_rt_edits,chunkedAt_iff_closed_and_menuIn_rt]

theorem chunked_iff_closed_and_forecasts :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ c, A.HasClosedForecastsAt c := by
  rw [isChunked_iff_exists_chunkedAt]
  simp only [chunkedAt_iff_closed_and_forecasts,exists_and_left]

/-- Ordinary, length-preserving forecasts. Only pointwise coverage is
required: different splits can be witnessed by unrelated indices. -/
def HasClosedPrefixCover (A : Advice α β) : Prop :=
  ∃ (I : Type) (_ : Alphabet I) (B : I → Advice α β), (∀ i, Nonempty (B i).rt_closed) ∧
    ∀ p s, ∃ i, B i p = rel_repr A p s

theorem HasClosedPrefixCover.forecasts (h : A.HasClosedPrefixCover) : A.HasClosedForecastsAt 0 := by
  obtain ⟨I,inst,B,cl,cover⟩ := h
  let u := fun w i => B i w
  have live (p s : Word α) (i : I) (eq : u p i = rel_repr A p s) :
      ReachableForecast 0 u p i := by
    induction p using List.reverseRecOn generalizing s i with
    | nil => simp [eq,rel_repr]
    | append_singleton p a ih =>
      obtain ⟨j,prev⟩ := cover p (a :: s)
      have inside : p.length < (A (p ++ a :: s)).length := by simp
      refine (ReachableForecast.snoc ..).mpr
        ⟨j,[(A (p ++ a :: s))[p.length]],ih _ j prev,le_rfl,?_⟩
      rw [eq,show u p j = _ from prev]
      simpa only [rel_repr,List.append_assoc,List.singleton_append,List.length_append,
        List.length_singleton] using List.take_succ_eq_append_getElem inside
  refine ⟨I,inst,u,fun w => ?_,fun i => ⟨β,_,B i,(cl i).some,fun x => [x],?_⟩⟩
  · obtain ⟨i,eq⟩ := cover w []
    exact ⟨i,live w [] i eq,eq.trans (rel_repr_nil w)⟩
  exact fun _ => List.flatMap_singleton' _

theorem twoStage_iff_closed_and_prefixCover :
    Nonempty A.IsTwoStageAdvice ↔ Nonempty A.rt_closed ∧ A.HasClosedPrefixCover := by
  constructor
  · rintro ⟨⟨T,rfl⟩⟩
    let U := fun i : T.M.Q => TwoStageAdvice.mk T.β T.C {T.M with q0 := i}
    refine ⟨⟨two_stage_is_rt_closed T⟩,_,inferInstance,fun i => (U i).advice,
      fun i => ⟨two_stage_is_rt_closed (U i)⟩,fun p s => ?_⟩
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (two_stage_advice_in_possible T p s)
    exact ⟨i,eq⟩
  · rintro ⟨cl,h⟩
    exact isChunkedAt_zero_iff.mp (chunkedAt_iff_closed_and_forecasts.mpr ⟨cl,h.forecasts⟩)

end CellularAutomata.Advice
