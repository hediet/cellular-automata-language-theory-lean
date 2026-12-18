import Mathlib.Data.Set.Finite.List
import CellularAutomata.proofs.advice_theory.chunks.observable
import CellularAutomata.proofs.uniform_local.pace.compare

/-!
# Prefix menus classified by the languages of their edits

For entries `i,j` and a short word `z`, ask whether the current `i`
equals the previous `j` followed by `z`. No update function is given.
The forward implication recognizes **all** such equalities, including
accidental matches between wrong predictions of arbitrary lengths.
The converse needs no test for which prediction is correct in the menu:
the graph test on the complete input makes that final choice.
-/

namespace CellularAutomata

namespace Chunks

open FiniteStateTransducer

variable {α β X Y : Type} [Alphabet α]

private def skipLast (M : FiniteStateTransducer X Y) [Alphabet Y] :
    FiniteStateTransducer X (Option Y) where
  Q := Option M.Q × Option Y
  q0 := (none,none)
  δ q x :=
    match q.1 with
    | none => (some M.q0,none)
    | some i => (some (M.δ i x),some (M.f (M.δ i x)))
  f := Prod.snd

private theorem skipLast_spec [Alphabet Y] (M : FiniteStateTransducer X Y)
    (f : Y → Word β) (z : Word β) (v : Word X) :
    ((skipLast M).scanr v).flatMap (fun y => y.elim z f) =
      (M.scanr v.dropLast).flatMap f ++ if v = [] then [] else z := by
  classical
  have run (p : Word X) (i : M.Q) (r : Option Y) :
      ((skipLast M).scanr_q (some i,r) p).flatMap (fun y => y.elim z f) =
        (M.scanr_q i p).flatMap f := by
    induction p using List.reverseRecOn generalizing i r with
    | nil => rfl
    | append_singleton p x ih =>
      rw [scanr_q_append,scanr_q_append,List.flatMap_append,List.flatMap_append]
      exact congrArg (· ++ (M.scanr_q i [x]).flatMap f)
        (ih (M.δ i x) (some (M.f (M.δ i x))))
  cases v using List.reverseRecOn with
  | nil => rfl
  | append_singleton p a =>
    rw [scanr,scanr_q_append,List.flatMap_append,List.dropLast_concat,ite_eq_right (by simp)]
    exact congrArg₂ List.append (run p M.q0 none) (List.flatMap_singleton (fun y : Option Y =>
      y.elim z f) none)

private theorem Guess.previous {g : Word α → Word β} (h : Guess g) (z : Word β) :
    Guess fun w => g w.dropLast ++ if w = [] then [] else z := by
  obtain ⟨Y,inst,T,f,eq⟩ := h
  refine ⟨Option Y,inferInstance,⟨_,T.C,skipLast T.M⟩,fun a => a.elim z f,fun w => ?_⟩
  change ((skipLast T.M).scanr (T.C.trace_rt w)).flatMap (fun a => a.elim z f) = _
  have drop : (T.C.trace_rt w).dropLast = T.C.trace_rt w.dropLast := by
    rw [List.dropLast_eq_take,List.dropLast_eq_take,T.C.trace_rt_is_causal.prefix,
      T.C.trace_rt_is_causal.len]
  have nil : T.C.trace_rt w = [] ↔ w = [] := by
    rw [← List.length_eq_zero_iff,T.C.trace_rt_is_causal.len,List.length_eq_zero_iff]
  rw [skipLast_spec,drop]
  exact congrArg₂ List.append (eq w.dropLast) (if_congr nil rfl rfl)

theorem Guess.edit_rt [Alphabet β] {g h : Word α → Word β} (x : Guess g) (y : Guess h)
    (z : Word β) :
    {w | g w = h w.dropLast ++ z} ∈ ℒ (CA_rt α) := by
  obtain ⟨C,eq⟩ := ℒ_CA_rt_iff.mp (x.equal_rt (y.previous z))
  refine ℒ_CA_rt_iff.mpr ⟨fix_empty (decide (g [] = h [] ++ z)) C,?_⟩
  ext w
  have ok : w ∈ C.L ↔ g w = h w.dropLast ++ if w = [] then [] else z :=
    Set.ext_iff.mp eq w
  rw [fix_empty_spec,Set.mem_ofPred_eq]
  by_cases e : w = [] <;> simp [e,ok]

end Chunks

namespace Advice

open CellAutomaton

variable {α β : Type} {A : Advice α β}

def HasMenuIn (A : Advice α β) (tests : Set (Language α)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : ℕ) (u : Word α → I → Word β), A.LinkedMenu c u ∧
    ∀ i j (z : Word β), z.length ≤ c+1 → {w | u w i = u w.dropLast j ++ z} ∈ tests

theorem prefixMenu_iff_menuIn_univ :
    (∃ K c, A.HasPrefixMenu K c) ↔ A.HasMenuIn Set.univ := by
  rw [prefixMenu_iff_linked]
  simp [HasMenuIn]

variable [Alphabet α] [Alphabet β]

theorem IsChunked.menuIn_rt (h : A.IsChunked) : A.HasMenuIn (ℒ (CA_rt α)) := by
  obtain ⟨cl⟩ := h.closed_and_menu.1
  obtain ⟨I,inst,c,u,linked,g⟩ := h.observableMenu.guesses (rt_closed_implies_weak_rt_closed cl)
  exact ⟨I,inferInstance,c,u,linked,fun i j z _ => (g i).edit_rt (g j) z⟩

theorem HasMenuIn.chunked (h : A.HasMenuIn (ℒ (CA_rt α)))
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunked := by
  classical
  obtain ⟨I,fin,c,u,linked,tests⟩ := h
  obtain ⟨i0,_⟩ := linked.2.1 []
  let : Inhabited I := ⟨i0⟩
  let Piece := {z : Word β // z.length ≤ c+1}
  let : Inhabited Piece := ⟨⟨[],by simp⟩⟩
  let : Fintype Piece := (List.finite_length_le β (c+1)).fintype
  let E := I × I × Piece
  choose C ok using fun e : E => ℒ_CA_rt_iff.mp (tests e.1 e.2.1 e.2.2.val e.2.2.property)
  let B : CArtTransducer α (E → Bool) := ProdCA fun e => (C e).toCellAutomaton
  let probe := B.final_output_probe A
  have check (w : Word α) (e : E) :
      probe.value w e = true ↔ u w e.1 = u w.dropLast e.2.1 ++ e.2.2.val := by
    change B.trace w (w.length-1) e = true ↔ _
    rw [trace_eq_comp]
    unfold B
    rw [ProdCA.comp]
    change (C e).trace w (w.length-1) = true ↔ _
    rw [trace_L,ok]
    rfl
  apply Fractional.restartable_iff_chunked.mp
  refine Chunks.of_guesses graph (fun i w => u w i) ?_ (fun w _ => linked.2.1 w)
  refine guesses_of_updates linked.1 probe B (fun w => (B.final_output_probe_disclosure A w).symm) ?_
  intro d i
  by_cases occurs : ∃ p a, probe.value (p ++ [a]) = d
  · obtain ⟨p,a,rfl⟩ := occurs
    obtain ⟨j,z,len,eq⟩ := linked.2.2 p a i
    let e : E := (i,j,⟨z,len⟩)
    have yes := (check (p ++ [a]) e).mpr (by simpa [e] using eq)
    refine ⟨j,z,fun q b same => ?_⟩
    simpa [e] using (check (q ++ [b]) e).mp (by rw [same];exact yes)
  exact ⟨i,[],fun p a eq => (occurs ⟨p,a,eq⟩).elim⟩

theorem chunked_iff_graph_and_menuIn_rt :
    A.IsChunked ↔ A.graph_language ∈ ℒ (CA_rt (α × β)) ∧ A.HasMenuIn (ℒ (CA_rt α)) :=
  ⟨fun h => ⟨A.graph_language_in_ca_rt h.closed_and_menu.1.some,h.menuIn_rt⟩,
    fun ⟨graph,h⟩ => h.chunked graph⟩

theorem chunked_iff_closed_and_menuIn_rt :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ A.HasMenuIn (ℒ (CA_rt α)) :=
  ⟨fun h => ⟨h.closed_and_menu.1,h.menuIn_rt⟩,
    fun ⟨⟨cl⟩,m⟩ => m.chunked (A.graph_language_in_ca_rt cl)⟩

theorem chunked_iff_closed_and_menuIn_advised :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ A.HasMenuIn (ℒ (CA_rt (α × β) + A)) := by
  rw [chunked_iff_closed_and_menuIn_rt]
  exact and_congr_right fun ⟨cl⟩ => by rw [(rt_closed_implies_weak_rt_closed cl).language_eq]

end Advice
end CellularAutomata
