import CellularAutomata.proofs.advice_theory.chunks.observable
import CellularAutomata.proofs.advice_theory.chunks.projection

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

open MenuTests

namespace Chunks

variable {α β : Type} [Alphabet α] {g h : Word α → Word β}

/-- The code is only assumed to be semantically eliminable. Its symbols
may stand for different numbers of letters, including zero. -/
def ClosedExpansion (g : Word α → Word β) : Prop :=
  ∃ (X : Type) (_ : Alphabet X) (B : Advice α X) (_ : B.rt_closed) (f : X → Word β),
    ∀ w, (B w).flatMap f = g w

theorem Guess.closedExpansion (x : Guess g) : ClosedExpansion g := by
  obtain ⟨X,inst,T,f,run⟩ := x
  exact ⟨X,inst,T.advice,two_stage_is_rt_closed T,f,run⟩

private theorem prior {P : Word α → Prop} (h : Test P) : Test fun w => P w.dropLast := by
  obtain ⟨C,ok⟩ := h
  let step := fun (q : Bool × Bool) (x : Bool) => (q.2,x)
  let b := decide ([] ∈ C.L)
  have shift (v : Word Bool) :
      v.foldl step (b,b) = (v.dropLast.getLast?.getD b,v.getLast?.getD b) := by
    induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v a ih => simp [List.foldl_append,ih,step]
  refine ((Test.fold step (b,b) (·.1)).read
    (advice_prefix_mem_is_two_stage_advice C).rt_closed).congr fun w => ?_
  have drop : (Advice.prefix_mem C.L w).dropLast = Advice.prefix_mem C.L w.dropLast := by
    rw [List.dropLast_eq_take,List.dropLast_eq_take,advice_len,(Advice.prefix_mem_causal C.L w).2]
  rw [shift,drop,← ok]
  by_cases e : w.dropLast = []
  · simp [e,b]
  simp [Advice.prefix_mem_getLast?_eq _ _ e]

variable [Alphabet β]

/-- First remove the old code on the prefix, keeping a guess for the
last symbol of the new code. Then remove the new code on the full word.
Neither step uses closure under direct letter images. -/
theorem ClosedExpansion.edit_rt (x : ClosedExpansion g) (y : ClosedExpansion h) (z : Word β) :
    {w | g w = h w.dropLast ++ z} ∈ ℒ (CA_rt α) := by
  obtain ⟨X,instX,B,left,f,gx⟩ := x
  obtain ⟨Y,instY,D,right,k,hy⟩ := y
  let out := fun b : Option X => b.elim [] f
  have first (b : Option X) : Test fun v : Word (α × X) =>
      (v.map Prod.snd).flatMap f ++ out b = h (v.map Prod.fst) ++ z := by
    let elim := right (α × X) Prod.fst
    obtain ⟨C,t⟩ := Test.equalEnds (fun a : (α × X) × Y => f a.1.2) (fun a => k a.2) (out b) z
    refine ⟨elim.map C,fun v => ?_⟩
    rw [elim.spec]
    change (D.lift Prod.fst).annotate v ∈ C.L ↔ _
    rw [t]
    dsimp only
    rw [← List.flatMap_map Prod.fst (fun a : α × X => f a.2),← List.flatMap_map Prod.snd k,
      Advice.annotate,List.map_fst_zip (by simp),List.map_snd_zip (by simp),
      ← List.flatMap_map,← hy]
    rfl
  have last (b : Option X) : Test fun v : Word (α × X) => (v.map Prod.snd).getLast? = b := by
    refine (Test.fold (fun _ a => some a.2) none (· = b)).congr fun v => ?_
    cases v using List.reverseRecOn <;> simp [List.foldl_append]
  have whole (v : Word X) : v.dropLast.flatMap f ++ out v.getLast? = v.flatMap f := by
    cases v using List.reverseRecOn <;> simp [out]
  have all := Test.any fun b => (last b).conj (prior (first b))
  refine Test.iff_rt.mp ((all.read (B.rt_closed_retainInput left)).congr fun w => ?_)
  simp only [List.map_dropLast,Advice.retainInput_fst,Advice.retainInput_snd]
  simp [whole,gx]

theorem Guess.edit_rt (x : Guess g) (y : Guess h) (z : Word β) :
    {w | g w = h w.dropLast ++ z} ∈ ℒ (CA_rt α) :=
  x.closedExpansion.edit_rt y.closedExpansion z

end Chunks

namespace Advice

open CellAutomaton

variable {α β : Type} {A : Advice α β} {c : ℕ}

def HasMenuInAt (A : Advice α β) (tests : Set (Language α)) (c : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : Word α → I → Word β), A.LinkedMenu c u ∧
    ∀ i j (z : Word β), z.length ≤ c+1 → {w | u w i = u w.dropLast j ++ z} ∈ tests

def HasMenuIn (A : Advice α β) (tests : Set (Language α)) : Prop :=
  ∃ c, A.HasMenuInAt tests c

theorem prefixMenu_iff_menuIn_univ_at :
    (∃ K, A.HasPrefixMenu K c) ↔ A.HasMenuInAt Set.univ c := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨u,linked⟩ := h.link
    exact ⟨_,inferInstance,u,linked,fun _ _ _ _ => trivial⟩
  · rintro ⟨I,fin,u,linked,_⟩
    exact ⟨_,linked.prefixMenu⟩

theorem prefixMenu_iff_menuIn_univ :
    (∃ K c, A.HasPrefixMenu K c) ↔ A.HasMenuIn Set.univ := by
  rw [exists_comm]
  exact exists_congr fun _ => prefixMenu_iff_menuIn_univ_at

variable [Alphabet α] [Alphabet β]

theorem IsChunkedAt.menuIn_rt (h : A.IsChunkedAt c) : A.HasMenuInAt (ℒ (CA_rt α)) c := by
  obtain ⟨cl⟩ := h.chunked.closed_and_menu.1
  obtain ⟨I,inst,u,linked,g⟩ := h.observableMenu.guesses (rt_closed_implies_weak_rt_closed cl)
  exact ⟨I,inferInstance,u,linked,fun i j z _ => (g i).guess.edit_rt (g j).guess z⟩

theorem IsChunked.menuIn_rt (h : A.IsChunked) : A.HasMenuIn (ℒ (CA_rt α)) := by
  obtain ⟨d,g⟩ := isChunked_iff_exists_chunkedAt.mp h
  exact ⟨d,g.menuIn_rt⟩

theorem LinkedMenu.guesses_of_tests {I : Type} [Fintype I] {u : Word α → I → Word β}
    (linked : A.LinkedMenu c u) (tests : ∀ i j (z : Word β), z.length ≤ c+1 →
      {w | u w i = u w.dropLast j ++ z} ∈ ℒ (CA_rt α)) :
    ∀ i, Chunks.GuessAt (fun w => u w i) c := by
  classical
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
  refine guesses_of_updates linked.1 probe B (fun w => (B.final_output_probe_disclosure A w).symm) ?_
  intro d i
  by_cases occurs : ∃ p a, probe.value (p ++ [a]) = d
  · obtain ⟨p,a,rfl⟩ := occurs
    obtain ⟨j,z,len,eq⟩ := linked.2.2 p a i
    let e : E := (i,j,⟨z,len⟩)
    have yes := (check (p ++ [a]) e).mpr (by simpa [e] using eq)
    refine ⟨j,z,len,fun q b same => ?_⟩
    simpa [e] using (check (q ++ [b]) e).mp (by rw [same];exact yes)
  exact ⟨i,[],by simp,fun p a eq => (occurs ⟨p,a,eq⟩).elim⟩

/-- For a linked family, semantic closure of an encoding per entry
suffices to recover actual two-stage codes for **every** entry. -/
theorem LinkedMenu.guesses_iff_closed {I : Type} [Fintype I]
    {u : Word α → I → Word β} (linked : A.LinkedMenu c u) :
    (∀ i, Chunks.GuessAt (fun w => u w i) c) ↔
    ∀ i, Chunks.ClosedExpansion (fun w => u w i) :=
  ⟨fun g i => (g i).guess.closedExpansion,
    fun h => linked.guesses_of_tests fun i j z _ => (h i).edit_rt (h j) z⟩

theorem menuIn_rt_iff_closed_family :
    A.HasMenuInAt (ℒ (CA_rt α)) c ↔
      ∃ (I : Type) (_ : Fintype I) (u : Word α → I → Word β),
        A.LinkedMenu c u ∧ ∀ i, Chunks.ClosedExpansion (fun w => u w i) := by
  constructor
  · rintro ⟨I,fin,u,linked,tests⟩
    exact ⟨I,fin,u,linked,linked.guesses_iff_closed.mp (linked.guesses_of_tests tests)⟩
  rintro ⟨I,fin,u,linked,cl⟩
  exact ⟨I,fin,u,linked,fun i j z _ => (cl i).edit_rt (cl j) z⟩

theorem HasMenuInAt.chunked (h : A.HasMenuInAt (ℒ (CA_rt α)) c)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunkedAt c := by
  obtain ⟨I,fin,u,linked,tests⟩ := h
  exact Chunks.of_guesses_at graph (fun i w => u w i) (linked.guesses_of_tests tests) linked.2.1

theorem chunkedAt_iff_closed_and_menuIn_rt :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ A.HasMenuInAt (ℒ (CA_rt α)) c :=
  ⟨fun h => ⟨h.chunked.closed_and_menu.1,h.menuIn_rt⟩,
    fun ⟨⟨cl⟩,m⟩ => m.chunked (A.graph_language_in_ca_rt cl)⟩

theorem HasMenuIn.chunked (h : A.HasMenuIn (ℒ (CA_rt α)))
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunked := by
  obtain ⟨_,m⟩ := h
  exact (m.chunked graph).chunked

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
