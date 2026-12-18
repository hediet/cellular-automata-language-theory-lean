import CellularAutomata.proofs.advice_theory.chunks.forecasts
import CellularAutomata.proofs.uniform_local.pace.values

/-!
# Prefix tests may allow wrong answers

Each test enables an edge from a previous slot to a new one, appending
a short word. Start with the empty word in every slot. On each complete
input, *some* slot must contain the answer among at most `K` distinct
words. No test identifies that slot, and neither the other slots nor
the number of paths have a bound.

Unrestricted tests give exactly plain prefix menus. With RT tests,
strong closure suffices to recover chunks at the original width.
-/

namespace CellularAutomata.Advice

open MenuLinks UniformLocal.Readers

variable {α β I : Type} [Alphabet β] {A : Advice α β} {c : ℕ} {tests : Set (Language α)}

attribute [local instance] pieceAlphabet

namespace MenuLists

abbrev Edge (I β : Type) (c : ℕ) := I × I × Piece β c

private def net (I β : Type) (c : ℕ) : Net (Edge I β c → Bool) I (I × Piece β c) β where
  first _ := true
  on b i e := b (i,e)
  parent _ _ e := e.1
  emit _ _ e := e.2.val

variable [Alphabet I] (b : A.FreeProbe (Edge I β c → Bool))

noncomputable def outputs (w : Word α) (i : I) : Finset (Word β) :=
  (net I β c).values (b.disclosure w) i

theorem snoc (p : Word α) (a : α) (i : I) (v : Word β) :
    v ∈ outputs b (p ++ [a]) i ↔
      ∃ j z, b.value (p ++ [a]) (i,j,z) = true ∧
        ∃ u ∈ outputs b p j, u ++ z.val = v := by
  rw [outputs,FreeProbe.disclosure_snoc,Net.next,Net.step_mem]
  exact Prod.exists

/-- All the values at the parent can follow the same edge. Appending
the same word is injective, so a small slot has only small predecessors. -/
theorem parent_le {p : Word α} {a : α} {i j : I} {z : Piece β c}
    (on : b.value (p ++ [a]) (i,j,z) = true) :
    (outputs b p j).card ≤ (outputs b (p ++ [a]) i).card := by
  apply Finset.card_le_card_of_injOn (· ++ z.val)
  · exact fun _ h => (snoc b _ _ _ _).mpr ⟨j,z,on,_,h,rfl⟩
  exact fun _ _ _ _ e => List.append_cancel_right e

theorem cut (p s : Word α) (i : I) (v : Word β) (hv : v ∈ outputs b (p ++ s) i) :
    ∃ j u, u ∈ outputs b p j ∧ (outputs b p j).card ≤ (outputs b (p ++ s) i).card ∧
      u <+: v ∧ v.length ≤ u.length + (c+1)*s.length := by
  induction s using List.reverseRecOn generalizing i v with
  | nil => exact ⟨i,v,by simpa using hv,by simp,List.prefix_rfl,by simp⟩
  | append_singleton s a ih =>
    rw [← List.append_assoc] at hv ⊢
    obtain ⟨j,z,on,u,mem,rfl⟩ := (snoc b _ _ _ _).mp hv
    obtain ⟨k,t,ht,small,pre,len⟩ := ih j u mem
    refine ⟨k,t,ht,small.trans (parent_le b on),pre.trans (List.prefix_append ..),?_⟩
    rw [List.length_append,List.length_append,List.length_singleton,Nat.mul_succ]
    have := z.property
    omega

end MenuLists

open MenuLists

def HasListMenuAt (A : Advice α β) (tests : Set (Language α)) (c : ℕ) : Prop :=
  ∃ (I : Type) (_ : Alphabet I) (b : A.FreeProbe (Edge I β c → Bool)) (K : ℕ),
    (∀ e, {w | b.value w e = true} ∈ tests) ∧
    ∀ w, ∃ i, A w ∈ outputs b w i ∧ (outputs b w i).card ≤ K

def HasListMenu (A : Advice α β) (tests : Set (Language α)) : Prop :=
  ∃ c, A.HasListMenuAt tests c

theorem HasMenuInAt.lists (h : A.HasMenuInAt tests c) : A.HasListMenuAt tests c := by
  classical
  obtain ⟨I,fin,u,linked,test⟩ := h
  obtain ⟨i₀,_⟩ := linked.2.1 []
  let : Inhabited I := ⟨i₀⟩
  let b : A.FreeProbe (Edge I β c → Bool) :=
    ⟨fun w e => decide (u w e.1 = u w.dropLast e.2.1 ++ e.2.2.val)⟩
  have exactRow (w : Word α) (i : I) : outputs b w i = {u w i} := by
    induction w using List.reverseRecOn generalizing i with
    | nil => rw [linked.1];rfl
    | append_singleton p a ih =>
      ext v
      rw [snoc,Finset.mem_singleton]
      simp only [b,decide_eq_true_eq,List.dropLast_concat,ih,Finset.mem_singleton,exists_eq_left]
      constructor
      · rintro ⟨j,z,eq,rfl⟩
        exact eq.symm
      · rintro rfl
        obtain ⟨j,z,small,eq⟩ := linked.2.2 p a i
        exact ⟨j,⟨z,small⟩,eq,eq.symm⟩
  refine ⟨I,inferInstance,b,1,fun e => ?_,fun w => ?_⟩
  · simpa only [b,decide_eq_true_eq] using test e.1 e.2.1 e.2.2.val e.2.2.property
  obtain ⟨i,eq⟩ := linked.2.1 w
  exact ⟨i,by simp [exactRow,eq],by simp [exactRow]⟩

theorem HasListMenuAt.prefixMenu (h : A.HasListMenuAt tests c) :
    ∃ K, A.HasPrefixMenu K c := by
  obtain ⟨I,inst,b,K,_,hit⟩ := h
  refine ⟨Fintype.card I * K,fun p => ?_⟩
  let small := Finset.univ.filter fun i => (outputs b p i).card ≤ K
  refine ⟨small.biUnion (outputs b p),?_,fun s => ?_⟩
  · exact (Finset.card_biUnion_le_card_mul _ _ K (fun _ h => (Finset.mem_filter.mp h).2)).trans
      (Nat.mul_le_mul_right K (Finset.card_le_univ _))
  obtain ⟨i,mem,size⟩ := hit (p ++ s)
  obtain ⟨j,u,hu,le,pre,len⟩ := cut b p s i _ mem
  refine ⟨u,Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,le.trans size⟩,hu⟩,pre,?_⟩
  rw [advice_len,List.length_append,Nat.succ_mul] at len
  omega

theorem prefixMenu_iff_lists_at :
    (∃ K, A.HasPrefixMenu K c) ↔ A.HasListMenuAt Set.univ c :=
  ⟨fun h => (prefixMenu_iff_menuIn_univ_at.mp h).lists, HasListMenuAt.prefixMenu⟩

theorem prefixMenu_iff_lists :
    (∃ K c, A.HasPrefixMenu K c) ↔ A.HasListMenu Set.univ := by
  rw [exists_comm]
  exact exists_congr fun _ => prefixMenu_iff_lists_at

variable [Alphabet α]

/-- The finite-value readers need not respect the desired width. Use them
only to cover the values of small slots. Every path into a small slot
uses only small slots, so it still witnesses the original width. -/
theorem HasListMenuAt.forecasts (h : A.HasListMenuAt (ℒ (CA_rt α)) c) :
    A.HasClosedForecastsAt c := by
  obtain ⟨I,inst,b,K,test,hit⟩ := h
  obtain ⟨tape⟩ := b.cart_of_rt_bits test
  obtain ⟨R,fin,g,read,all⟩ := (net I β c).readers K
  let u := fun (w : Word α) (r : R) => g r (b.disclosure w)
  have route (w : Word α) (i : I) (v : Word β) (mem : v ∈ outputs b w i)
      (few : (outputs b w i).card ≤ K) :
      ∃ r, ReachableForecast c u w r ∧ u w r = v := by
    induction w using List.reverseRecOn generalizing i v with
    | nil =>
      obtain ⟨r,eq⟩ := all _ i few _ mem
      have nil : v = [] := Finset.mem_singleton.mp (show v ∈ ({[]} : Finset (Word β)) from mem)
      exact ⟨r,(ReachableForecast.nil r).mpr (eq.trans nil),eq⟩
    | append_singleton p a ih =>
      obtain ⟨r,eq⟩ := all _ i few _ mem
      obtain ⟨j,z,on,x,hx,rfl⟩ := (snoc b _ _ _ _).mp mem
      obtain ⟨s,old,hs⟩ := ih j x hx ((parent_le b on).trans few)
      exact ⟨r,(ReachableForecast.snoc ..).mpr ⟨s,_,old,z.property,by rw [hs];exact eq⟩,eq⟩
  refine ⟨R,fin,u,fun w => ?_,fun r => ?_⟩
  · obtain ⟨i,mem,few⟩ := hit w
    exact route w i _ mem few
  obtain ⟨X,instX,T,f,eq⟩ := read r
  exact ⟨X,instX,_,rt_closed_compose_rt_closed _ _ tape.is_two_stage.rt_closed
    (two_stage_is_rt_closed T),f,fun w => eq _⟩

theorem listMenu_iff_rt_edits :
    A.HasListMenuAt (ℒ (CA_rt α)) c ↔ A.HasMenuInAt (ℒ (CA_rt α)) c :=
  ⟨fun h => closedForecasts_iff_rt_edits.mp h.forecasts, HasMenuInAt.lists⟩

theorem chunkedAt_iff_closed_and_lists :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ A.HasListMenuAt (ℒ (CA_rt α)) c := by
  rw [listMenu_iff_rt_edits,chunkedAt_iff_closed_and_menuIn_rt]

theorem HasListMenu.chunked (h : A.HasListMenu (ℒ (CA_rt α)))
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunked := by
  obtain ⟨_,m⟩ := h
  exact ((listMenu_iff_rt_edits.mp m).chunked graph).chunked

theorem chunked_iff_graph_and_lists :
    A.IsChunked ↔ A.graph_language ∈ ℒ (CA_rt (α × β)) ∧ A.HasListMenu (ℒ (CA_rt α)) := by
  refine ⟨fun h => ?_,fun ⟨graph,m⟩ => m.chunked graph⟩
  obtain ⟨graph,c,m⟩ := chunked_iff_graph_and_menuIn_rt.mp h
  exact ⟨graph,c,m.lists⟩

theorem chunked_iff_closed_and_lists :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ A.HasListMenu (ℒ (CA_rt α)) :=
  ⟨fun h => ⟨h.closed_and_menu.1,(chunked_iff_graph_and_lists.mp h).2⟩,
    fun ⟨⟨cl⟩,m⟩ => m.chunked (A.graph_language_in_ca_rt cl)⟩

end CellularAutomata.Advice
