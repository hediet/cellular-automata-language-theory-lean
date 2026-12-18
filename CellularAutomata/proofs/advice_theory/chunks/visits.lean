import CellularAutomata.proofs.advice_theory.chunks.splice

/-!
# Markers with one possible site per prefix

The site need not be known at the prefix, or even be marked on that
prefix. Across all continuations, at most one site *inside* it can be
marked. Once a site has been visited, any different visit on the same
branch must lie beyond the whole prefix on which the first visit occurred.
-/

namespace CellularAutomata.Advice

open MenuTests

variable {α : Type} {M : Advice α Bool} {c : ℕ}

def OneSite (M : Advice α Bool) :=
  ∀ ⦃p x y : Word α⦄, p <+: x → p <+: y → ∀ ⦃i j⦄, i < p.length → j < p.length →
    (M x)[i]? = some true → (M y)[j]? = some true → i = j

theorem OneSite.prefixMenu (h : M.OneSite) : M.HasPrefixMenu 2 0 := by
  intro p
  obtain ⟨d,unique⟩ : ∃ d, ∀ x, p <+: x → ∀ i, i < p.length → (M x)[i]? = some true → i = d := by
    by_cases hit : ∃ y, p <+: y ∧ ∃ j, j < p.length ∧ (M y)[j]? = some true
    · obtain ⟨y,py,j,hj,yes⟩ := hit
      exact ⟨j,fun _ px _ hi mark => h px py hi hj mark yes⟩
    exact ⟨0,fun x px i hi mark => (hit ⟨x,px,i,hi,mark⟩).elim⟩
  let row := fun b : Bool => (List.range p.length).map fun i => b && decide (i = d)
  refine ⟨{row false,row true},(Finset.card_insert_le ..).trans (by simp),fun s =>
    ⟨(M (p ++ s)).take p.length,?_,List.take_prefix ..,by simp⟩⟩
  have eq : (M (p ++ s)).take p.length = row (decide ((M (p ++ s))[d]? = some true)) := by
    apply List.ext_getElem (by simp [row])
    intro i hi _
    have lt : i < p.length := by simpa using hi
    rw [List.getElem_take,List.getElem_map,List.getElem_range]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,List.getElem_eq_iff]
    exact ⟨fun e => by
      have same := unique _ (List.prefix_append ..) i lt e
      exact ⟨same ▸ e,same⟩,fun ⟨e,same⟩ => same.symm ▸ e⟩
  rw [eq]
  cases decide ((M (p ++ s))[d]? = some true) <;> simp

/-- Commit at every visit, including repeated visits to the same site. -/
noncomputable def visits (M : Advice α Bool) : Advice α Bool :=
  M.splice {w | true ∈ M w}

theorem OneSite.visits_iff (h : M.OneSite) {w : Word α} {i : ℕ} (hi : i < w.length) :
    (M.visits w)[i]'(by simpa using hi) = true ↔
      ∃ q, q <+: w ∧ (M q)[i]? = some true := by
  let L : Language α := {w | true ∈ M w}
  obtain ⟨p,pre,lo,cut,first,eq⟩ := M.splice_source L hi
  rw [List.getElem_eq_iff,show M.visits = M.splice L from rfl,eq]
  refine ⟨fun e => ⟨p,pre,e⟩,?_⟩
  rintro ⟨q,sub,hit⟩
  have inside : i < q.length := by simpa using (List.getElem?_eq_some_iff.mp hit).choose
  have le := first q sub inside (List.mem_iff_getElem?.mpr ⟨i,hit⟩)
  have pq := List.prefix_of_prefix_length_le pre sub le
  rcases cut with yes|rfl
  · obtain ⟨j,mark⟩ := List.mem_iff_getElem?.mp yes
    have hj : j < p.length := by simpa using (List.getElem?_eq_some_iff.mp mark).choose
    rwa [h pq List.prefix_rfl lo hj hit mark]
  rwa [← pq.eq_of_length_le sub.length_le] at hit

theorem IsChunkedAt.visits [Alphabet α] (h : M.IsChunkedAt c) : M.visits.IsChunkedAt c := by
  have t := (Test.marked id).read h.chunked.closed_and_menu.1.some
  exact h.splice (Test.iff_rt.mp (t.congr fun _ => by simp))

theorem IsChunked.visits [Alphabet α] (h : M.IsChunked) : M.visits.IsChunked := by
  obtain ⟨_,code⟩ := isChunked_iff_exists_chunkedAt.mp h
  exact code.visits.chunked

end CellularAutomata.Advice
