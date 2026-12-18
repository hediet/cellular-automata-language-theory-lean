import CellularAutomata.proofs.advice_theory.chunks.lookup
import CellularAutomata.proofs.advice_theory.chunks.screened

/-!
# The prefix-menu converse for spatial producers

Replacing strong closure by spatial LT in the converse forces language
collapse, even on a binary alphabet with two exact predictions. Put the
answer of a `2*(n-1)` recognizer only at the last cell: every nonempty
continuation makes the entire old prefix blank.

For spatial producers this removes the collapse premise from both
equivalences: sparse futures correspond to unique projection, arbitrary
futures to bounded RT list covers of projected partial functions.
-/

namespace CellularAutomata

open CellAutomaton Chunks

namespace MenuLanguage.LastBit

def answer (C : CA_2n Bool) : Advice Bool Bool where
  f w := (markLast w).map fun x => x.2 && C.accepts w

variable (C : CA_2n Bool)

private theorem blank (p s : Word Bool) (ne : s ≠ []) :
    rel_repr (answer C) p s = List.replicate p.length false := by
  have := List.length_pos_of_ne_nil ne
  apply List.ext_getElem (by simp [rel_repr])
  intro i _ h
  rw [List.length_replicate] at h
  simp [rel_repr,answer,markLast,show i+1 ≠ p.length+s.length by omega]

theorem sparse : (answer C).HasSparseFutures := by
  apply Advice.HasSparseFutures.of_length
  intro p s t len
  by_cases ne : s = []
  · have : t = [] := by simpa [ne] using len.symm
    rw [ne,this]
  rw [blank C p s ne,blank C p t (by simpa [← List.length_eq_zero_iff,← len] using ne)]

theorem menu : (answer C).HasPrefixMenu 2 0 := by
  intro p
  refine ⟨{answer C p,List.replicate p.length false},(Finset.card_insert_le ..).trans (by simp),
    fun s => ⟨rel_repr (answer C) p s,?_,List.take_prefix ..,by simp [rel_repr]⟩⟩
  by_cases e : s = []
  · simp [e,rel_repr_nil]
  simp [blank C p s e]

theorem spatial : Nonempty ((answer C).IsTimeAdvice (fun n => 3*n)) := by
  let D := (idCA (Option Bool)).composeKSteps C.toCellAutomaton 2
  let R : Advice Bool Bool := ⟨fun w => (List.range w.length).map fun i =>
    D.trace w (3*w.length-1-i),by simp⟩
  have row : R.IsTimeAdvice (fun n => 3*n) :=
    Spatial.fromTrace D (by intro;omega) (by intros;simp [R])
  let M : Advice Bool (Bool × Bool) := ⟨markLast,markLast_length⟩
  have mark : M.IsTimeAdvice (fun n => 3*n) := by
    refine ⟨((RightQuotient.markLastInitializer Bool).composeKSteps (idCA _) 1).map_project
      (·.getD default),fun w => ?_⟩
    apply List.ext_getElem (by simp)
    intro i hi _
    have : i < w.length := by simpa using hi
    rw [List.getElem_map,List.getElem_range,comp_of_map_project,composeKSteps_comp,
      ite_eq_left (by omega),RightQuotient.markLastInitializer_config,idCA.comp_spec]
    change _ = (word_to_config (markLast w) i).getD default
    rw [word_to_config_natcast_eq (by simpa)]
    rfl
  let read := fun a : (Bool × Bool) × Bool => a.1.2 && a.2
  have eq : (M.zip R).map read = answer C := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro i hi _
    have : i < w.length := by simpa using hi
    simp only [Advice.map_apply,Advice.zip_apply,List.getElem_map,List.getElem_zip,
      read,M,R,answer,markLast,List.getElem_mapIdx,List.getElem_range]
    by_cases last : i+1 = w.length
    · unfold D
      rw [composeKSteps_trace,ite_eq_left (by omega),idCA.comp_spec,
        show 3*w.length-1-i-2 = 2*(w.length-1) by omega]
      rfl
    simp [last]
  rw [← eq]
  exact ⟨(mark.zip row).map read⟩

theorem rt (h : (answer C).IsChunked) : C.L ∈ ℒ (CA_rt Bool) := by
  have cl := Advice.rt_closed_implies_weak_rt_closed h.closed_and_menu.1.some
  refine ℒ_CA_rt_iff.mpr ⟨fix_empty (C.accepts []) (CA_L_c (answer C) cl true),?_⟩
  ext w
  rw [fix_empty_spec]
  by_cases e : w = []
  · subst w
    simp
    rfl
  simp only [beq_iff_eq,e,ite_false,decide_eq_true_eq,CA_L_c_spec]
  change (answer C w).getLast? = some true ↔ C.accepts w = true
  rw [List.getLast?_eq_getLast_of_ne_nil (by simpa using e),List.getLast_eq_getElem]
  simp [answer,markLast,Nat.sub_add_cancel (List.length_pos_of_ne_nil e)]

end MenuLanguage.LastBit

open MenuLanguage.LastBit in
theorem collapse_of_spatial_two
    (claim : ∀ A : Advice Bool Bool, A.HasSparseFutures → Nonempty A.IsLtAdvice →
      A.HasPrefixMenu 2 0 → A.IsChunked) : ℒ (CA_rt Bool) = ℒ (CA_lt Bool) := by
  refine Set.Subset.antisymm ca_rt_subset_ca_lt ?_
  rw [← ca_2n_eq_ca_lt]
  rintro _ ⟨C,rfl⟩
  exact rt C (claim _ (sparse C) ⟨Spatial.linear (spatial C).some⟩ (menu C))

theorem unique_images_iff_spatial_two :
    RtBoundedImages 1 ↔
      ∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β),
        A.HasSparseFutures → Nonempty A.IsLtAdvice → A.HasPrefixMenu 2 0 → A.IsChunked := by
  constructor
  · rintro unique α β _ _ A sparse ⟨a⟩ menu
    exact (sparse.chunked_iff unique).mpr
      ⟨a.closed_of_collapse (unique.collapse Nat.zero_lt_one Bool),2,0,menu⟩
  intro claim
  have collapse := collapse_of_spatial_two (claim Bool Bool)
  exact unique_images_of_sparse_two collapse fun α β _ _ A sparse cl =>
    claim α β A sparse ((Advice.rt_closed_iff_lt_of_collapse collapse).mp ⟨cl⟩)

theorem unique_images_iff_sparse_spatial :
    RtBoundedImages 1 ↔
      ∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β), A.HasSparseFutures →
        (A.IsChunked ↔ Nonempty A.IsLtAdvice ∧ ∃ K c, A.HasPrefixMenu K c) := by
  constructor
  · intro unique α β _ _ A sparse
    rw [sparse.chunked_iff unique,Advice.rt_closed_iff_lt_of_collapse
      (unique.collapse Nat.zero_lt_one Bool)]
  exact fun h => unique_images_iff_spatial_two.mpr fun α β _ _ A sparse lt menu =>
    (h α β A sparse).mpr ⟨lt,2,0,menu⟩

theorem listCover_iff_spatial_two :
    RtListCover 1 ↔
      ∀ A : Advice Bool Bool, Nonempty A.IsLtAdvice → A.HasPrefixMenu 2 0 → A.IsChunked := by
  rw [listCover_iff_collapse_and_two]
  constructor
  · rintro ⟨collapse,two⟩ A lt
    exact two A ((Advice.rt_closed_iff_lt_of_collapse collapse).mpr lt).some
  intro claim
  have collapse := collapse_of_spatial_two (fun A _ => claim A)
  exact ⟨collapse,fun A cl => claim A ((Advice.rt_closed_iff_lt_of_collapse collapse).mp ⟨cl⟩)⟩

theorem listCover_iff_spatial_menu :
    RtListCover 1 ↔
      ∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β),
        A.IsChunked ↔ Nonempty A.IsLtAdvice ∧ ∃ K c, A.HasPrefixMenu K c := by
  constructor
  · intro lists α β _ _ A
    rw [Advice.chunked_iff_closed_and_menu_of_listCover lists,
      Advice.rt_closed_iff_lt_of_collapse (lists.images.collapse Nat.zero_lt_one Bool)]
  exact fun h => listCover_iff_spatial_two.mpr fun A lt menu =>
    (h Bool Bool A).mpr ⟨lt,2,0,menu⟩

theorem RtBoundedImages.spatial_of_graph (unique : RtBoundedImages 1)
    {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) :
    Nonempty (A.IsTimeAdvice (fun n => 2*n)) :=
  (Advice.lookups_of_closed (unique.closed_of_graph graph).some).spatial
    (unique.collapse Nat.zero_lt_one Bool)

end CellularAutomata
