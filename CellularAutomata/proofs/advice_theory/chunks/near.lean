import CellularAutomata.proofs.advice_theory.chunks.images
import CellularAutomata.proofs.advice_theory.fractional.collapse

/-!
# Exact forecasts of pieces on short continuations

Split the answer into one bounded piece per input position. The split
itself need not be computable. Plain prefix menus require only bounded
variation of the piece sequence near the end. Spatial forecasts with RT
one-letter edits suffice to recover chunks: guess the final forecast,
expand the whole guess, and check the graph of the *answer*, not the split.
-/

namespace CellularAutomata.Advice

open Fractional MenuLinks

variable {α β X : Type} {A : Advice α β} {B : Advice α X}

def IsExpansionOf (A : Advice α β) (B : Advice α X) : Prop :=
  ∃ f : X → Word β, ∀ w, (B w).flatMap f = A w

theorem HasPrefixMenu.flatMap {K c d : ℕ} (m : B.HasPrefixMenu K c) (f : X → Word β)
    (width : ∀ x, (f x).length ≤ d+1) (run : ∀ w, (B w).flatMap f = A w) :
    A.HasPrefixMenu K (c+d*(c+1)) := by
  classical
  intro p
  obtain ⟨t,size,hit⟩ := m p
  refine ⟨t.image (List.flatMap f),Finset.card_image_le.trans size,fun s => ?_⟩
  obtain ⟨u,mem,⟨v,eq⟩,long⟩ := hit s
  have split : u.flatMap f ++ v.flatMap f = A (p ++ s) := by
    rw [← List.flatMap_append,eq,run]
  refine ⟨_,Finset.mem_image_of_mem _ mem,⟨_,split⟩,?_⟩
  have len := congrArg List.length eq
  have total := congrArg List.length split
  rw [List.length_append,advice_len,List.length_append] at len total
  have tail := Chunks.flatMap_length_le f width v
  have le := Nat.mul_le_mul_left d (show v.length ≤ (c+1)*s.length by rw [Nat.succ_mul];omega)
  rw [Nat.succ_mul] at tail
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem near_prefixMenu [Alphabet X] (h : Near B) : ∃ K c, B.HasPrefixMenu K c := by
  obtain ⟨D,I,inst,V,hit⟩ := near_iff_forecasts.mp h
  refine ⟨Fintype.card I + 1,D,fun p => ?_⟩
  let m := Finset.univ.image fun i => V i p
  refine ⟨insert [] m,(Finset.card_insert_le ..).trans (Nat.succ_le_succ
    (Finset.card_image_le.trans_eq Finset.card_univ)),fun s => ?_⟩
  by_cases short : D*s.length ≤ p.length
  · obtain ⟨i,eq⟩ := hit p s short
    refine ⟨V i p,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ i)),?_,by simp⟩
    rw [eq];exact List.take_prefix ..
  exact ⟨[],Finset.mem_insert_self ..,List.nil_prefix,by simp [Nat.sub_eq_zero_of_le (le_of_not_ge short)]⟩

variable [Alphabet β]

attribute [local instance] pieceAlphabet

/-- The forward direction even has exact forecasts for *all* suffixes.
In the reverse direction one empty forecast pays for all longer suffixes. -/
theorem prefixMenu_iff_near_expansion :
    (∃ K c, A.HasPrefixMenu K c) ↔
      ∃ (X : Type) (_ : Alphabet X) (B : Advice α X), A.IsExpansionOf B ∧ Near B := by
  classical
  constructor
  · rintro ⟨K,c,h⟩
    obtain ⟨V,prev,hit⟩ := h.pieces
    choose slot ok using hit
    let : Inhabited (Index K) := ⟨slot []⟩
    let B : Advice α (Piece β c) := ⟨fun w => V (slot w) w,by simp⟩
    refine ⟨_,inferInstance,B,⟨Subtype.val,ok⟩,near_iff_forecasts.mpr
      ⟨0,_,inferInstance,V,fun p s short => ?_⟩⟩
    clear short
    change ∃ i, V i p = (V (slot (p ++ s)) (p ++ s)).take p.length
    generalize slot (p ++ s) = i
    induction s using List.reverseRecOn generalizing i with
    | nil => exact ⟨i,by simp⟩
    | append_singleton s a ih =>
      obtain ⟨j,old⟩ := prev (p ++ s) a i
      obtain ⟨k,eq⟩ := ih j
      exact ⟨k,by simpa [old,List.take_take] using eq⟩
  rintro ⟨X,inst,B,⟨f,run⟩,h⟩
  obtain ⟨K,c,m⟩ := near_prefixMenu h
  let d := Finset.univ.sup fun x => (f x).length
  exact ⟨K,_,m.flatMap f (fun x => (Finset.le_sup (f := fun y => (f y).length)
    (Finset.mem_univ x)).trans (Nat.le_succ d)) run⟩

variable [Alphabet α]

theorem IsChunked.near_expansion (h : A.IsChunked) :
    ∃ (X : Type) (_ : Alphabet X) (B : Advice α X), A.IsExpansionOf B ∧ HasNearCover B := by
  obtain ⟨X,inst,T,f,run⟩ := h
  exact ⟨X,inst,T.advice,⟨f,run⟩,nearCover_of_finiteStage (finiteStage_iff_rtCuts.mpr
    (.two ⟨T,rfl⟩))⟩

theorem IsExpansionOf.chunked [Alphabet X] (h : A.IsExpansionOf B) (cover : HasNearCover B)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunked := by
  obtain ⟨f,run⟩ := h
  obtain ⟨D,I,inst,V,edits,lt,hit⟩ := nearCover_iff_edits.mp cover
  obtain ⟨U,stage,all⟩ := hit.realize edits lt
  apply restartable_iff_chunked.mp
  refine Chunks.of_guesses graph (fun i w => (U i w).flatMap f) (fun i => ?_) (fun w _ => ?_)
  · obtain ⟨Y,fin,T,g,eq⟩ := restartable_iff_chunked.mp (.old ⟨1,.single (stage i)⟩)
    exact ⟨Y,fin,T,fun y => (g y).flatMap f,fun w => by rw [← List.flatMap_assoc,eq]⟩
  obtain ⟨i,eq⟩ := all w [] (by simp)
  exact ⟨i,by rw [eq,rel_repr_nil,run]⟩

theorem chunked_iff_closed_and_near_expansion :
    A.IsChunked ↔ Nonempty A.rt_closed ∧
      ∃ (X : Type) (_ : Alphabet X) (B : Advice α X), A.IsExpansionOf B ∧ HasNearCover B :=
  ⟨fun h => ⟨h.closed_and_menu.1,h.near_expansion⟩,fun ⟨⟨cl⟩,_,_,_,exp,cover⟩ =>
    exp.chunked cover (A.graph_language_in_ca_rt cl)⟩

end CellularAutomata.Advice
