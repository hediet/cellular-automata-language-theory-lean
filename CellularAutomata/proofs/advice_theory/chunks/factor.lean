import CellularAutomata.proofs.advice_theory.chunks.folded_copy

/-!
# Factoring the plain prefix-menu question

The spatial part alone, on binary words with two zero-slack predictions,
is equivalent to the general question whether strong RT closure implies
spatial LT. The remaining part asks for chunks given a spatial producer.
-/

namespace CellularAutomata

open CellAutomaton Chunks Chunks.PackedCopy PairCoding Separation.Blocks

variable {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}

namespace PairCoding

theorem grouped_lt (a : A.IsLtAdvice) : Nonempty (grouped A).IsLtAdvice := by
  let C := MarkedPrefix.LT.StableTransform.C a
  let read := fun x : Option β × Option β => (x.1.getD default,x.2.getD default)
  refine ⟨Spatial.linear (d := a.c) ⟨(sample C 0 1).map_project read,fun w => ?_⟩⟩
  apply List.ext_getElem (by simp)
  intro i hi _
  have ready : C.comp (expand w) (2*(a.c*w.length)) = word_to_config (A (expand w)) :=
    Spatial.ready a _ _ (by rw [length,mul_left_comm])
  rw [List.getElem_map,List.getElem_range,comp_of_map_project,space,ready,← expand_grouped,
    (pair _ _).1,(pair _ _).2,word_to_config_natcast_eq hi]
  rfl

theorem lt_of_stagger {B : Advice (α × α) β} (h : Nonempty (stagger B).IsLtAdvice) :
    Nonempty B.IsLtAdvice := by
  obtain ⟨a⟩ := grouped_lt h.some
  rw [← grouped_stagger B]
  exact ⟨⟨a.c,a.witness.map Prod.snd⟩⟩

end PairCoding

namespace Advice

/-- Synchronize all the letter tests at the largest stable clock. -/
theorem lt_of_tests
    (h : ∀ y, Nonempty (A.map (fun x => decide (x = y))).IsLtAdvice) :
    Nonempty A.IsLtAdvice := by
  let code := fun x y : β => decide (x = y)
  have inj : Function.Injective code := by
    intro x y eq
    simpa [code] using congrFun eq y
  let a := fun y => (h y).some
  let d := Finset.univ.sup fun y => (a y).c
  let runs := fun y => Spatial.snapshot (d := d) (a y)
    (Finset.le_sup (f := fun y => (a y).c) (Finset.mem_univ y))
  let C := ProdCA fun y => (runs y).C
  refine ⟨Spatial.linear (d := d) ⟨C.map_project (Function.invFun code),fun w => ?_⟩⟩
  apply List.ext_getElem (by simp)
  intro i hi _
  have row : C.comp w (d*w.length) i = code (A w)[i] := by
    unfold C
    rw [ProdCA.comp]
    funext y
    have eq := congrArg (fun v => v[i]?) ((runs y).spec w)
    have inside : i < w.length := by simpa using hi
    simpa [code,List.getElem?_eq_getElem,inside] using eq.symm
  rw [List.getElem_map,List.getElem_range,comp_of_map_project,row,
    Function.leftInverse_invFun inj]

theorem rt_closed_implies_lt_iff_binary_two :
    (∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β),
      A.rt_closed → Nonempty A.IsLtAdvice) ↔
    (∀ B : Advice Bool Bool, B.rt_closed → B.HasPrefixMenu 2 0 → Nonempty B.IsLtAdvice) := by
  refine ⟨fun all B cl _ => all _ _ B cl,fun bits α β _ _ A cl => ?_⟩
  apply folded_lt_iff_lt.mp
  refine lt_of_tests fun y => ?_
  let test := fun x => decide (x = y)
  exact zero_slack_transfer (fun _ _ B => Nonempty B.IsLtAdvice)
    (fun e h => ⟨h.some.lift e⟩) lt_of_stagger bits _
    (rt_closed_compose_rt_closed _ _ (folded_closed cl).some
      (UniformLocal.letterwise_simulatable test).toRtClosed) ((folded_menu A).map test)

theorem chunked_menu_iff_spatial_and_recovery :
    (∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β),
      A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c) ↔
    (∀ B : Advice Bool Bool, B.rt_closed → B.HasPrefixMenu 2 0 → Nonempty B.IsLtAdvice) ∧
    (∀ B : Advice Bool Bool, B.rt_closed → Nonempty B.IsLtAdvice →
      ∀ K c, B.HasPrefixMenu K c → B.IsChunked) := by
  rw [chunked_menu_iff_binary]
  exact ⟨fun h => ⟨fun B cl m => (h B cl 2 0 m).lt,fun B cl _ => h B cl⟩,
    fun ⟨spatial,recover⟩ B cl =>
      recover B cl (rt_closed_implies_lt_iff_binary_two.mpr spatial _ _ B cl)⟩

end Advice
end CellularAutomata
