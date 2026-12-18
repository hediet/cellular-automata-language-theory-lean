import CellularAutomata.proofs.uniform_local.pace.prefix_reader
import CellularAutomata.proofs.uniform_local.pace.selection
import CellularAutomata.proofs.advice_theory.chunks.menu

/-!
# A synchronized bank of opaque readings suffices

One transcript letter per input position, emitting a possibly empty word.
For each nonempty prefix some table on the corresponding raw prefix must
return its exact root. No consistent naming of the correct tables at
different cuts, or test for successful readings, is required.
-/

namespace CellularAutomata.UniformLocal.Pace

open Readers

variable {α β X I : Type}

def Synchronized (A : Advice α β) :=
  ∃ (X : Type) (_ : Alphabet X) (π : X → α) (emit : X → Word β)
    (I : Type) (_ : Alphabet I) (F : I → Table (Option α) (Option X)),
    ∀ w, ∃ v : Word X, v.map π = w ∧ v.flatMap emit = A w ∧
      ∀ k, 0 < k → k ≤ w.length → ∃ i, endpoint (F i) (w.take k) = root (v.take k)

/-- At every cut of a single transcript, allow adaptive lists with bounded
split depth. Neither an exact root nor a name for the correct entry is required. -/
def Surveyed (A : Advice α β) :=
  ∃ (X : Type) (_ : Alphabet X) (π : X → α) (emit : X → Word β)
    (D : Word X → X → Prop), Survey.Bounded π D ∧
    ∀ w, ∃ v : Word X, v.map π = w ∧ v.flatMap emit = A w ∧
      ∀ p a, p ++ [a] <+: v → D p a

theorem predicts [Alphabet I] (π : X → α) (F : I → Table (Option α) (Option X)) :
    Predicts π (fun p a i => endpoint (F i) ((p ++ [a]).map π) = root (p ++ [a])) := by
  intro Y _ f obs
  obtain ⟨D,inst,C,d,ok⟩ := obs
  let g := fun (p : Word α) (a : α) i => d (((F i).compile C).trace ⟬p ++ [a]⟭ p.length)
  refine ⟨g,View.all (fun i => ⟨_,inst,(F i).compile C,d,fun _ _ => rfl⟩),?_⟩
  intro p a i hit
  have value := congrArg (fun t => C.project (Term.eval C t)) hit
  rw [endpoint_eval,eval_root C _ (by simp)] at value
  simp only [List.length_map,List.length_append,List.length_singleton,Nat.add_sub_cancel,
    List.map_append,List.map_singleton] at value
  simpa only [g,List.length_map] using (congrArg d value).trans (ok p a)

variable [Alphabet α] [Alphabet β] {A : Advice α β}

theorem Surveyed.chunked (h : Surveyed A)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunked := by
  obtain ⟨X,fin,π,emit,D,bound,hit⟩ := h
  obtain ⟨P,play⟩ := bound.player emit
  apply Fractional.restartable_iff_chunked.mp
  apply Chunks.of_guesses graph (fun i w => P.val w i) P.guess
  intro w _
  obtain ⟨v,rfl,eq,cover⟩ := hit w
  rw [← eq]
  exact play v cover

omit [Alphabet β] in
theorem Synchronized.surveyed (h : Synchronized A) : Surveyed A := by
  obtain ⟨X,fin,π,emit,I,inst,F,hit⟩ := h
  refine ⟨X,fin,π,emit,_,(predicts π F).bounded,fun w => ?_⟩
  obtain ⟨v,rfl,eq,cover⟩ := hit w
  refine ⟨v,rfl,eq,?_⟩
  intro p a sub
  have bound := sub.length_le
  obtain ⟨i,found⟩ := cover (p ++ [a]).length (by simp) (by rwa [List.length_map])
  rw [← List.map_take,← List.prefix_iff_eq_take.mp sub] at found
  exact ⟨i,found⟩

theorem Synchronized.chunked (h : Synchronized A)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunked :=
  h.surveyed.chunked graph

theorem synchronized_of_chunked (h : A.IsChunked) : Synchronized A := by
  obtain ⟨X,inst,T,f,run⟩ := h
  have two : Advice.HasPacketStages 0 T.advice := .twoStage ⟨T,rfl⟩
  have keep := two.retainLift id
  rw [show T.advice.lift id = T.advice from advice_eq_iff (by simp [Advice.lift])] at keep
  obtain ⟨I,fin,F,ready⟩ := Mesh.prepare T.advice.retainInput
    ((Advice.hasPacketStages_zero_iff _).mp keep)
  refine ⟨α × X,inferInstance,Prod.fst,fun x => f x.2,I,fin,F,fun w =>
    ⟨T.advice.retainInput w,Advice.retainInput_fst ..,?_,?_⟩⟩
  · rw [← List.flatMap_map Prod.snd f,Advice.retainInput_snd,run]
  intro k pos le
  obtain ⟨i,ok⟩ := ready w k pos le
  refine ⟨i,Probe.identify fun C => ?_⟩
  rw [endpoint_eval,eval_root C _ (List.ne_nil_of_length_pos (by simp;omega)),
    List.length_take,List.length_take,advice_len,min_eq_left le]
  exact ok C

theorem chunked_iff_synchronized :
    A.IsChunked ↔ A.graph_language ∈ ℒ (CA_rt (α × β)) ∧ Synchronized A :=
  ⟨fun h => ⟨A.graph_language_in_ca_rt h.closed_and_menu.1.some,synchronized_of_chunked h⟩,
    fun ⟨g,h⟩ => h.chunked g⟩

theorem chunked_iff_surveyed :
    A.IsChunked ↔ A.graph_language ∈ ℒ (CA_rt (α × β)) ∧ Surveyed A :=
  ⟨fun h => (chunked_iff_synchronized.mp h).imp_right Synchronized.surveyed,
    fun ⟨g,h⟩ => h.chunked g⟩

end CellularAutomata.UniformLocal.Pace
