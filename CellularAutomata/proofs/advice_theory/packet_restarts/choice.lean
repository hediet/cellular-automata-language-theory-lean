import CellularAutomata.proofs.advice_theory.packet_restarts.equivalence
import CellularAutomata.proofs.advice_theory.broadcast_language_classification

/-!
# Finite lists of candidate outputs

There is no need to compute a selector when constructing a finite list
of pipelines. If the graph is real-time recognizable, each candidate
can test itself and broadcast the result at packet cost zero.
-/

namespace CellularAutomata.Advice

variable {α β ι : Type} [Alphabet α] [Alphabet β] {A : Advice α β}

private theorem matches_candidate (graph : A.graph_language ∈ ℒ (CA_rt (α × β)))
    {B : Advice α β} {k : ℕ} (b : HasPacketStages k B) :
    {w | B w = A w} ∈ ℒ (CA_rt α) := by
  obtain ⟨C,spec⟩ := ℒ_CA_rt_iff.mp graph
  let eliminate := b.simulatable.toNatural.weak_rt_closed
  refine ℒ_CA_rt_iff.mpr ⟨eliminate.map C,?_⟩
  rw [eliminate.spec]
  ext w
  change w ⨂ B w ∈ C.L ↔ _
  rw [spec,A.zip_mem_graph_language_iff w _ (advice_len ..)]
  rfl

open Classical in
theorem stages_of_cover [Fintype ι] (graph : A.graph_language ∈ ℒ (CA_rt (α × β)))
    (B : ι → Advice α β) (k : ι → ℕ) (stages : ∀ i, HasPacketStages (k i) (B i))
    (cover : ∀ w, w ≠ [] → ∃ i, B i w = A w) :
    HasPacketStages (∑ i, k i) A := by
  have partialCover (s : Finset ι) :
      ∃ C : Advice α β, HasPacketStages (∑ i ∈ s, k i) C ∧
        ∀ w, (∃ i ∈ s, B i w = A w) → C w = A w := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      let blank : TwoStageAdvice α β :=
        (ca_to_two_stage (ca_trace_id_word β)).liftAdvice (fun _ => default)
      exact ⟨blank.advice,.twoStage ⟨_,rfl⟩,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨C,hC,matchC⟩ := ih
      let test := broadcastLanguage {w | B i w = A w}
      have ht : HasPacketStages 0 test :=
        .twoStage (broadcastLanguage_two_stage_of_language_rt _ (matches_candidate graph (stages i)))
      let choose := fun p : (Bool × β) × β => if p.1.1 then p.1.2 else p.2
      rw [Finset.sum_insert hi,← Nat.zero_add (k i)]
      refine ⟨_,((ht.zip (stages i)).zip hC).map choose,?_⟩
      rintro w ⟨j,hj,same⟩
      apply List.ext_getElem (by simp)
      intro t _ _
      by_cases hit : B i w = A w
      · simp [choose,test,broadcastLanguage,show w ∈ ({w | B i w = A w} : Language α) from hit,hit]
      · have rest := matchC w ⟨j,(Finset.mem_insert.mp hj).resolve_left
          (by rintro rfl;contradiction),same⟩
        simp [choose,test,broadcastLanguage,show w ∉ ({w | B i w = A w} : Language α) from hit,rest]
  obtain ⟨C,hC,matchC⟩ := partialCover Finset.univ
  have eq : C = A := by
    apply advice_eq_iff
    funext w
    by_cases h : w = []
    · subst w;simp
    obtain ⟨i,hi⟩ := cover w h
    exact matchC w ⟨i,Finset.mem_univ _,hi⟩
  exact eq ▸ hC

theorem twoStage_of_cover [Fintype ι] (graph : A.graph_language ∈ ℒ (CA_rt (α × β)))
    (B : ι → Advice α β) (stages : ∀ i, Nonempty (B i).IsTwoStageAdvice)
    (cover : ∀ w, w ≠ [] → ∃ i, B i w = A w) : Nonempty A.IsTwoStageAdvice := by
  rw [← hasPacketStages_zero_iff]
  simpa using stages_of_cover graph B (fun _ => 0)
    (fun i => .twoStage (stages i).some) cover

end CellularAutomata.Advice

namespace CellularAutomata.Fractional

theorem restartable_of_cover {α β ι : Type} [Alphabet α] [Alphabet β] [Fintype ι]
    {A : Advice α β} (graph : A.graph_language ∈ ℒ (CA_rt (α × β)))
    (B : ι → Advice α β) (programs : ∀ i, WithRestarts (B i))
    (cover : ∀ w, w ≠ [] → ∃ i, B i w = A w) : WithRestarts A := by
  choose k s using fun i => restartable_iff_packetStages.mp (programs i)
  exact (Advice.stages_of_cover graph B k s cover).restartable

end CellularAutomata.Fractional
