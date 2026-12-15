import CellularAutomata.proofs.uniform_local.packets
import CellularAutomata.proofs.uniform_local.examples
import CellularAutomata.proofs.advice_theory.three_stage
import CellularAutomata.proofs.advice_theory.bounded_anticipation.characterization
import CellularAutomata.proofs.advice_theory.fractional.classes

/-!
# The constructive pipelines have opaque-state programs

Normalize *after* lifting the finite producer, so its raw track carries
all the consumer's input labels. The contract remains restricted to the
prepared words on which it was proved, including for nested packet layers.
-/

namespace CellularAutomata

open LocalHorizon UniformLocal

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}
  {valid domain : Word α → Prop} {k : ℕ}

theorem Advice.IsPacketReadoutOn.simulatable_of_eventual (h : A.IsPacketReadoutOn valid)
    (N : ℕ) (eventual : ∀ w, domain w → N ≤ w.length → valid w) :
    A.IsUniformlyLocallySimulatableOn domain := by
  obtain ⟨machine, contract, spec⟩ := h
  intro σ _ π output _
  let horizon := LocalHorizon.lift contract.horizon π
  let data := machine.data.map_embed (Option.map π)
  let producer := Normalize.producer contract.startup horizon data
    (admissible_lift contract.horizon π contract.admissible)
  apply producer.endpoint_of_eventual (A.lift π).retainInput _ N _ output
  intro w hw hn
  have ok := eventual (w.map π) hw (by simpa using hn)
  refine ⟨ok, ?_⟩
  show (readout machine.width horizon data).annotate w = (A.lift π).annotate w
  rw [readout_lift]
  change w ⨂ contract.readout (w.map π) = w ⨂ A (w.map π)
  rw [spec _ ok]

theorem Advice.IsPacketReadoutOn.simulatable (h : A.IsPacketReadoutOn domain) :
    A.IsUniformlyLocallySimulatableOn domain :=
  h.simulatable_of_eventual 0 (fun _ hw _ => hw)

theorem PacketReadoutMachine.RTContractOn.simulatable
    {machine : PacketReadoutMachine α Γ} (contract : machine.RTContractOn domain) :
    contract.readout.IsUniformlyLocallySimulatableOn domain :=
  Advice.IsPacketReadoutOn.simulatable ⟨machine, contract, fun _ _ => rfl⟩

theorem Advice.IsGlobalPacketReadout.simulatable (h : A.IsGlobalPacketReadout) :
    A.IsUniformlyLocallySimulatable :=
  Advice.IsPacketReadoutOn.simulatable h

/-- On bounded-anticipation advice semantic elimination really does imply
uniform compilation, even from weak closure on the base alphabet alone. -/
theorem Advice.BoundedAnticipation.weak_iff_uniform (h : A.BoundedAnticipation) :
    Nonempty A.weak_rt_closed ↔ A.IsUniformlyLocallySimulatable := by
  constructor
  · rintro ⟨closed⟩
    exact (Advice.isGlobalPacketReadout_of_boundedAnticipation h closed).simulatable
  · intro uniform
    exact ⟨Advice.rt_closed_implies_weak_rt_closed uniform.toRtClosed⟩

theorem CArtTransducer.simulatable (C : CArtTransducer α Γ) :
    C.advice.IsUniformlyLocallySimulatable :=
  (cart_isGlobalPacketReadout C).simulatable

theorem TwoStageAdvice.simulatable (T : TwoStageAdvice α Γ) :
    T.advice.IsUniformlyLocallySimulatable := by
  rw [show T.advice = T.C.advice.compose T.M.advice from rfl]
  exact T.C.simulatable.comp (scan_simulatable T.M)

theorem Advice.IsTwoStageAdvice.simulatable (h : A.IsTwoStageAdvice) :
    A.IsUniformlyLocallySimulatable :=
  h.spec ▸ h.witness.simulatable

theorem Advice.HasPacketStages.simulatable (h : Advice.HasPacketStages k A) :
    A.IsUniformlyLocallySimulatable := by
  induction h with
  | twoStage presentation => exact presentation.simulatable
  | packet _ _ contract after ih =>
    exact (ih.compOn contract.simulatable fun w => ⟨w, rfl⟩).comp after.simulatable

theorem Advice.finiteStage_subset_uniform :
    Advice.finiteStageAdvices α Γ ⊆ Advice.uniformlyLocallySimulatableAdvices α Γ := by
  rintro _ ⟨_, stages⟩
  exact stages.simulatable

theorem Advice.uniform_subset_rtClosed :
    Advice.uniformlyLocallySimulatableAdvices α Γ ⊆ Advice.rtClosedAdvices α Γ :=
  fun _ h => ⟨Advice.IsUniformlyLocallySimulatable.toRtClosed h⟩

theorem Advice.IsUniformlyLocallySimulatable.retainInput
    (h : A.IsUniformlyLocallySimulatable) : A.retainInput.IsUniformlyLocallySimulatable := by
  have identity : (Advice.identity α).IsUniformlyLocallySimulatable := by
    simpa [Advice.identity] using! letterwise_simulatable (id : α → α)
  exact identity.zip h

namespace Fractional

variable {band : Band} {s : Selector band}

/-- A bent producer is a promised-domain packet machine on sufficiently
long marked words. The readout forgets the preparation marker. -/
theorem Bent.eventualReadout (e : Bent s A) :
    ∃ N, (A.lift (Prod.fst : α × Bool → α)).IsPacketReadoutOn
      (fun v => v ∈ Set.range (endpoint s.lengths α).retainInput ∧ N ≤ v.length) := by
  obtain ⟨start, inBand⟩ := s.inBand
  let N := max (max start e.cutoff) (band.den*e.d*e.q)
  let marked := (endpoint s.lengths α).retainInput
  let desired := A.lift (Prod.fst : α × Bool → α)
  let valid := fun v => v ∈ Set.range marked ∧ N ≤ v.length
  suffices existsProducer : Nonempty (PacketProducer e.q e.κ valid desired) by
    obtain ⟨producer⟩ := existsProducer
    exact ⟨N, _, PacketReadoutMachine.contractOfProducer producer e.startup,
      PacketReadoutMachine.producer_readout_eq producer e.startup⟩
  have positive : 0 < e.κ := by have := e.width; have := e.startup; omega
  refine ⟨PacketProducer.of_exists e.source e.width positive ?_⟩
  rintro _ ⟨⟨w, rfl⟩, hn⟩ hne
  rw [advice_len] at hn
  unfold N at hn
  have nonempty : w ≠ [] := by
    have len := List.length_pos_of_ne_nil hne
    rw [advice_len] at len
    exact List.ne_nil_of_length_pos len
  obtain ⟨release, window, events⟩ := e.packets w (by omega) nonempty
  refine ⟨release, fun p => (window p).1, ?_, ?_⟩
  · rw [advice_len]
    intro p hp
    have budget := band.packet_budget e.width e.slack
      (inBand w.length (by omega)).2.le (by omega)
    exact (window p).2.trans (Nat.add_le_add_left
      (max_le (Nat.mul_le_mul_left _ hp) budget) _)
  · intro t p
    have eq : desired (marked w) = A w := congrArg A.f (Advice.retainInput_fst _ _)
    rw [eq]
    exact events t p

theorem Bent.simulatable_of_marker (e : Bent s A)
    (marker : (endpoint s.lengths α).IsUniformlyLocallySimulatable) :
    A.IsUniformlyLocallySimulatable := by
  obtain ⟨N, readout⟩ := e.eventualReadout
  let prepared := (endpoint s.lengths α).retainInput
  have packet : (A.lift (Prod.fst : α × Bool → α)).IsUniformlyLocallySimulatableOn
      (· ∈ Set.range prepared) := readout.simulatable_of_eventual N fun _ h hn => ⟨h, hn⟩
  have eq : prepared.compose (A.lift Prod.fst) = A := by
    apply advice_eq_iff
    funext w
    exact congrArg A.f (Advice.retainInput_fst _ _)
  rw [← eq]
  exact marker.retainInput.compOn packet (fun w => ⟨w, rfl⟩)

theorem Bent.simulatable (e : Bent band.selector A) :
    A.IsUniformlyLocallySimulatable :=
  e.simulatable_of_marker (band.grid.markerTwoStage α).simulatable

theorem SingleStageAt.simulatable (h : SingleStageAt band A) :
    A.IsUniformlyLocallySimulatable := by
  cases h with
  | scan producer M => exact producer.simulatable.comp (scan_simulatable M)

theorem Stages.simulatable (h : Stages k A) : A.IsUniformlyLocallySimulatable := by
  induction h with
  | single layer => exact layer.simulatable
  | comp _ _ first next => exact first.comp next
  | zip _ _ left right => exact left.zip right

theorem finiteStage_subset_uniform :
    finiteStageAdvices α Γ ⊆ Advice.uniformlyLocallySimulatableAdvices α Γ := by
  rintro _ ⟨_, stages⟩
  exact stages.simulatable

end Fractional
end CellularAutomata
