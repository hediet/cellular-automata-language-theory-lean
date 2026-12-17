import CellularAutomata.proofs.uniform_local.centered.packet
import CellularAutomata.proofs.uniform_local.centered.extract

/-!
# Restartability is exactly centered compilation

One plain Boolean test suffices in the converse direction. In the forward
direction the same table works for every output alphabet, and we can do
this separately on any retained alphabet lift. All endpoint deadlines
are the original ones.
-/

namespace CellularAutomata

open UniformLocal CellAutomaton

variable {α Γ Δ : Type} [Alphabet α] [Alphabet Γ] [Alphabet Δ]
    {A : Advice α Γ} {domain : Word α → Prop}

namespace Advice

def HasCenteredCompilerOn (A : Advice α Γ) (domain : Word α → Prop) : Prop :=
  ∃ T : Table (Option α) (Option Γ), T.Centered ∧
    ∀ (β : Type) [Alphabet β], PreservesRtEndpointOn A domain (T.compile (β := β))

def HasCenteredCompiler (A : Advice α Γ) := A.HasCenteredCompilerOn (fun _ => True)

omit [Alphabet Γ] in
theorem HasCenteredCompilerOn.rule (h : A.HasCenteredCompilerOn domain)
    (β : Type) [Alphabet β] :
    ∃ r : LocalRule (Option α) (Option Γ) β,
      PreservesRtEndpointOn A domain r.compile := by
  obtain ⟨T,_,ok⟩ := h
  refine ⟨T.rule β,?_⟩
  intro C w valid ne
  rw [← (T.rule_hom C).some.trace_eq]
  exact ok β C w valid ne

omit [Alphabet α] [Alphabet Γ] [Alphabet Δ] in
theorem HasCenteredCompilerOn.comp {B : Advice Γ Δ} {valid : Word Γ → Prop}
    (h : A.HasCenteredCompilerOn domain) (g : B.HasCenteredCompilerOn valid)
    (step : ∀ w, domain w → valid (A w)) :
    (A.compose B).HasCenteredCompilerOn domain := by
  obtain ⟨T,ct,first⟩ := h
  obtain ⟨U,cu,next⟩ := g
  refine ⟨T.comp U,ct.comp cu,?_⟩
  intro β _ C w hw ne
  rw [← (Table.comp_hom U C T).some.trace_eq]
  exact (first β).comp (next β) step C w hw ne

theorem IsPacketReadoutOn.centered (h : A.IsPacketReadoutOn domain) :
    A.HasCenteredCompilerOn domain := by
  obtain ⟨q,κ,⟨P⟩⟩ := LocalHorizon.Fusion.exists_normalized h
  let _ : NeZero q := ⟨by have := P.width_ge_two;omega⟩
  let number := Fintype.equivFin (Packet.Slot q)
  let source := LocalHorizon.Fusion.Initialization.C P.toPacketProducer
  exact ⟨_,(Packet.centered number source κ 4 A).speed (κ+q),
    fun _ _ => Packet.table_endpoint number κ A P.toPacketProducer⟩

theorem IsTwoStageAdvice.centered (h : A.IsTwoStageAdvice) : A.HasCenteredCompiler := by
  obtain ⟨T,rfl⟩ := h
  let number := Fintype.equivFin T.M.Q
  have scan : T.M.advice.HasCenteredCompiler := ⟨_,Scan.centered T.M number,
    fun _ _ => Scan.table_endpoint T.M number⟩
  exact (LocalHorizon.cart_isGlobalPacketReadout T.C).centered.comp scan (fun _ _ => trivial)

theorem PreparedPacket.centered (h : A.PreparedPacket) : A.HasCenteredCompiler := by
  obtain ⟨X,inst,T,B,read,rfl⟩ := h
  have first : T.advice.IsTwoStageAdvice := ⟨T,rfl⟩
  exact HasCenteredCompilerOn.comp first.centered read.centered (fun w _ => ⟨w,rfl⟩)

end Advice

namespace Fractional

theorem restartable_iff_centered : WithRestarts A ↔ A.HasCenteredCompiler := by
  refine ⟨fun h => (restartable_iff_prepared.mp h).centered,?_⟩
  rintro ⟨T,center,ok⟩
  exact restartable_iff_chunked.mpr (center.chunked (ok Bool))

theorem restartable_iff_centered_bool :
    WithRestarts A ↔ ∃ T : Table (Option α) (Option Γ), T.Centered ∧
      PreservesRtEndpointOn A (fun _ => True) (T.compile (β := Bool)) := by
  constructor
  · intro h
    obtain ⟨T,center,ok⟩ := restartable_iff_centered.mp h
    exact ⟨T,center,ok Bool⟩
  · rintro ⟨T,center,ok⟩
    exact restartable_iff_chunked.mpr (center.chunked ok)

theorem WithRestarts.centered_lift (h : WithRestarts A) (π : Δ → α) :
    (A.lift π).retainInput.HasCenteredCompiler :=
  restartable_iff_centered.mp (((restartable_iff_packetStages.mp h).choose_spec.retainLift π).restartable)

end Fractional
end CellularAutomata
