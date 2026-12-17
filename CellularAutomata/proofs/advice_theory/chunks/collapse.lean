import CellularAutomata.proofs.advice_theory.chunks.endpoint
import CellularAutomata.proofs.advice_theory.local_horizon.fusion.composition

/-!
# One packet layer suffices

Fuse consecutive packet readouts, including a following ordinary trace.
To absorb a backward scan, serialize first. At each chunk we need only
its label and the state of the scan just to its right. This also works
when arbitrarily many consecutive chunks are empty.
-/

namespace CellularAutomata
namespace Chunks

open FiniteStateTransducer

variable {X β Γ : Type} [Alphabet X] (emit : X → Word β) (M : FiniteStateTransducer β Γ)

def across : FiniteStateTransducer X (X × M.Q) where
  Q := M.Q × (X × M.Q)
  q0 := (M.q0,default)
  δ s x := (M.scanr_reduce_q s.1 (emit x),x,s.1)
  f := Prod.snd

private theorem state (v : Word X) :
    ((across emit M).scanr_reduce v).1 = M.scanr_reduce (v.flatMap emit) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [scanr_reduce_cons,List.flatMap_cons]
    change M.scanr_reduce_q ((across emit M).scanr_reduce v).1 (emit x) = _
    rw [ih]
    induction emit x with
    | nil => rfl
    | cons a u step => exact congrArg (M.δ · a) step

theorem across_spec (v : Word X) :
    ((across emit M).scanr v).flatMap (fun x => M.scanr_q x.2 (emit x.1)) =
      M.scanr (v.flatMap emit) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [scanr_cons,List.flatMap_cons,ih,List.flatMap_cons]
    conv_rhs => rw [scanr,scanr_q_append]
    exact congrArg (fun q => M.scanr_q q (emit x) ++ M.scanr (v.flatMap emit)) (state emit M v)

end Chunks

namespace Advice

variable {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ] {A : Advice α β}

theorem PreparedPacket.fuse (h : A.PreparedPacket) {B : Advice β Γ}
    {domain : Word β → Prop} (step : B.IsPacketReadoutOn domain)
    (valid : ∀ w, domain (A w)) : (A.compose B).PreparedPacket := by
  obtain ⟨X,inst,T,D,first,rfl⟩ := h
  refine ⟨X,inst,T,D.compose B,first.compose step ?_,rfl⟩
  rintro _ ⟨w,rfl⟩
  exact valid w

theorem IsChunked.scan (h : A.IsChunked) (M : FiniteStateTransducer β Γ) :
    (A.compose M.advice).IsChunked := by
  obtain ⟨X,inst,T,f,run⟩ := h
  let U : TwoStageAdvice α (X × M.Q) :=
    ⟨_,T.C,FiniteStateTransducer.comp (Chunks.across f M) T.M⟩
  refine ⟨_,_,U,fun x => M.scanr_q x.2 (f x.1),?_⟩
  intro w
  change ((FiniteStateTransducer.comp _ T.M).scanr (T.C.trace_rt w)).flatMap _ = M.scanr (A w)
  rw [FiniteStateTransducer.compose_spec2,Function.comp_apply,Chunks.across_spec,← run]
  rfl

theorem PreparedPacket.post (h : A.PreparedPacket) (T : TwoStageAdvice β Γ) :
    (A.compose T.advice).IsChunked :=
  (h.fuse (LocalHorizon.cart_isGlobalPacketReadout T.C) (fun _ => trivial)).chunked.scan T.M

theorem HasPacketStages.chunked {k : ℕ} (h : HasPacketStages k A) : A.IsChunked := by
  induction h with
  | twoStage t =>
    refine ⟨_,_,t.witness,fun x => [x],?_⟩
    intro w
    rw [List.flatMap_singleton',t.spec]
  | packet _ m c after ih =>
    exact (ih.prepared.fuse (B := c.readout) ⟨m,c,fun _ _ => rfl⟩
      (fun w => ⟨w,rfl⟩)).post after

theorem finiteStage_iff_chunked : A.IsFiniteStage ↔ A.IsChunked :=
  ⟨fun h => h.choose_spec.chunked,fun h => ⟨1,h.prepared.one⟩⟩

theorem finiteStage_iff_threeStage : A.IsFiniteStage ↔ A.IsThreeStage :=
  ⟨fun h => (isThreeStage_iff_hasPacketStages_one A).mpr h.choose_spec.chunked.prepared.one,
    IsThreeStage.isFiniteStage⟩

theorem packetStageAdvices_collapse {k : ℕ} (pos : 0 < k) :
    packetStageAdvices α β k = threeStageAdvices α β := by
  apply Set.Subset.antisymm
  · rintro B ⟨l,_,s⟩
    exact finiteStage_iff_threeStage.mp ⟨l,s⟩
  · rw [← packetStageAdvices_one]
    exact packetStageAdvices_mono pos

end Advice

namespace Fractional

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}

/-- A single real-time trace and a right-to-left finite machine emitting
bounded words, whose concatenation has the original length. -/
theorem restartable_iff_chunked : WithRestarts A ↔ A.IsChunked :=
  restartable_iff_packetStages.trans Advice.finiteStage_iff_chunked

theorem restartable_iff_prepared : WithRestarts A ↔ A.PreparedPacket :=
  restartable_iff_chunked.trans ⟨Advice.IsChunked.prepared,Advice.PreparedPacket.chunked⟩

theorem restartable_eq_threeStage :
    restartableAdvices α Γ = Advice.threeStageAdvices α Γ :=
  Set.ext fun _ => restartable_iff_packetStages.trans Advice.finiteStage_iff_threeStage

end Fractional
end CellularAutomata
