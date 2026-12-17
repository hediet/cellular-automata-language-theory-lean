import CellularAutomata.proofs.advice_theory.packet_restarts.decode

/-!
# Restartable advice is exactly finite packet advice

For the converse to the field decoder, pass extra input tracks through
each normalized packet layer. Sequential and parallel composition then
cost at most the sum of the depths, without assuming that two packet
layers can be fused.
-/

namespace CellularAutomata

open LocalHorizon

namespace Advice

variable {α β Γ σ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ] [Alphabet σ]
    {k l : ℕ} {A : Advice α β}

private def raw (α : Type) [Alphabet α] : (identity α).IsTwoStageAdvice :=
  let h : (identity α).is_cart_advice :=
    ⟨ca_trace_id_word α,advice_eq_iff ca_trace_id_scan_temporal⟩
  h.is_two_stage

private def point (g : α → β) : (⟨List.map g,by simp⟩ : Advice α β).IsTwoStageAdvice := by
  refine ⟨(raw β).witness.liftAdvice g,?_⟩
  rw [TwoStageAdvice.liftAdvice_advice,(raw β).spec]
  rfl

private def paired {B : Advice α Γ} (x : A.IsTwoStageAdvice) (y : B.IsTwoStageAdvice) :
    (A.zip B).IsTwoStageAdvice := by
  refine ⟨zip_two_stage x.witness y.witness,advice_eq_iff (funext fun w => ?_)⟩
  rw [zip_spec,x.spec,y.spec];rfl

private def lifted (x : A.IsTwoStageAdvice) (π : σ → α) :
    (A.lift π).IsTwoStageAdvice :=
  ⟨x.witness.liftAdvice π,by rw [TwoStageAdvice.liftAdvice_advice,x.spec]⟩

theorem HasPacketStages.post {B : Advice β Γ} (h : HasPacketStages k A)
    (t : B.IsTwoStageAdvice) : HasPacketStages k (A.compose B) := by
  obtain ⟨T,rfl⟩ := t
  have eq {δ : Type} [Alphabet δ] (U : TwoStageAdvice δ β) :
      U.advice.compose T.advice = (compose_two_stage T U).advice :=
    advice_eq_iff (compose_two_stage_spec U T).symm
  cases h with
  | twoStage p =>
    rw [← p.spec,eq]
    exact .twoStage ⟨_,rfl⟩
  | @packet _ _ _ _ _ _ _ _ before previous m c after =>
    change HasPacketStages _ ((before.compose c.readout).compose (after.advice.compose T.advice))
    rw [eq]
    exact .packet previous m c _

theorem HasPacketStages.map (h : HasPacketStages k A) (f : β → Γ) :
    HasPacketStages k (A.map f) := h.post (point f)

theorem HasPacketStages.advance {B : Advice β Γ} (h : HasPacketStages k A)
    (data : B.IsPacketReadoutOn (· ∈ Set.range A)) :
    HasPacketStages (k+1) (A.compose B) := by
  obtain ⟨m,c,eq⟩ := data
  have same : ((A.compose c.readout).compose (raw Γ).witness.advice) = A.compose B := by
    rw [(raw Γ).spec]
    exact advice_eq_iff (funext fun w => eq _ ⟨w,rfl⟩)
  rw [← same]
  exact .packet h m c _

theorem HasPacketStages.comp {B : Advice β Γ} (h : HasPacketStages k A)
    (next : HasPacketStages l B) : HasPacketStages (k+l) (A.compose B) := by
  induction next generalizing α k with
  | twoStage p => exact h.post p
  | @packet δ ε Γ _ _ _ _ l before _ m c after ih =>
    have step : c.readout.IsPacketReadoutOn (· ∈ Set.range (A.compose before)) :=
      ⟨m,c.restrict _ (by rintro _ ⟨w,rfl⟩;exact ⟨A w,rfl⟩),fun _ _ => rfl⟩
    exact ((ih h).advance step).post ⟨after,rfl⟩

omit [Alphabet β] in
private theorem carry {m : PacketReadoutMachine β Γ} {domain : Word β → Prop}
    (c : m.RTContractOn domain) (π : σ → β) :
    (c.readout.lift π).retainInput.IsPacketReadoutOn (fun w => domain (w.map π)) := by
  let data := m.data.map_embed (Option.map π)
  let P := Normalize.producer c.startup (LocalHorizon.lift c.horizon π) data
    (admissible_lift c.horizon π c.admissible)
  refine ⟨_,PacketReadoutMachine.contractOfProducer P c.startup_ge_width,?_⟩
  intro w hw
  rw [PacketReadoutMachine.producer_readout_eq P c.startup_ge_width w hw]
  change (readout m.width (LocalHorizon.lift c.horizon π) data).annotate w = _
  rw [readout_lift]
  rfl

omit [Alphabet α] in
private theorem retain_comp (x : Advice α β) (y : Advice β Γ) (π : σ → α)
    (h : HasPacketStages k ((x.lift π).retainInput.compose (y.lift Prod.snd).retainInput)) :
    HasPacketStages k ((x.compose y).lift π).retainInput := by
  have eq : ((x.lift π).retainInput.compose (y.lift Prod.snd).retainInput).map
      (fun pair => (pair.1.1,pair.2)) = ((x.compose y).lift π).retainInput :=
    advice_eq_iff (funext (retainInput_comp_map x y π))
  rw [← eq]
  exact h.map _

/-- Retain the entire lifted word, not just the projection seen by the program. -/
theorem HasPacketStages.retainLift (h : HasPacketStages k A) (π : σ → α) :
    HasPacketStages k (A.lift π).retainInput := by
  induction h with
  | twoStage t => exact .twoStage (paired (raw σ) (lifted t π))
  | @packet β δ Γ _ _ _ _ k before _ m c after ih =>
    let prep := (before.lift π).retainInput
    let middle := (c.readout.lift (Prod.snd : σ × β → β)).retainInput
    have promise : middle.IsPacketReadoutOn (· ∈ Set.range prep) := by
      obtain ⟨M,r,eq⟩ := carry c (Prod.snd : σ × β → β)
      have sub : ∀ w ∈ Set.range prep.f, w.map Prod.snd ∈ Set.range before.f := by
        rintro _ ⟨w,rfl⟩
        exact ⟨w.map π,(retainInput_snd (before.lift π) w).symm⟩
      exact ⟨M,r.restrict _ sub,fun w ok => eq w (sub w ok)⟩
    have mid := retain_comp before c.readout π (ih.advance promise)
    let tail := (after.advice.lift (Prod.snd : σ × δ → δ)).retainInput
    have tailTwo : tail.IsTwoStageAdvice := paired (raw _) (lifted ⟨after,rfl⟩ Prod.snd)
    exact retain_comp _ after.advice π (mid.post tailTwo)

theorem HasPacketStages.zip {B : Advice α Γ} (h : HasPacketStages k A)
    (g : HasPacketStages l B) : HasPacketStages (k+l) (A.zip B) := by
  have first := h.retainLift id
  rw [show A.lift id = A from advice_eq_iff (by simp [lift])] at first
  let second := (B.lift (Prod.fst : α × β → α)).retainInput
  let f := fun x : (α × β) × Γ => (x.1.2,x.2)
  have eq : (A.retainInput.compose second).map f = A.zip B := by
    apply advice_eq_iff
    funext w
    change ((A.retainInput w).zip (B ((A.retainInput w).map Prod.fst))).map f = _
    rw [retainInput_fst]
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [f]
  rw [← eq]
  exact (first.comp (g.retainLift Prod.fst)).map f

end Advice

namespace Fractional

open MarkedPrefix

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}

theorem CutPipeline.packetStages {fields : Bool} (h : CutPipeline fields A) :
    A.IsFiniteStage := by
  induction h with
  | two t => exact ⟨0,.twoStage t⟩
  | @job α Γ _ _ F b h z =>
    let tag : Advice α (α × Bool) := ⟨List.map fun x => (x,false),by simp⟩
    have marked : Advice.HasPacketStages 0 tag := .twoStage (Advice.point _)
    have work := (Fields.band_threeStage b h.toLtAdvice z).isFiniteStage
    have eq : tag.compose (Fields.each (prefixTransform b.selector.lengths F z)) =
        prefixTransform b.selector.lengths F z := by
      apply advice_eq_iff
      funext w
      simpa only [Advice.compose,Function.comp_apply,tag,Fields.encode,List.flatMap_nil,
        List.append_nil] using
        Fields.each_fields (prefixTransform b.selector.lengths F z) w []
    rw [← eq]
    exact ⟨_,marked.comp work.choose_spec⟩
  | restart _ b h z => exact (Fields.band_threeStage b h.toLtAdvice z).isFiniteStage
  | comp _ _ x y => exact ⟨_,x.choose_spec.comp y.choose_spec⟩
  | zip _ _ x y => exact ⟨_,x.choose_spec.zip y.choose_spec⟩

/-- Algebraic restarts and finite sequences of promised local packet
readouts give exactly the same advice, at the original input length. -/
theorem restartable_iff_packetStages : WithRestarts A ↔ A.IsFiniteStage :=
  ⟨fun h => (restartable_iff_rtCuts.mp h).packetStages,fun h => h.choose_spec.restartable⟩

theorem restartable_eq_finitePacketStages :
    restartableAdvices α Γ = Advice.finiteStageAdvices α Γ :=
  Set.ext fun _ => restartable_iff_packetStages

end Fractional
end CellularAutomata
