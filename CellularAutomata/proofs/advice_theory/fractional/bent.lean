import CellularAutomata.proofs.advice_theory.fractional.band
import CellularAutomata.proofs.advice_theory.local_horizon.closure

namespace CellularAutomata.Fractional

open CellAutomaton MarkedPrefix LocalHorizon

/-- The length selector, including its endpoint preparation, is chosen before
the data alphabet or transformation. A band by itself does not give a clock. -/
structure Selector (f : Band) where
  lengths : BoundedSelector
  inBand : ∃ cutoff, ∀ n ≥ cutoff, f.Contains n (lengths n)
  marker : Nonempty (endpoint lengths Unit).rt_closed

noncomputable def Selector.markerClosed {f : Band} (s : Selector f) (α : Type)
    [Alphabet α] : (endpoint s.lengths α).rt_closed := by
  intro β _ π
  rw [endpoint_lift]
  have h := s.marker.some β (fun _ => ())
  rwa [endpoint_lift] at h

/-- `source` is an actual finite CA on marked words. The event times only
specify its behavior: neither the machine nor its consumer gets `n`, `L` or
a time oracle. As in `PacketProducer`, exterior packets contain border
symbols. The final occupied packet is truncated by the length of the advice. -/
structure Bent {f : Band} (s : Selector f) {α Γ : Type} (adv : Advice α Γ) where
  q : ℕ
  κ : ℕ
  d : ℕ
  cutoff : ℕ
  width : 2 ≤ q
  startup : q ≤ κ
  slack : d*f.upper < (q-1)*f.den
  source : CellAutomaton (Option (α × Bool)) (Option (Fin q → Option Γ))
  packets : ∀ w : Word α, cutoff ≤ w.length → w ≠ [] → ∃ release : ℕ → ℕ,
    (∀ p, κ+(q-1)*p ≤ release p ∧ release p ≤
      κ + max ((q-1)*p) (d * packetCount q (s.lengths w.length))) ∧
    ∀ t p : ℕ, source.comp ((endpoint s.lengths α).annotate w) t p =
      if t = release p then some (SpeedupKx.compress q (word_to_config (adv w)) p) else none

namespace Bent

variable {f : Band} {s : Selector f} {α β Γ : Type} [Alphabet α] [Alphabet β]
  [Alphabet Γ] {adv : Advice α Γ} (e : Bent s adv)

instance : NeZero e.q := ⟨by have := e.width; omega⟩

/-- The horizontal-then-diagonal curve, independent of the actual firing time. -/
def cut (n p : ℕ) := e.κ + max ((e.q-1)*p) (e.d * packetCount e.q (s.lengths n))

/-- Latch the emitted value locally. The first latch of the existing join
machine suffices; no global release/barrier signal is involved. -/
def held : CellAutomaton (Option (α × Bool)) (Option (Fin e.q → Option Γ)) :=
  { PacketJoin.C e.source e.source with project := fun state => state.latch1 }

omit [Alphabet α] in
theorem read_at_cut (w : Word α) (hn : e.cutoff ≤ w.length) (i : ℕ) (hi : i < w.length) :
    (e.held.comp ((endpoint s.lengths α).annotate w) (e.cut w.length (i/e.q))
      (↑(i/e.q) : ℤ)).bind (fun block => block ⟨i%e.q, Nat.mod_lt _ (NeZero.pos _)⟩)
      = some ((adv w)[i]'(by simpa using hi)) := by
  obtain ⟨release,window,events⟩ := e.packets w hn (List.ne_nil_of_length_pos (by omega))
  let p := i/e.q
  change (((PacketJoin.C e.source e.source).nextt ((endpoint s.lengths α).annotate w)
    (e.cut w.length p) (p : ℤ)).latch1.bind _) = _
  have ready : release p ≤ e.cut w.length p := (window p).2
  rw [PacketJoin.latch1_spec_at _ _ _ (p : ℤ) (release p) _ (fun t => events t p),
    if_pos ready]
  change word_to_config (adv w) ((p : ℤ)*e.q + ↑(i%e.q)) = _
  have hpos : (p : ℤ)*e.q + ↑(i%e.q) = (i : ℤ) := by
    exact_mod_cast Nat.div_add_mod' i e.q
  rw [hpos, word_to_config_natcast_eq (by simpa using hi)]

omit [Alphabet α] [Alphabet β] in
private theorem prepared_map (π : β → α) (w : Word β) :
    ((endpoint s.lengths β).annotate w).map (Prod.map π id) =
      (endpoint s.lengths α).annotate (w.map π) := by
  apply List.ext_getElem (by simp [Advice.annotate])
  intro i _ _
  simp [Advice.annotate, endpoint]

private def rawSource (e : Bent s adv) (β : Type) [Alphabet β] :=
  (Normalize.raw e.q e.κ e.width β).map_embed (Option.map (Prod.fst : β × Bool → β))

private def liftedSource (π : β → α) :=
  e.source.map_embed (Option.map (Prod.map π (id : Bool → Bool)))

private def joined (π : β → α) : CellAutomaton (Option (β × Bool))
    (Option (Fin e.q → Option (β × Γ))) :=
  (PacketJoin.C (e.rawSource β) (e.liftedSource π)).map_project
    (Option.map fun (raw, data) => LT.ProducerHandoff.pairBlock raw
      (fun j => (data j).getD default))

omit [Alphabet α] in
private theorem joined_emits (π : β → α) (w : Word β) (hne : w ≠ [])
    (release : ℕ → ℕ) (hlower : ∀ p, e.κ+(e.q-1)*p ≤ release p)
    (events : ∀ t p : ℕ, e.source.comp ((endpoint s.lengths α).annotate (w.map π)) t p =
      if t = release p then some (SpeedupKx.compress e.q (word_to_config (adv (w.map π))) p)
      else none) (t p : ℕ) :
    (e.joined π).comp ((endpoint s.lengths β).annotate w) t p =
      if t = release p then
        some (SpeedupKx.compress e.q (word_to_config ((adv.lift π).annotate w)) p)
      else none := by
  let prepared := (endpoint s.lengths β).annotate w
  have hraw (t : ℕ) : (e.rawSource β).comp prepared t p =
      if t = e.κ+(e.q-1)*p then some (SpeedupKx.compress e.q (word_to_config w) p) else none := by
    rw [rawSource, map_embed_comp_word, show prepared.map Prod.fst = w from
      List.map_fst_zip (by simp)]
    exact Normalize.raw_spec _ e.width e.startup _ hne _ _
  have hdata (t : ℕ) : (e.liftedSource π).comp prepared t p =
      if t = release p then some (SpeedupKx.compress e.q (word_to_config (adv (w.map π))) p)
      else none := by
    rw [liftedSource, map_embed_comp_word, prepared_map π w]
    exact events t p
  rw [joined, comp_of_map_project,
    PacketJoin.comp_spec_at _ _ (word_to_config prepared) p _ _ _ _ hraw hdata t,
    Nat.max_eq_right (hlower p)]
  split
  · apply congrArg some
    funext j
    exact (annotated_config_eq (adv.lift π) default w _).symm
  · rfl

/-- A fixed fraction of slack absorbs all packet rounding. Eliminate the
marker only *after* verifying the simulator on correctly marked words. -/
noncomputable def rt_closed : adv.rt_closed := by
  let N := s.inBand.choose
  have hN := s.inBand.choose_spec
  let limit := max (max N e.cutoff) (f.den*e.d*e.q) + 1
  apply rtClosed_of_eventual_marked_simulators adv (endpoint s.lengths α)
    (s.markerClosed α) limit (fun σ _ π target =>
      toRtCa (LT.consumerCA e.q (e.joined π) target.toCellAutomaton e.κ))
  intro σ _ π target w hn
  have hNw : N ≤ w.length := by dsimp [limit] at hn; omega
  have hc : e.cutoff ≤ w.length := by dsimp [limit] at hn; omega
  have hsize : f.den*e.d*e.q ≤ w.length := by dsimp [limit] at hn; omega
  have hne : w ≠ [] := List.ne_nil_of_length_pos (by dsimp [limit] at hn; omega)
  obtain ⟨release,window,events⟩ := e.packets (w.map π) (by simpa using hc) (by simpa using hne)
  simp only [List.length_map] at window
  have budget := f.packet_budget e.width e.slack (hN _ hNw).2.le hsize
  rw [endpoint_lift]
  let prepared := (endpoint s.lengths σ).annotate w
  let annotated := (adv.lift π).annotate w
  have hp : prepared.length = w.length := by simp [prepared,Advice.annotate]
  have ha : annotated.length = w.length := by simp [annotated,Advice.annotate]
  have hf := LT.consumerCA_trace_final_of_deadline e.q (e.joined π) target.toCellAutomaton
    prepared annotated release e.κ e.width (by have := e.startup; have := e.width; omega)
    (hp.trans ha.symm) (by rw [ha]; exact List.length_pos_of_ne_nil hne)
    (e.joined_emits π w hne release (fun p => (window p).1) events)
    (fun p => (window p).1) (by
      rw [hp, ← packetCount_of_pos e.q w.length (List.length_pos_of_ne_nil hne)]
      intro p hpos
      exact (window p).2.trans (Nat.add_le_add_left
        (max_le (Nat.mul_le_mul_left _ hpos) budget) _))
  change (LT.consumerCA e.q (e.joined π) target.toCellAutomaton e.κ).trace prepared
    (prepared.length-1) = true ↔ target.toCellAutomaton.trace annotated (annotated.length-1) = true
  rw [hf,hp,ha]

end Bent
end CellularAutomata.Fractional
