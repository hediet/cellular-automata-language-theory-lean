import CellularAutomata.proofs.uniform_local.arrival
import CellularAutomata.proofs.uniform_local.packet_rule
import CellularAutomata.proofs.uniform_local.speedup

/-!
# One uniform endpoint program for an eventual packet producer

The promise can be restricted to prepared words. Only the finite source is
compiled; the release function and deadline proofs are used solely to prove
correctness. Short inputs are repaired *inside* the primitive rule, before
removing the fixed delay by static nesting.
-/

namespace CellularAutomata

open CellAutomaton LocalHorizon UniformLocal

namespace UniformLocal.Packet

open LocalHorizon.Fusion
open scoped Fin.CommRing

variable {α Γ β : Type} [Alphabet α] {q κ n : ℕ} [NeZero q]
  (N : ℕ) (number : Slot q ≃ Fin n) (A : Advice α Γ) (C : CellAutomaton (Option Γ) β)
  (w : Word α)

private theorem control (source : CellAutomaton (Option α) (Option (Fin q → Option Γ)))
    (t : ℕ) (p : ℤ) :
    let cell := (sim κ N number source A C).nextt w t p
    cell.1.1 = source.nextt w t p ∧ cell.1.2.1 = (clock α q κ N).nextt w t p := by
  induction t generalizing p with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    constructor
    · show ((sim κ N number source A C).nextt w (t+1) p).1.1 = _
      rw [nextt_succ, next_apply, nextt_succ source, next_apply source,
        ← (ih (p-1)).1, ← (ih p).1, ← (ih (p+1)).1]
      rfl
    · show ((sim κ N number source A C).nextt w (t+1) p).1.2.1 = _
      rw [nextt_succ, next_apply, nextt_succ (clock ..), next_apply (clock ..),
        ← (ih (p-1)).2, ← (ih p).2, ← (ih (p+1)).2]
      rfl

private theorem reading (source : CellAutomaton (Option α) (Option (Fin q → Option Γ))) :
    (clock α q κ N).project
        ((sim κ N number source A C).nextt w (w.length-1 + (κ+q)) 0).1.2.1 =
      (w.take N, (↑(w.length-1) : Fin q)) := by
  rw [(control N number A C w source _ _).2]
  exact clock_final κ N w

theorem short (source : CellAutomaton (Option α) (Option (Fin q → Option Γ)))
    (hne : w ≠ []) (small : w.length < N) :
    (sim κ N number source A C).trace w (w.length-1 + (κ+q)) =
      C.trace (A w) (w.length-1) := by
  have seen := reading (κ := κ) N number A C w source
  rw [List.take_of_length_le small.le] at seen
  have nonempty : A w ≠ [] :=
    List.ne_nil_of_length_pos (by simpa using List.length_pos_of_ne_nil hne)
  calc
    (sim κ N number source A C).trace w (w.length-1 + (κ+q)) =
        C.project ((root (A w)).eval C) :=
      project_short κ N number source A C _ w _ seen small
    _ = C.trace (A w) (w.length-1) := by simpa using eval_root C (A w) nonempty

variable [Alphabet Γ] [Alphabet β] {valid : Word α → Prop} {B : Advice α Γ}
  (producer : PacketProducer q κ valid B)

omit [Alphabet α] in
private theorem event (hw : valid w) (hne : w ≠ []) (t : ℕ) (p : ℤ) :
    ((Initialization.C producer).comp w t p).map (machine q C).embed =
      AsyncFullLine.packet (Initialization.release producer w)
        ((machine q C).embed_config (SpeedupKx.compress q (word_to_config (B w)))) t p := by
  rw [Initialization.comp_spec producer w hw hne, AsyncFullLine.packet]
  split <;> rfl

theorem run_until (source : CArtTransducer α (Option (Fin q → Option Γ)))
    (R : ℤ → ℕ) (x : Config (Fin q → Option Γ)) (t : ℕ) (p : ℤ)
    (emits : ∀ u ≤ t, ∀ z, (source.comp w u z).map (machine q C).embed =
      AsyncFullLine.packet R ((machine q C).embed_config x) u z) :
    decode κ N number source A C ((sim κ N number source A C).nextt w t p) =
      AsyncFullLine.run (machine q C).δ R ((machine q C).embed_config x) t p := by
  induction t generalizing p with
  | zero =>
    change decode κ N number source A C ((sim κ N number source A C).embed
      (word_to_config w p)) = _
    rw [decode_embed, AsyncFullLine.run, ← emits _ le_rfl, Option.map_map]
    rfl
  | succ t ih =>
    have prior := fun z => ih z (fun u hu => emits u (by omega))
    rw [nextt_succ, next_apply, decode_step, prior, prior, prior,
      (control N number A C w source t (p-1)).1, (control N number A C w source t p).1,
      (control N number A C w source t (p+1)).1,
      AsyncFullLine.run, ← emits _ le_rfl, comp_apply, nextt_succ source,
      next_apply source]

theorem long (hw : valid w) (large : 4 ≤ w.length) (hn : N ≤ w.length) :
    (sim κ N number (Initialization.C producer) A C).trace w (w.length-1 + (κ+q)) =
      C.trace (B w) (w.length-1) := by
  let k := (w.length-1)/q
  let lane : Fin q := ↑(w.length-1)
  let input := SpeedupKx.compress q (word_to_config (B w))
  have hne := List.ne_nil_of_length_pos (by omega : 0 < w.length)
  have height := generation producer w hw large
  rw [packetCount_of_pos q w.length (by omega)] at height
  have stored := (run_until (κ := κ) N number A C w (Initialization.C producer)
    _ input _ 0 (fun u _ => event C w producer hw hne u)).trans
    (AsyncFullLine.run_at_generation (machine q C) _ _ _ (k+1) 0 height)
  calc
    (sim κ N number (Initialization.C producer) A C).trace w (w.length-1 + (κ+q)) =
        (machine q C).trace input (k+1) lane :=
      project_long κ N number _ A C _ _ lane (reading N number A C w _)
        (by simp [hn]) _ _ _ stored
    _ = C.trace (B w) (q*k + lane.val) := sample C _ k lane
    _ = C.trace (B w) (w.length-1) := by rw [Fin.val_natCast, Nat.div_add_mod]

end UniformLocal.Packet

namespace LocalHorizon.PacketProducer

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {q κ : ℕ}
  {valid : Word α → Prop} {B : Advice α Γ} (producer : PacketProducer q κ valid B)

include producer

/-- The source and the desired answer need agree only on large promised
words. This also covers producers with no valid short inputs at all. -/
theorem endpoint_of_eventual (A : Advice α Γ) (domain : Word α → Prop) (N : ℕ)
    (eventual : ∀ w, domain w → N ≤ w.length → valid w ∧ B w = A w)
    (β : Type) [Alphabet β] :
    ∃ program : Program (Option α) (Option Γ) β,
      PreservesRtEndpointOn A domain program.compile := by
  letI : NeZero q := ⟨by have := producer.width_ge_two; omega⟩
  let cutoff := max 4 N
  let number := Fintype.equivFin (Packet.Slot q)
  let source := Fusion.Initialization.C producer
  let inner := Packet.rule κ cutoff number source A β
  refine ⟨(speedup α β (κ+q)).compose (.localRule inner), ?_⟩
  intro C w hw hne
  change ((speedup α β (κ+q)).compile (inner.compile C)).trace w (w.length-1) = _
  rw [speedup_trace _ _ _ _ (by omega)]
  by_cases small : w.length < cutoff
  · exact Packet.short cutoff number A C w source hne small
  · have bound : 4 ≤ w.length ∧ N ≤ w.length := max_le_iff.mp (not_lt.mp small)
    obtain ⟨ok, eq⟩ := eventual w hw bound.2
    rw [← eq]
    exact Packet.long cutoff number A C w producer ok bound.1 (not_lt.mp small)

theorem endpoint (β : Type) [Alphabet β] :
    ∃ program : Program (Option α) (Option Γ) β,
      PreservesRtEndpointOn B valid program.compile :=
  producer.endpoint_of_eventual B valid 0 (fun _ h _ => ⟨h, rfl⟩) β

end LocalHorizon.PacketProducer
end CellularAutomata
