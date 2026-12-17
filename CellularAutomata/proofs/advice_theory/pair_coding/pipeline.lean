import CellularAutomata.proofs.advice_theory.pair_coding.group
import CellularAutomata.proofs.advice_theory.local_horizon.fusion.packed_target
import CellularAutomata.proofs.advice_theory.local_horizon.fusion.deadline
import CellularAutomata.proofs.advice_theory.packet_restarts.equivalence

/-!
# Grouping promised packet layers

Run two generations per tick and latch both neighboring packet events.
Pair the `2*q` output letters only *after* concatenating the packets:
for odd `q` one pair straddles their boundary. The new packet width is
still `q`, and there is no additional stage.
-/

namespace CellularAutomata.PairCoding

open CellAutomaton Separation.Blocks LocalHorizon LocalHorizon.Fusion

variable {α β : Type} {q : ℕ}

private def unpack (a : Option (α × α)) (i : Fin 2) :=
  if i.val = 0 then a.map Prod.fst else a.map Prod.snd

private theorem input (C : CellAutomaton (Fin 2 → Option α) β) (w : Word (α × α))
    (t : ℕ) (p : ℤ) :
    (C.map_embed unpack).comp w t p =
      C.comp ⦋SpeedupKx.compress 2 (word_to_config (expand w))⦌ t p := by
  have eq : @embed_config _ _ (C.map_embed unpack) (word_to_config w) =
      @embed_config _ _ C (SpeedupKx.compress 2 (word_to_config (expand w))) := by
    funext x
    apply congrArg C.embed
    funext i
    fin_cases i
    · simpa [SpeedupKx.compress,unpack,mul_comm] using (pair w x).1.symm
    · simpa [SpeedupKx.compress,unpack,mul_comm] using (pair w x).2.symm
  rw [eq]
  rfl

private def regroup (packet : Fin (2*q) → Option β) (i : Fin q) : Option (β × β) :=
  (packet ⟨2*i.val,by omega⟩).bind fun a =>
    (packet ⟨2*i.val+1,by omega⟩).map (a,·)

private theorem payload (w : Word (β × β)) (p : ℤ) :
    regroup (q := q) (SpeedupKx.compress (2*q) (word_to_config (expand w)) p) =
      SpeedupKx.compress q (word_to_config w) p := by
  funext i
  simp only [regroup,SpeedupKx.compress,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_one]
  rw [show p*(2*q)+2*(i.val:ℤ) = 2*(p*q+i.val) by ring,
    show p*(2*q)+(2*(i.val:ℤ)+1) = 2*(p*q+i.val)+1 by ring,
    (pair w _).1,(pair w _).2]
  cases word_to_config w (p*q+i.val) <;> rfl

private theorem nonempty {w : Word (α × α)} (h : w ≠ []) : expand w ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length];have := List.length_pos_of_ne_nil h;omega)

variable [Alphabet α] [Alphabet β] {A : Advice α β}

theorem grouped_readout {domain : Word α → Prop} (h : A.IsPacketReadoutOn domain) :
    (grouped A).IsPacketReadoutOn (fun w => domain (expand w)) := by
  obtain ⟨q,κ,⟨P⟩⟩ := exists_normalized h
  have hq := P.width_ge_two
  let : NeZero q := ⟨by omega⟩
  let times := fun w p => PackedTarget.times 2 P.toPacketProducer (expand w) p
  let C := ((PackedTarget.C 2 P.toPacketProducer).map_embed unpack).map_project
    (Option.map (regroup (q := q)))
  apply readout_of_ready hq (Nat.le_add_right q κ) _ _ C
    (fun w p t => ∀ i, times w p i ≤ 2*t)
  · intro _ _ _ _ _ _ le ready i
    exact (ready i).trans (Nat.mul_le_mul_left _ le)
  · intro w _ _ p
    refine ⟨Finset.univ.sup (times w p),fun i => ?_⟩
    have hi := Finset.le_sup (f := times w p) (Finset.mem_univ i)
    omega
  · intro w hw hne p hp i
    apply (P.upper _ hw (nonempty hne) (p*2+i.val)).trans
    have bound : packetCount q (expand w).length ≤ 2 * packetCount q w.length := by
      apply packetCount_le_of_length_le_mul _ _ _ (by omega)
      rw [length, mul_left_comm q 2]
      exact Nat.mul_le_mul_left 2 (length_le_packetCount_mul _ _ (by omega))
    have lanes := Nat.mul_le_mul_left (q-1)
      (max_le bound (by omega : p*2+i.val ≤ 2*packetCount q w.length))
    rw [mul_left_comm (q-1) 2] at lanes
    omega
  · intro w hw hne t p
    rw [comp_of_map_project,input,PackedTarget.comp_spec _ _ hw (nonempty hne)]
    change Option.map _ (if ∀ i, times w p i ≤ 2*t then _ else _) = _
    split
    · rw [Option.map_some,← expand_grouped A w,payload]
    · rfl

theorem grouped_stages {k : ℕ} (h : Advice.HasPacketStages k A) :
    Advice.HasPacketStages k (grouped A) := by
  induction h with
  | twoStage t => exact .twoStage (grouped_twoStage t)
  | @packet δ ε Γ _ _ _ _ k before _ m c after ih =>
    have sub : ∀ w ∈ Set.range (grouped before).f, expand w ∈ Set.range before.f := by
      rintro _ ⟨w,rfl⟩
      exact ⟨_,(expand_grouped before w).symm⟩
    obtain ⟨M,r,eq⟩ := grouped_readout (A := c.readout) ⟨m,c,fun _ _ => rfl⟩
    have ok : (grouped c.readout).IsPacketReadoutOn (· ∈ Set.range (grouped before)) :=
      ⟨M,r.restrict _ sub,fun w hw => eq w (sub w hw)⟩
    rw [grouped_comp,grouped_comp]
    exact (ih.advance ok).post (grouped_twoStage ⟨after,rfl⟩)

theorem grouped_restartable (h : Fractional.WithRestarts A) :
    Fractional.WithRestarts (grouped A) := by
  obtain ⟨k,s⟩ := Fractional.restartable_iff_packetStages.mp h
  exact (grouped_stages s).restartable

end CellularAutomata.PairCoding
