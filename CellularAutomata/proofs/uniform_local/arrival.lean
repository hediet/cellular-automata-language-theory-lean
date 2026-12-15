import CellularAutomata.proofs.advice_theory.local_horizon.fusion.initialization
import CellularAutomata.proofs.advice_theory.local_horizon.fusion.async_full_line

/-!
# A whole packet's worth of time at the final generation

For `P = ⌈n/q⌉`, the cone of radius `P` is ready by the deadline. The
next position `P+1` is still waiting when its influence would have to
start for generation `P+1` to arrive. Thus the asynchronous machine itself
holds generation `P` for all `q` phases; no serializer is needed.
-/

namespace CellularAutomata

namespace AsyncFullLine

private theorem height_right (R : ℤ → ℕ) (t : ℕ) (p : ℤ) :
    height R (t+1) p ≤ height R t (p+1) + 1 := by
  rw [height]
  have skew := (height_skew R t p).1
  have step := (tick_bounds (decide (t+1 = R p)) (height R t) p).2
  by_cases advance : height R t p < tick (decide (t+1 = R p)) (height R t) p
  · rcases tick_increases _ _ _ advance with zero | ready
    · omega
    · exact step.trans (Nat.add_le_add_right ready.2 1)
  · omega

theorem height_right_cone (R : ℤ → ℕ) (t k : ℕ) (p : ℤ) :
    height R (t+k) p ≤ height R t (p+k) + k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    calc
      height R (t+(k+1)) p ≤ height R (t+k) (p+1) + 1 := height_right R _ _
      _ ≤ height R t (p+1+k) + k + 1 := Nat.add_le_add_right (ih (p+1)) 1
      _ = height R t (p+↑(k+1)) + (k+1) := by
        rw [show p+1+k = p+↑(k+1) by omega, Nat.add_assoc]

end AsyncFullLine

namespace UniformLocal.Packet

open LocalHorizon LocalHorizon.Fusion.Initialization AsyncFullLine

variable {α Γ : Type} {q κ : ℕ} {domain : Word α → Prop} {A : Advice α Γ}
  (producer : PacketProducer q κ domain A) (w : Word α)

private theorem ready_cone (hw : domain w) (hne : w ≠ []) (z : ℤ)
    (hz : |z - 0| ≤ (packetCount q w.length : ℤ)) :
    release producer w z ≤ κ + (q-1) * packetCount q w.length := by
  unfold release
  split
  · have := (abs_le.mp hz).2
    exact producer.deadline w hw hne _ (by omega)
  · exact Nat.zero_le _

private theorem next_release (hw : domain w) (large : 4 ≤ w.length) :
    κ + (q-1)*(packetCount q w.length+1) ≤
      release producer w (↑(packetCount q w.length+1 : ℕ)) := by
  have hq := producer.width_ge_two
  have inside : packetCount q w.length+1 < w.length := by
    rw [packetCount_of_pos _ _ (by omega)]
    have := Nat.div_le_div_left (a := w.length-1) hq (by decide : 0 < 2)
    omega
  simp only [release, word_to_config_natcast_eq inside, Option.isSome_some, if_true,
    Int.toNat_natCast]
  exact producer.lower w hw (List.ne_nil_of_length_pos (by omega)) _

theorem generation (hw : domain w) (large : 4 ≤ w.length) :
    height (release producer w) (w.length-1 + (κ+q)) 0 = packetCount q w.length + 1 := by
  let count := packetCount q w.length
  let deadline := κ + (q-1)*count
  let remainder := (w.length-1)%q
  have width := producer.width_ge_two
  have start := producer.startup_pos
  have hr : remainder < q := Nat.mod_lt _ (by omega)
  have paced : (q-1)*count + count = q*count := by
    rw [← Nat.succ_mul, show (q-1).succ = q by omega]
  have time : w.length-1 + (κ+q) = deadline + count + remainder := by
    have decomp : q*count = q*((w.length-1)/q) + q := by
      rw [show count = _ from packetCount_of_pos q _ (by omega), Nat.mul_add_one]
    have := Nat.mod_add_div (w.length-1) q
    unfold deadline remainder
    omega
  apply Nat.le_antisymm
  · show height (release producer w) _ 0 ≤ count+1
    let early := deadline + remainder - 1
    have waiting : early < release producer w (↑(count+1 : ℕ)) := by
      apply lt_of_lt_of_le _ (next_release producer w hw large)
      rw [Nat.mul_add_one]
      unfold early deadline count
      omega
    rw [time, show deadline + count + remainder = early + (count+1) by
      unfold early deadline; omega]
    apply (height_right_cone _ _ _ _).trans
    rw [zero_add, (height_zero_iff _ _ _).mpr waiting, zero_add]
  · show count+1 ≤ height (release producer w) _ 0
    exact (height_cone _ deadline count 0 (ready_cone producer w hw
      (List.ne_nil_of_length_pos (by omega)))).trans (height_mono _ 0 (by omega))

end UniformLocal.Packet
end CellularAutomata
