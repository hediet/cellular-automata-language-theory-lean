import CellularAutomata.proofs.uniform_local.packing.turn

/-!
# A single stride for every group

At an epoch boundary the pulse visits all sites once, loading the
receivers from left to right. Only the last site starts a head. Pay
for the whole skew as well as every sweep before the next boundary.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

namespace Station.Cursor

def stride := 2^26

private theorem exponent (l : ℕ) : 5*l ≤ 2^l+7 := by
  induction l with
  | zero => decide
  | succ l ih =>
    by_cases small : l < 3
    · interval_cases l <;> decide
    have : 2^3 ≤ 2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ]
    omega

theorem clock {l T C : ℕ} (pos : 0 < C) (size : T ≤ C*(2^l)^3) :
    T+(2*T+1)*T ≤ C*C*128*epoch (2^l) := by
  let B := C*(2^l)^3
  have small : (2^l)^5 ≤ 128*2^(2^l) := by
    rw [← pow_mul,Nat.mul_comm l 5,show 128 = 2^7 by decide,← pow_add,
      Nat.add_comm 7]
    exact Nat.pow_le_pow_right (by decide) (exponent l)
  have wide : 0 < B := by unfold B; positivity
  calc
    _ = (2*T+2)*T := by ring
    _ ≤ (2*B+2)*B := Nat.mul_le_mul (by change T ≤ B at size; omega) size
    _ ≤ (4*B)*B := Nat.mul_le_mul_right _ (by omega)
    _ = C*C*4*2^l*(2^l)^5 := by unfold B; ring
    _ ≤ C*C*4*2^l*(128*2^(2^l)) := Nat.mul_le_mul_left _ small
    _ = C*C*128*epoch (2^l) := by unfold epoch; ring

end Station.Cursor

namespace Rectangle.Extract

open Station.Cursor

theorem mounted (r : Rectangle) (β : Type) :
    (group r β).size = r.clocks + span r.G r.L := by
  simp only [group,Script.size,List.length_replicate,Script.size_each,span]
  congr 2
  apply List.map_congr_left
  intro v _
  simp [row,Script.size,Script.size_each,List.map_const']
  rw [show v.length+1+1 = v.length+2 from rfl]
  omega

theorem span_bound {r : Rectangle} (ok : r.Valid) {l : ℕ} (bits : r.G = 2*l)
    (pow : r.L = 2^l) : span r.G r.L ≤ 144*(2^l)^3 := by
  have upper := group_size ok Unit
  rw [mounted] at upper
  have many : 2^r.G = 2^l*2^l := by rw [bits,two_mul,pow_add]
  have square : r.G*r.G ≤ 8*2^l := by
    rw [bits,show 2*l*(2*l) = 4*(l*l) by ring]
    have := Fan.square l
    omega
  refine le_trans ((Nat.le_add_left ..).trans upper) ?_
  rw [many,pow]
  calc
    _ ≤ 8*(2*(2^l*2^l)*(8*2^l+2^l)) :=
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem time {r : Rectangle} (ok : r.Valid) {l : ℕ} (bits : r.G = 2*l) (pow : r.L = 2^l) :
    span r.G r.L + work r.G r.L < stride * epoch r.L := by
  rw [work,show epoch r.L = epoch (2^l) by rw [pow]]
  exact (Station.Cursor.clock (by decide) (span_bound ok bits pow)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by decide : 144*144*128 < stride) (by unfold epoch; positivity))

end Rectangle.Extract
end CellularAutomata.UniformLocal.Pace.Packing
