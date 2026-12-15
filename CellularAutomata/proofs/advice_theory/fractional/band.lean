import CellularAutomata.proofs.advice_theory.fractional.grid
import CellularAutomata.proofs.advice_theory.local_horizon.defs

namespace CellularAutomata.Fractional

/-- Common-denominator rational bounds; inequalities concern the prefix
length, not the zero-based index of its endpoint. -/
structure Band where
  lower : ℕ
  upper : ℕ
  den : ℕ
  gap : lower < upper
  room : upper < den

namespace Band

variable (f : Band)

def Contains (n L : ℕ) : Prop :=
  f.lower*n < f.den*L ∧ f.den*L < f.upper*n

private theorem crossNumerator (a b : ℚ) (ha : 0 ≤ a) :
    ((a.num.toNat*b.den : ℕ) : ℚ) = a * (a.den*b.den : ℕ) := by
  have hnum : (a.num.toNat : ℚ) = a.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha)
  push_cast
  rw [hnum, ← a.mul_den_eq_num, mul_assoc]

/-- Common-denominator natural arithmetic loses no rational bands. -/
theorem of_ratios {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ f : Band, ∀ n L, f.Contains n L ↔ a*n < L ∧ (L : ℚ) < b*n := by
  let den := a.den*b.den
  let lo := a.num.toNat*b.den
  let hi := b.num.toNat*a.den
  have hd : (0 : ℚ) < den := by exact_mod_cast Nat.mul_pos a.den_pos b.den_pos
  have hlo : (lo : ℚ) = a*den := crossNumerator a b ha
  have hhi : (hi : ℚ) = b*den := by
    simpa only [hi, den, Nat.mul_comm] using crossNumerator b a (ha.trans hab.le)
  have gap : (lo : ℚ) < hi := by rw [hlo,hhi]; exact mul_lt_mul_of_pos_right hab hd
  have room : (hi : ℚ) < den := by
    rw [hhi]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hb hd
  refine ⟨⟨lo,hi,den,by exact_mod_cast gap,by exact_mod_cast room⟩, ?_⟩
  intro n L
  change (lo*n < den*L ∧ den*L < hi*n) ↔ _
  have castLT (x y : ℕ) : x < y ↔ (x : ℚ) < y := Nat.cast_lt.symm
  rw [castLT (lo*n), castLT (den*L)]
  push_cast
  rw [hlo,hhi,show a*den*n = (a*n)*den by ring,
    show b*den*n = (b*n)*den by ring,mul_comm (den : ℚ) (L : ℚ)]
  simp only [mul_lt_mul_iff_left₀ hd]

/-- Use the midpoint as the ratio of endpoint to trigger. A sufficiently
large minimum mantissa makes the gap between adjacent triggers negligible. -/
def grid : Grid where
  K := 2*f.lower+1
  A := f.lower+f.upper
  B := 2*f.den
  g := Nat.log 2 (2*f.den / (f.lower+f.upper)) + 1
  posK := Nat.succ_pos _
  posA := by have := f.gap; omega
  posG := Nat.succ_pos _
  before := by have := f.gap; have := f.room; omega
  separated := by
    have hpos : 0 < f.lower+f.upper := by have := f.gap; omega
    have h := (Nat.div_lt_iff_lt_mul hpos).mp
      (Nat.lt_pow_succ_log_self Nat.one_lt_two (2*f.den / (f.lower+f.upper)))
    simpa only [Nat.mul_comm] using h

theorem grid_contains {n : ℕ} (hn : f.grid.start ≤ n) :
    f.Contains n (f.grid.selector n) := by
  let m := f.grid.digit n
  let s := f.grid.base ^ f.grid.epoch n
  have hs : 0 < s := pow_pos (Nat.zero_lt_one.trans f.grid.base_gt) _
  have hm : 2*f.lower+1 ≤ m := (f.grid.digit_bounds hn).1
  have hb := f.grid.trigger_bounds n
  change 2*f.den*(m*s) ≤ n ∧ n < 2*f.den*((m+1)*s) at hb
  have hD : 0 < f.den := by have := f.room; omega
  have hgap : f.lower + 1 ≤ f.upper := f.gap
  rw [f.grid.selector_eq hn]
  change f.lower*n < f.den*((f.lower+f.upper)*(m*s)) ∧
    f.den*((f.lower+f.upper)*(m*s)) < f.upper*n
  constructor
  · have hsmall : 2*f.lower*(m+1) < (f.lower+f.upper)*m := by
      have h := Nat.mul_le_mul_right m hgap
      nlinarith
    calc
      f.lower*n ≤ f.lower*(2*f.den*((m+1)*s)) := Nat.mul_le_mul_left _ hb.2.le
      _ = (2*f.lower*(m+1))*(f.den*s) := by ring
      _ < ((f.lower+f.upper)*m)*(f.den*s) :=
        Nat.mul_lt_mul_of_pos_right hsmall (Nat.mul_pos hD hs)
      _ = _ := by ring
  · have hsmall : f.lower+f.upper < 2*f.upper := by omega
    calc
      f.den*((f.lower+f.upper)*(m*s)) = (f.lower+f.upper)*(f.den*(m*s)) := by ring
      _ < (2*f.upper)*(f.den*(m*s)) := Nat.mul_lt_mul_of_pos_right hsmall
        (Nat.mul_pos hD (Nat.mul_pos (by omega) hs))
      _ = f.upper*(2*f.den*(m*s)) := by ring
      _ ≤ f.upper*n := Nat.mul_le_mul_left _ hb.1

/-- Strict fractional headroom pays for rounding the prefix up to a packet.
The common startup offset cancels on the producer and consumer sides. -/
theorem packet_budget {q d L n : ℕ} (hq : 2 ≤ q)
    (hslack : d*f.upper < (q-1)*f.den) (hL : f.den*L ≤ f.upper*n)
    (hn : f.den*d*q ≤ n) :
    d * LocalHorizon.packetCount q L ≤ (q-1)*LocalHorizon.packetCount q n := by
  have hD : 0 < f.den := by have := f.room; omega
  have hq' : 0 < q := by omega
  have upper (k : ℕ) : q * LocalHorizon.packetCount q k ≤ k + q := by
    by_cases hz : k = 0
    · simp [LocalHorizon.packetCount,hz]
    · rw [LocalHorizon.packetCount_of_pos _ _ (by omega), Nat.mul_add_one]
      have := Nat.mul_div_le (k-1) q
      omega
  have lower (k : ℕ) : k ≤ q * LocalHorizon.packetCount q k := by
    by_cases hz : k = 0
    · simp [hz]
    · rw [LocalHorizon.packetCount_of_pos _ _ (by omega), Nat.mul_add_one]
      have := Nat.div_add_mod (k-1) q
      have := Nat.mod_lt (k-1) hq'
      omega
  have hcoef := Nat.mul_le_mul_right n (show d*f.upper+1 ≤ (q-1)*f.den from hslack)
  have hlinear := Nat.mul_le_mul_left d hL
  have bound : f.den*d*(L+q) ≤ f.den*(q-1)*n := by
    nlinarith only [hcoef,hlinear,hn]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hD hq')
  calc
    f.den*q*(d*LocalHorizon.packetCount q L) =
        f.den*d*(q*LocalHorizon.packetCount q L) := by ring
    _ ≤ f.den*d*(L+q) := Nat.mul_le_mul_left _ (upper L)
    _ ≤ f.den*(q-1)*n := bound
    _ ≤ f.den*(q-1)*(q*LocalHorizon.packetCount q n) := Nat.mul_le_mul_left _ (lower n)
    _ = _ := by ring

/-- Choose the packing width *after* fixing the transformation, not the marker. -/
def packingExponent (c : ℕ) := Nat.log 2 (c*f.upper+2) + 1

theorem packing (c : ℕ) :
    let q := 2^(f.packingExponent c)
    3 ≤ q ∧ (q-1+c)*f.upper < (q-1)*f.den := by
  let q := 2^(f.packingExponent c)
  have hlarge : c*f.upper+2 < q := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have hq : c*f.upper < q-1 := by omega
  have hscale := Nat.mul_le_mul_left (q-1) (show f.upper+1 ≤ f.den from f.room)
  exact ⟨by change 3 ≤ q; omega, by change (q-1+c)*_ < _; nlinarith only [hq,hscale]⟩

end Band
end CellularAutomata.Fractional
