import CellularAutomata.proofs.advice_theory.marked_prefix.prefix_transform
import Mathlib.Data.Nat.Log

namespace CellularAutomata.Fractional

/-- One-based prefix length; length zero deliberately marks no cell. -/
def endpoint (l : MarkedPrefix.BoundedSelector) (α : Type) : Advice α Bool where
  f w := List.ofFn fun i : Fin w.length => decide (i.val+1 = l w.length)
  len _ := List.length_ofFn

@[simp] theorem endpoint_get (l : MarkedPrefix.BoundedSelector) (w : Word α)
    (i : ℕ) (hi : i < w.length) :
    (endpoint l α w)[i]'(by simpa using hi) = decide (i+1 = l w.length) :=
  List.getElem_ofFn ..

theorem endpoint_lift (l : MarkedPrefix.BoundedSelector) [Alphabet β] (π : β → α) :
    (endpoint l α).lift π = endpoint l β := by
  apply advice_eq_iff
  funext w
  apply List.ext_getElem (by simp)
  intro i hi _
  have hin : i < w.length := by simpa using hi
  change (endpoint l α (w.map π))[i] = (endpoint l β w)[i]
  rw [endpoint_get l (w.map π) i (by simpa using hin), endpoint_get l w i hin,
    List.length_map]

/-- In each epoch of scale `D^e`, successive trigger lengths are `B*m*D^e`
for `K ≤ m < D*K`. Their matching endpoint lengths are `A*m*D^e`.
The finite bank of scaled exponential clocks is fixed independently of the input. -/
structure Grid where
  K : ℕ
  A : ℕ
  B : ℕ
  g : ℕ
  posK : 0 < K
  posA : 0 < A
  posG : 0 < g
  before : A < B
  separated : B < A * 2^g

namespace Grid

variable (G : Grid)

abbrev base := 2^G.g
abbrev size := G.K * (G.base-1)
abbrev Index := Fin G.size
abbrev mantissa (i : G.Index) := G.K + i.val
abbrev point (c m e : ℕ) := c * (m * G.base^e)

theorem base_gt : 1 < G.base := Nat.one_lt_pow G.posG.ne' (by decide)

instance : NeZero G.size :=
  ⟨(Nat.mul_pos G.posK (Nat.sub_pos_of_lt G.base_gt)).ne'⟩

theorem size_add : G.size + G.K = G.K * G.base := by
  change G.K * (G.base-1) + G.K = _
  rw [← Nat.mul_succ]
  congr 1
  have := G.base_gt
  omega

theorem mantissa_lt (i : G.Index) : G.mantissa i < G.K * G.base := by
  have := G.size_add
  have := i.isLt
  change G.K + i.val < _
  omega

def epoch (n : ℕ) := Nat.log G.base (n / (G.B * G.K))
def digit (n : ℕ) := n / (G.B * G.base^(G.epoch n))
abbrev start := G.B * G.K

private theorem units_pos : 0 < G.B := lt_trans G.posA G.before

theorem epoch_bounds {n : ℕ} (hn : G.start ≤ n) :
    G.point G.B G.K (G.epoch n) ≤ n ∧ n < G.point G.B (G.K*G.base) (G.epoch n) := by
  have hu := Nat.mul_pos G.units_pos G.posK
  have hdiv := Nat.div_pos hn hu
  have hlo := (Nat.le_div_iff_mul_le hu).mp
    (Nat.pow_log_le_self G.base hdiv.ne')
  have hhi := (Nat.div_lt_iff_lt_mul hu).mp
    (Nat.lt_pow_succ_log_self G.base_gt (n / G.start))
  constructor
  · show G.point G.B G.K (G.epoch n) ≤ n
    simpa only [point, epoch, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hlo
  · show n < G.point G.B (G.K*G.base) (G.epoch n)
    simpa only [point, epoch, start, pow_succ, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using hhi

theorem digit_bounds {n : ℕ} (hn : G.start ≤ n) :
    G.K ≤ G.digit n ∧ G.digit n < G.K * G.base := by
  have hb : 0 < G.base := Nat.zero_lt_one.trans G.base_gt
  have hu := Nat.mul_pos G.units_pos (pow_pos hb (G.epoch n))
  obtain ⟨lo,hi⟩ := G.epoch_bounds hn
  constructor
  · apply (Nat.le_div_iff_mul_le hu).mpr
    simpa only [point, Nat.mul_left_comm] using lo
  · apply (Nat.div_lt_iff_lt_mul hu).mpr
    simpa only [point, Nat.mul_left_comm] using hi

def index (n : ℕ) (hn : G.start ≤ n) : G.Index :=
  ⟨G.digit n-G.K, by
    have ⟨hl,hu⟩ := G.digit_bounds hn
    have := G.size_add
    omega⟩

@[simp] theorem mantissa_index {n : ℕ} (hn : G.start ≤ n) :
    G.mantissa (G.index n hn) = G.digit n :=
  Nat.add_sub_of_le (G.digit_bounds hn).1

theorem trigger_bounds (n : ℕ) :
    G.point G.B (G.digit n) (G.epoch n) ≤ n ∧
      n < G.point G.B (G.digit n + 1) (G.epoch n) := by
  let unit := G.B * G.base^(G.epoch n)
  have hu : 0 < unit := Nat.mul_pos G.units_pos (pow_pos (by have := G.base_gt; omega) _)
  constructor
  · simpa only [point, digit, unit, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
      using Nat.div_mul_le_self n unit
  · simpa only [point, digit, unit, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
      using (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (n/unit))

/-- Between the winning trigger and the end there is no other trigger,
including on an adjacent epoch lane. -/
theorem unique_trigger {n : ℕ} (hn : G.start ≤ n) (i : G.Index) (v : ℕ)
    (lo : G.point G.B (G.digit n) (G.epoch n) ≤ G.point G.B (G.mantissa i) v)
    (hi : G.point G.B (G.mantissa i) v ≤ n) :
    i = G.index n hn ∧ v = G.epoch n := by
  let e := G.epoch n
  let m := G.mantissa i
  have hb : 0 < G.base := by have := G.base_gt; omega
  have hpos : 0 < G.B := G.units_pos
  have hmlo : G.K ≤ m := Nat.le_add_right ..
  have hmhi : m < G.K * G.base := G.mantissa_lt i
  have heq : v = e := by
    rcases lt_trichotomy v e with h | h | h
    · have hlt : G.point G.B m v < G.point G.B (G.digit n) e := calc
        _ < G.B * ((G.K * G.base) * G.base^v) := by
          exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hmhi (pow_pos hb v)) hpos
        _ = G.point G.B G.K (v+1) := by simp only [point, pow_succ]; ring
        _ ≤ G.point G.B (G.digit n) e := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (G.digit_bounds hn).1
            (Nat.pow_le_pow_right hb h))
      exact False.elim (Nat.not_lt_of_ge lo hlt)
    · exact h
    · have hlt : n < G.point G.B m v := calc
        n < G.point G.B (G.K*G.base) e := (G.epoch_bounds hn).2
        _ = G.point G.B G.K (e+1) := by simp only [point, pow_succ]; ring
        _ ≤ G.point G.B m v := Nat.mul_le_mul_left _ (Nat.mul_le_mul hmlo
          (Nat.pow_le_pow_right hb h))
      exact False.elim (Nat.not_lt_of_ge hi hlt)
  subst v
  have hu := Nat.mul_pos hpos (pow_pos hb e)
  have hmul : G.digit n * (G.B * G.base^e) ≤ m * (G.B * G.base^e) := by
    simpa only [point, Nat.mul_left_comm] using lo
  have h1 := Nat.le_of_mul_le_mul_right hmul hu
  have h2 : m ≤ G.digit n := (Nat.le_div_iff_mul_le hu).mpr (by
    simpa only [point, Nat.mul_left_comm] using hi)
  refine ⟨Fin.ext ?_, rfl⟩
  change i.val = G.digit n - G.K
  dsimp only [m, mantissa] at h1 h2
  omega

theorem unique_candidate {m e v : ℕ} (hm : 0 < m)
    (lo : G.point G.A m e ≤ G.point G.A m v)
    (hi : G.point G.A m v ≤ G.point G.B m e) : v = e := by
  have hb : 0 < G.base := by have := G.base_gt; omega
  rcases lt_trichotomy v e with h | h | h
  · have := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right G.base_gt h) hm) G.posA
    exact False.elim (Nat.not_lt_of_ge lo this)
  · exact h
  · have hlt : G.point G.B m e < G.point G.A m v := calc
      _ < (G.A * G.base) * (m * G.base^e) :=
        Nat.mul_lt_mul_of_pos_right G.separated (Nat.mul_pos hm (pow_pos hb _))
      _ = G.point G.A m (e+1) := by simp only [point, pow_succ]; ring
      _ ≤ G.point G.A m v := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hb h))
    exact False.elim (Nat.not_lt_of_ge hi hlt)

def selector : MarkedPrefix.BoundedSelector where
  select n := if G.start ≤ n then G.point G.A (G.digit n) (G.epoch n) else 0
  bound n := by
    split
    · exact le_trans (Nat.mul_le_mul_right _ G.before.le) (G.trigger_bounds n).1
    · exact Nat.zero_le _

@[simp] theorem selector_eq {n : ℕ} (hn : G.start ≤ n) :
    G.selector n = G.point G.A (G.digit n) (G.epoch n) := if_pos hn

theorem eventually_aligned (j : ℕ) : ∃ cutoff, ∀ n ≥ cutoff,
    0 < G.selector n ∧ 2^j ∣ G.selector n := by
  refine ⟨G.base^j * G.start, ?_⟩
  intro n hn
  have hb : 0 < G.base := by have := G.base_gt; omega
  have hu := Nat.mul_pos G.units_pos G.posK
  have hstart : G.start ≤ n := le_trans (Nat.le_mul_of_pos_left _ (pow_pos hb _)) hn
  have he : j ≤ G.epoch n := Nat.le_log_of_pow_le G.base_gt ((Nat.le_div_iff_mul_le hu).mpr hn)
  have hdvd : 2^j ∣ G.base^(G.epoch n) := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (he.trans (Nat.le_mul_of_pos_left _ G.posG))
  rw [G.selector_eq hstart]
  exact ⟨Nat.mul_pos G.posA (Nat.mul_pos (G.posK.trans_le (G.digit_bounds hstart).1)
    (pow_pos hb _)), dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd _) _⟩

end Grid
end CellularAutomata.Fractional
