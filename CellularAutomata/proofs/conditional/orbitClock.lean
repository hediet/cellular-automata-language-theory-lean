import CellularAutomata.proofs.conditional.orbitTime
import CellularAutomata.proofs.conditional.coneTime

/-! Integer clock for the two covers. Spend a small *linear* fraction
of the margin on the miss bound in place of a square-root term. This
makes the number of graphs, coarse layers and seed blocks constant
(depending only on the evaluator), and avoids exceptional small inputs. -/

namespace CellularAutomata.Separation.Orbit.Clock
open Cslib Cslib.Complexity Turing.MultiTapeTM

variable (k : ℕ)

def fan := 2^(k+1)
def stretch := 2*(k+1)
def stride := 2*(2*k+1)*stretch k
def raw := (fan k - 1) * stride k
def fine := fan k * stride k
def coarse := raw k + 2*stretch k*k
def D := raw k + fine k
def graphs := 2^D k
def depth := 2*stretch k + 1
def budget := raw k + 1 + k * depth k
def block (s : ℕ) := s / D k + D k + 4

theorem fan_pos : 1 < fan k := one_lt_pow₀ (by decide) (by omega)

theorem raw_large : 2 ≤ raw k := by
  have : 0 < fan k - 1 := by have := fan_pos k; omega
  have grow := Nat.le_mul_of_pos_left (stride k) this
  unfold raw
  exact le_trans (by unfold stride stretch; nlinarith) grow

theorem divisor : 1 < D k := by
  unfold D
  have := raw_large k
  omega

private theorem split_eq : fine k = raw k + stride k := by
  unfold fine raw
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (fan_pos k).le]

theorem fine_eq : fine k = coarse k + 2 * stretch k * (k+1) := by
  rw [split_eq]
  unfold coarse stride stretch
  ring

theorem budget_eq : budget k = coarse k + (k+1) := by
  unfold budget coarse depth
  ring

theorem margin : D k = 2 * budget k + 2*(k+1) := by
  rw [D, split_eq]
  unfold budget depth stride stretch
  ring

variable (s : ℕ)

theorem room : D k + 4 ≤ block k s := by
  rw [block, Nat.add_assoc]
  exact Nat.le_add_left _ _

theorem pad : s ≤ D k * block k s := by
  have pos := divisor k
  exact (Nat.lt_mul_div_succ s (by omega : 0 < D k)).le.trans
    (Nat.mul_le_mul_left _ (by unfold block; omega))

theorem graph_fit : 2^(D k * block k s) < (2^block k s)^graphs k := by
  rw [← pow_mul, Nat.mul_comm (block k s)]
  apply Nat.pow_lt_pow_right (by decide)
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by have := room k s; omega)

private theorem label_bound (v : ℕ) :
    graphs k * 2^v + 2 ≤ 2^(v + D k + 2) := by
  rw [graphs, pow_add, pow_add, mul_comm (2^v)]
  have := Nat.mul_pos (Nat.two_pow_pos (D k)) (Nat.two_pow_pos v)
  omega

theorem fine_label_fit :
    graphs k * 2^(fine k * block k s) + 2 < (2^block k s)^graphs k := by
  apply lt_of_le_of_lt (label_bound k _)
  apply lt_of_le_of_lt _ (graph_fit k s)
  apply Nat.pow_le_pow_right (by decide)
  have bound := Nat.le_mul_of_pos_left (block k s) (by have := raw_large k; omega : 0 < raw k)
  have := room k s
  rw [D, Nat.add_mul] at *
  omega

def outerHigh := 2 * stretch k * (k+1) * block k s + D k + 2

theorem outer_split :
    outerHigh k s + coarse k * block k s = D k + fine k * block k s + 2 := by
  rw [fine_eq, outerHigh]
  ring

/-- Powering by `fan` for `depth * m` layers covers the entire
coarse jump. Stopped hits are unchanged by the extra steps. -/
theorem fine_clock (hk : 1 ≤ k) :
    2^block k s * 2^outerHigh k s ≤ fan k ^ (depth k * block k s) := by
  rw [fan, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := room k s
  unfold outerHigh depth
  nlinarith [Nat.mul_le_mul_right (block k s) hk]

/-- Coarse powering uses a complete table, fan-in `2^m` and at most
`D` layers, a constant fixed before seeing the input. -/
theorem coarse_clock :
    graphs k * 2^(coarse k * block k s) + 2 ≤ (2^block k s)^D k := by
  apply le_trans (label_bound k _)
  rw [← pow_mul, mul_comm (block k s)]
  apply Nat.pow_le_pow_right (by decide)
  have := room k s
  have smaller : coarse k + 1 ≤ D k := by
    rw [D, fine_eq]
    have := raw_large k
    omega
  have bound := Nat.mul_le_mul_right (block k s) smaller
  rw [Nat.succ_mul] at bound
  omega

/-- High guesses between slots, not including the known start. The
tags and graph number go in the low field at both widths. -/
theorem guesses (tags : ℕ) :
    (fan k - 1) * (fine k * block k s + tags - (raw k * block k s + tags)) =
      raw k * block k s := by
  rw [Nat.add_sub_add_right, split_eq, Nat.add_mul, Nat.add_sub_cancel_left, raw, Nat.mul_assoc]

theorem low_table : raw k * block k s + D k + 3 ≤ (raw k + 1) * block k s := by
  have := room k s
  rw [Nat.succ_mul]
  omega

theorem coarse_table (hk : 1 ≤ k) :
    coarse k * block k s + D k + 3 + block k s ≤ budget k * block k s := by
  have := room k s
  rw [budget_eq, add_mul]
  nlinarith [Nat.mul_le_mul_right (block k s) hk]

theorem seed_blocks :
    graphs k * ((raw k * block k s + fine k * block k s - 1 + raw k * block k s) +
      (outerHigh k s + coarse k * block k s - 1 + outerHigh k s)) ≤
      (4 * graphs k * D k) * block k s := by
  rw [outer_split, show 4 * graphs k * D k * block k s =
    graphs k * (4 * (D k * block k s)) by ring]
  apply Nat.mul_le_mul_left
  have bound := Nat.le_mul_of_pos_left (block k s) (by have := raw_large k; omega : 0 < raw k)
  have total : D k * block k s = raw k * block k s + fine k * block k s := Nat.add_mul ..
  have := room k s
  have := outer_split k s
  omega

/-- Unroll the fine-layer recurrence. The repeated cost multiplier
applies to the child plus one copy of the additive table budget. -/
theorem fine_length (hk : 1 ≤ k) (length : ℕ → ℕ) (scale overhead poly : ℕ) (fits : scale < 2^k)
    (init : length 0 + overhead ≤ 2^((raw k + 1) * block k s) * poly)
    (step : ∀ i < depth k * block k s, length (i+1) ≤ scale * length i + overhead) :
    ∀ i ≤ depth k * block k s, length i + overhead ≤ 2^(budget k * block k s) * poly := by
  have grow (i : ℕ) (hi : i ≤ depth k * block k s) :
      length i + overhead ≤ (2^k)^i * (length 0 + overhead) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have two : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      rw [Nat.pow_succ', Nat.mul_assoc]
      exact le_trans (by
        rw [Nat.mul_add]
        have := step i hi
        nlinarith [Nat.mul_le_mul_right (length i) fits.le, Nat.mul_le_mul_right overhead two])
        (Nat.mul_le_mul_left _ (ih (by omega)))
  intro i hi
  calc
    _ ≤ _ := grow i hi
    _ ≤ (2^k)^(depth k * block k s) * (length 0 + overhead) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) hi)
    _ ≤ _ := Nat.mul_le_mul_left _ init
    _ = _ := by
      rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add, budget]
      ring

/-- Even after squaring, at least one bit per block is saved. -/
theorem square_fit :
    2 * (budget k * block k s) ≤ s - s / D k + 2 * budget k * (D k + 4) := by
  have fit := Nat.mul_div_le s (D k)
  have save : 2 * budget k + 1 ≤ D k := by have := margin k; omega
  have bound := (Nat.mul_le_mul_right (s / D k) save).trans fit
  rw [Nat.succ_mul] at bound
  rw [block, Nat.add_assoc, Nat.mul_add, Nat.mul_add 2, ← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

/-- Convert the padded, squared clock to a fixed rational rate on the
original width. All rounding losses depend only on the evaluator. -/
theorem rate :
    ((2 : ℝ) ^ (budget k * block k s)) ^ 2 ≤
      2 ^ (2 * budget k * (D k + 4) + 1) * (2 : ℝ) ^ ((1 - 1 / D k : ℝ) * s) := by
  have pos : 0 < D k := (divisor k).le
  have round : (s : ℝ) / D k ≤ ↑(s / D k) + 1 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ s pos).le
  have saved := square_fit k s
  have le : s / D k ≤ s := Nat.div_le_self _ _
  have bound : (↑(2 * (budget k * block k s)) : ℝ) ≤
      ↑(2 * budget k * (D k + 4) + 1) + (1 - 1 / D k : ℝ) * s := by
    have estimate := (Nat.cast_le (α := ℝ)).mpr saved
    rw [Nat.cast_add, Nat.cast_sub le] at estimate
    rw [Nat.cast_add, Nat.cast_one, sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith
  rw [← pow_mul, Nat.mul_comm _ 2, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ)
    (2 * budget k * (D k + 4) + 1), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two bound

end CellularAutomata.Separation.Orbit.Clock

namespace CellularAutomata.Separation.Orbit
open Clock Cslib Cslib.Complexity Turing.MultiTapeTM
noncomputable section

private def tag {X : Type} {n : ℕ} (write : X ↪ BitString n) :
    Option X ↪ BitString (n+1) where
  toFun
    | none => Fin.cons false (fun _ => false)
    | some x => Fin.cons true (write x)
  inj' := by
    rintro (_ | x) (_ | y) eq <;> simp_all [Fin.cons_inj, write.injective.eq_iff]

def encodeLabel (u v : ℕ) : Label (2^u) v ↪ BitString (u + v + 2) :=
  tag (tag (((BitString.equivFin u).symm.toEmbedding.prodMap (.refl (BitString v))).trans
    (Fin.appendEquiv u v).toEmbedding))

def fields {X : Type} {n h v : ℕ} (write : X ↪ BitString n) (fit : n ≤ h + v) :
    X ↪ BitString h × BitString v :=
  (write.trans ⟨BitString.zeroExtend, BitString.zeroExtend_injective fit⟩).trans
    (Fin.appendEquiv h v).symm.toEmbedding

variable (k : ℕ)

def originalFields (s : ℕ) :
    BitString s ↪ BitString (raw k * block k s) × BitString (fine k * block k s) :=
  fields (.refl _) (by rw [← Nat.add_mul]; exact pad k s)

def labelFields (s : ℕ) :
    Label (graphs k) (fine k * block k s) ↪
      BitString (outerHigh k s) × BitString (coarse k * block k s) :=
  fields (encodeLabel _ _) (outer_split k s).ge

/-- The deterministic predicate to compile. Quantification ranges over
the diagonal and offset bits of the two graph families only. -/
def test (p : Instance) : Prop :=
  let m := block k p.1
  ∃ first : Fin (graphs k) → Seed (raw k * m) (fine k * m),
  ∃ second : Fin (graphs k) → Seed (outerHigh k p.1) (coarse k * m),
    let inner := jump (originalFields k p.1) first (p.2.1.eval Circuits.Boolean.interpretation)
      p.2.2.1 p.2.2.2 (2^m * 2^(raw k * m))
    let outer := jump (labelFields k p.1) second inner (some none) none
      (fan k ^ (depth k * m))
    outer^[(2^m)^D k] (some none) = none

theorem test_spec (hk : 1 ≤ k) (p : Instance) : p ∈ language ↔ test k p :=
  mem_iff_two_level p (originalFields k p.1) (labelFields k p.1) (Nat.two_pow_pos _)
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (pad k _)) (graph_fit k _))
    (fine_label_fit k _) (fine_clock k _ hk) (coarse_clock k _)

/-- All input polynomial factors and evaluator-dependent constants
are outside the exponential. -/
def allowance (c d : ℕ) (p : Instance) :=
  c * 2^(budget k * block k p.1) * ((encoding p).length + 1)^d

private theorem charged (c d : ℕ) (p : Instance) :
    (allowance k c d p : ℝ)^2 ≤ ((c^2 * 2^(2 * budget k * (D k + 4) + 1) : ℕ) : ℝ) *
      (2 ^ ((1 - 1 / D k : ℝ) * p.1) * ((encoding p).length + 1 : ℝ)^(d*2)) := by
  unfold allowance
  push_cast
  rw [mul_pow, mul_pow, pow_mul _ d 2]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rate k p.1) (by positivity : 0 ≤ (c : ℝ)^2)) (by positivity)) ?_
  exact le_of_eq (by ring)

/-- End-to-end charging lemma: the program is generated on the ordinary
circuit input, not supplied as advice. Its allocation and simulation
are both charged to the same multitape decider. -/
theorem decide_of_generator (hk : 1 ≤ k) {program : Instance → Code} {c d : ℕ}
    {space : Instance → ℕ}
    (generate : ComputableInO program encoding (wordEnc Op)
      (fun p => allowance k c d p ^ 2) space)
    (size : ∀ p, (program p).length + 1 ≤ allowance k c d p)
    (spec : ∀ p, test k p ↔ eval (program p) [] = true) :
    DecidableInExpTime language encoding Sigma.fst (1 - 1 / D k) := by
  refine DecidableInExpTime.of_computableInO (Cone.eval_quadratic.comp' generate)
    (fun p => (test_spec k hk p).trans (spec p))
    (2 * (c^2 * 2^(2 * budget k * (D k + 4) + 1))) (d*2) ?_
  intro p
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
    two_mul]
  exact add_le_add (charged k c d p) ((pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (size p)) 2).trans (charged k c d p))

end
end CellularAutomata.Separation.Orbit
