import CellularAutomata.proofs.conditional.orbit
import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Complexity.Classes.Space.Basic
import CslibFrontier.Computability.Complexity.FineGrained.Reduction

/-! Uniform circuit orbits and exact exponential rates. The arity is part
of the input: the decider must be the same for every state width. -/

namespace CellularAutomata.Separation.Orbit
open Cslib Cslib.Complexity Cslib.Circuits Turing.MultiTapeTM

abbrev Instance := Σ s, Circuit Boolean.signature s s × BitString s × BitString s

/-- Frontier's gate-list encoding with the input width in unary as in
`Boolean.encCircuit`, followed by the two endpoints. -/
def encoding : Instance ↪ List Bool where
  toFun p := encProd (encProd encUnary Boolean.encCode) (encProd encBits encBits)
    ((p.1, p.2.1.code), List.ofFn p.2.2.1, List.ofFn p.2.2.2)
  inj' := by
    rintro ⟨s, f, x, y⟩ ⟨t, g, a, b⟩ eq
    obtain ⟨data, ends⟩ := Prod.ext_iff.mp
      ((encProd (encProd encUnary Boolean.encCode) (encProd encBits encBits)).injective eq)
    obtain ⟨rfl, gates⟩ := Prod.ext_iff.mp data
    obtain rfl := Circuit.code_injective gates
    obtain ⟨start, finish⟩ := Prod.ext_iff.mp ends
    obtain rfl := List.ofFn_injective start
    obtain rfl := List.ofFn_injective finish
    rfl

def language : Set Instance :=
  {p | Reaches (p.2.1.eval Boolean.interpretation) p.2.2.1 p.2.2.2}

theorem length_encoding (p : Instance) :
    (encoding p).length = 2 * (Boolean.encCircuit p.1 ⟨p.1, p.2.1⟩).length + 3*p.1 + 2 := by
  simp [encoding, Boolean.encCircuit_apply, encBits]
  omega

/-- Instantiate the two covers for a gate-list circuit. The output test
uses exactly one fixed power, even when the circuit has a nontrivial cycle. -/
theorem mem_iff_two_level (p : Instance) {h v h' v' R q jumps time : ℕ}
    (split : BitString p.1 ↪ BitString h × BitString v)
    (coarse : Label R v ↪ BitString h' × BitString v')
    (positive : 0 < q) (fineFit : 2^p.1 < q^R)
    (coarseFit : R * 2^v + 2 < q^R) (enough : q * 2^h' ≤ jumps)
    (clock : R * 2^v' + 2 ≤ time) :
    p ∈ language ↔ ∃ fine : Fin R → Seed h v, ∃ outer : Fin R → Seed h' v',
      let inner := jump split fine (p.2.1.eval Boolean.interpretation) p.2.2.1 p.2.2.2 (q * 2^h)
      let step := jump coarse outer inner (some none) none jumps
      step^[time] (some none) = none := by
  refine two_level split _ _ _ coarse positive ?_ ?_ enough ?_
  · simpa only [BitString.card] using fineFit
  · simpa only [Label, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      BitString.card] using coarseFit
  · simpa only [Label, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      BitString.card] using clock

variable {α : Type} {enc : α ↪ List Bool} {A : Set α} {δ : ℝ}

/-- An exact configuration-width bound preserves the rate, with no
machine-dependent multiplier inside the exponent. -/
theorem of_circuit_generator {s : ℕ → ℕ} {generate : α → Instance}
    (build : ComputableInPolyTime generate enc encoding)
    (correct : ∀ a, a ∈ A ↔ generate a ∈ language)
    (width : ∀ a, (generate a).1 ≤ s (enc a).length)
    (nonnegative : 0 ≤ δ) (solve : DecidableInExpTime language encoding Sigma.fst δ) :
    DecidableInExpTime A enc (fun a => s (enc a).length) δ := by
  have bound (a : α) : (generate a).1 ≤ 1 * s (enc a).length + 1 := by
    simpa using (width a).trans (Nat.le_succ _)
  simpa using solve.of_reduction (μA := fun a => s (enc a).length) build correct bound nonnegative

theorem dtime_of_rate {s : ℕ → ℕ}
    (solve : DecidableInExpTime A enc (fun a => s (enc a).length) δ) :
    ∃ d : ℕ, A ∈ DTIME enc (fun n => ⌈(2 : ℝ) ^ (δ * s n)⌉₊ * (n+1)^d) := by
  obtain ⟨d, machine⟩ := solve
  refine ⟨d, mem_DTIME_iff_decidableInTimeO.mpr (machine.mono 1 ?_ (fun _ => by positivity))⟩
  intro a
  push_cast
  rw [one_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    (le_add_of_nonneg_right zero_le_one)

theorem rate_of_dtime {s : ℕ → ℕ} (nonnegative : 0 ≤ δ)
    (solve : ∃ d : ℕ, A ∈ DTIME enc (fun n => ⌈(2 : ℝ) ^ (δ * s n)⌉₊ * (n+1)^d)) :
    DecidableInExpTime A enc (fun a => s (enc a).length) δ := by
  obtain ⟨d, clock⟩ := solve
  refine ⟨d, (mem_DTIME_iff_decidableInTimeO.mp clock).mono 2 ?_ (fun _ => by positivity)⟩
  intro a
  have round (z : ℝ) (hz : 1 ≤ z) : (⌈z⌉₊ : ℝ) ≤ 2 * z :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hz)).le.trans (by linarith)
  push_cast
  rw [← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right
    (round _ (Real.one_le_rpow one_le_two (by positivity))) (by positivity))
    (le_add_of_nonneg_right (by norm_num))

/-- Frontier `DSPACE` absorbs arbitrary constant factors in space. Thus
even a rate of **one** for every space function implies *every* positive
rate, not just a fixed fractional saving. -/
theorem dspace_rate_iff_subexp (enc : α ↪ List Bool) (rate : 0 < δ) :
    (∀ s : ℕ → ℕ, ∀ A ∈ DSPACE enc s,
      DecidableInExpTime A enc (fun a => s (enc a).length) δ) ↔
    (∀ s : ℕ → ℕ, ∀ A ∈ DSPACE enc s,
      DecidableInSubexpTime A enc (fun a => s (enc a).length)) := by
  refine ⟨?_, fun all s A mem => all s A mem δ rate⟩
  intro fixed s A mem ε pos
  obtain ⟨k, large⟩ := exists_nat_gt (δ / ε)
  have kpos : 0 < k := by exact_mod_cast (lt_trans (by positivity : 0 < δ / ε) large)
  have scaled : A ∈ DSPACE enc (fun n => s n / k) := by
    refine DSPACE_mono_of_le_mul_add (C := k) ?_ mem
    intro n
    simpa only [Nat.div_add_mod] using
      (Nat.add_le_add_left (Nat.mod_lt (s n) kpos).le (k * (s n / k)))
  obtain ⟨d, machine⟩ := fixed _ A scaled
  refine ⟨d, machine.mono 1 ?_ (fun _ => by positivity)⟩
  intro a
  have rescale (m : ℕ) : δ * (↑(m / k) : ℝ) ≤ ε * m := by
    calc
      _ ≤ δ * (m / (k : ℝ)) := mul_le_mul_of_nonneg_left Nat.cast_div_le rate.le
      _ = δ / k * m := by ring
      _ ≤ ε * m := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
        (by rw [mul_comm]; exact ((div_lt_iff₀ pos).mp large).le)) (by positivity)
  simp only [Nat.cast_one, one_mul]
  exact le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two (rescale _)) (by positivity))
    (le_add_of_nonneg_right zero_le_one)

end CellularAutomata.Separation.Orbit
