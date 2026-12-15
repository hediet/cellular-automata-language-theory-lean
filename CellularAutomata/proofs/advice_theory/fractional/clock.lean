import CellularAutomata.proofs.advice_theory.middle_exp_two_stage
import Mathlib.Data.Nat.GCD.Basic

namespace CellularAutomata.Fractional

open CellAutomaton

variable {α : Type} [Alphabet α]

private def phase (s : ℕ) [NeZero s] (t : ℕ) : Fin s :=
  ⟨t % s, Nat.mod_lt _ (NeZero.pos s)⟩

private theorem phase_succ (s : ℕ) [NeZero s] (t : ℕ) :
    phase s t + 1 = phase s (t+1) :=
  Fin.ext (Nat.add_mod t 1 s).symm

/-- Every `s` ticks advance the simulated CA once, exposing its output on the
last tick of the block. The slow clock starts locally, even outside the word. -/
private def stretch (s : ℕ) [NeZero s] (C : CArtTransducer α Bool) :
    CArtTransducer α Bool where
  Q := C.Q × Fin s
  embed a := (C.embed a, 0)
  δ l c r := (if c.2 + 1 = 0 then C.δ l.1 c.1 r.1 else c.1, c.2 + 1)
  project c := decide (c.2 + 1 = 0) && C.project c.1

omit [Alphabet α] in
private theorem stretch_state (s : ℕ) [NeZero s] (C : CArtTransducer α Bool)
    (w : Word α) (t : ℕ) (p : ℤ) :
    (stretch s C).nextt w t p =
      (C.nextt w (t / s) p, phase s t) := by
  induction t generalizing p with
  | zero => simp [stretch, nextt_zero, embed_config, phase]
  | succ t ih =>
    rw [nextt_succ, next_apply, ih, ih, ih]
    change (if phase s t + 1 = 0 then C.δ _ _ _ else _, phase s t + 1) = _
    rw [phase_succ]
    by_cases h : s ∣ t + 1
    · have hzero : phase s (t+1) = 0 := Fin.ext (Nat.mod_eq_zero_of_dvd h)
      simp only [hzero, if_true, Nat.succ_div_of_dvd h, nextt_succ, next_apply]
    · have hne : phase s (t+1) ≠ 0 :=
        fun heq => h (Nat.dvd_of_mod_eq_zero (congrArg Fin.val heq))
      simp only [hne, if_false, Nat.succ_div_of_not_dvd h]

private def periodic (m : ℕ) [NeZero m] : CArtTransducer α Bool where
  Q := Fin m
  embed _ := 0
  δ _ c _ := c + 1
  project c := decide (c = 0)

omit [Alphabet α] in
private theorem periodic_state (m : ℕ) [NeZero m] (w : Word α) (t : ℕ) (p : ℤ) :
    (periodic (α := α) m).nextt w t p = phase m t := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ, next_apply]
    change (show Fin m from (periodic (α := α) m).nextt w t p) + 1 = phase m (t+1)
    rw [ih, phase_succ]

/-- A subclock of the verified powers-of-two clock. On `2^j`, the residue
of `2^j-1` modulo `2^g-1` selects exactly multiples of `g`. -/
private def epochClock (g : ℕ) (hg : 0 < g) : CArtTransducer α Bool := by
  have hpow : 1 < 2 ^ g := Nat.one_lt_pow (by omega) (by decide)
  letI : NeZero (2 ^ g - 1) := ⟨by omega⟩
  exact (exp_prefix_CA ⨂ periodic (2 ^ g - 1)).map_project (fun (a,b) => a && b)

private theorem epochClock_spec (g : ℕ) (hg : 0 < g) (w : Word α) (t : ℕ)
    (ht : t < w.length) :
    (epochClock (α := α) g hg).trace w t = true ↔ ∃ k, t+1 = (2^g)^k := by
  have hpow : 1 < 2 ^ g := Nat.one_lt_pow (by omega) (by decide)
  letI : NeZero (2 ^ g - 1) := ⟨by omega⟩
  have hexp := exp_prefix_CA_trace_spec w t ht
  simp only [trace_rt, List.getElem_map, List.getElem_range] at hexp
  have hper : (periodic (α := α) (2^g-1)).trace w t = decide (t % (2^g-1) = 0) := by
    change decide ((periodic (α := α) (2^g-1)).nextt w t 0 = (0 : Fin (2^g-1))) = _
    rw [periodic_state]
    exact decide_eq_decide.mpr Fin.ext_iff
  change ((exp_prefix_CA (α := α) ⨂ periodic (2 ^ g - 1)).map_project _).trace w t = true ↔ _
  simp only [trace_of_map_project, Function.comp_apply, ca_zip_trac, Bool.and_eq_true,
    hper, decide_eq_true_eq, hexp, isPowerOfTwo_iff]
  constructor
  · rintro ⟨⟨j,hj⟩, hmod⟩
    have ht' : t = 2^j-1 := by omega
    rw [ht', Nat.pow_sub_one_mod_pow_sub_one] at hmod
    have hrem : j % g = 0 := by
      by_contra hn
      have hlarge : 1 < 2^(j%g) := Nat.one_lt_pow hn (by decide)
      omega
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hrem
    exact ⟨k, by rw [hj, hk, pow_mul]⟩
  · rintro ⟨k,hk⟩
    rw [← pow_mul] at hk
    refine ⟨⟨g*k,hk⟩, ?_⟩
    rw [show t = 2^(g*k)-1 by omega, Nat.pow_sub_one_mod_pow_sub_one]
    simp

def scaledClock (s g : ℕ) (hs : 0 < s) (hg : 0 < g) : CArtTransducer α Bool := by
  letI : NeZero s := ⟨hs.ne'⟩
  exact stretch s (epochClock g hg)

theorem scaledClock_spec (s g : ℕ) (hs : 0 < s) (hg : 0 < g)
    (w : Word α) (t : ℕ) (ht : t < w.length) :
    (scaledClock (α := α) s g hs hg).trace w t = true ↔ ∃ k, t+1 = s*(2^g)^k := by
  letI : NeZero s := ⟨hs.ne'⟩
  let C := epochClock (α := α) g hg
  change (stretch s C).project ((stretch s C).nextt w t 0) = true ↔ _
  rw [stretch_state]
  change (decide (phase s t + 1 = 0) && C.trace w (t/s)) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq, phase_succ, Fin.ext_iff]
  change ((t+1) % s = 0 ∧ C.trace w (t/s) = true) ↔ _
  rw [epochClock_spec g hg w (t/s) (lt_of_le_of_lt (Nat.div_le_self ..) ht)]
  constructor
  · rintro ⟨hmod,k,hk⟩
    refine ⟨k, ?_⟩
    calc
      t+1 = s*((t+1)/s) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
      _ = s*(2^g)^k := by rw [Nat.succ_div_of_mod_eq_zero hmod, hk]
  · rintro ⟨k,hk⟩
    have hdvd : s ∣ t+1 := ⟨_,hk⟩
    refine ⟨Nat.mod_eq_zero_of_dvd hdvd,k,?_⟩
    rw [← Nat.succ_div_of_dvd hdvd, hk, Nat.mul_div_cancel_left _ hs]

end CellularAutomata.Fractional
