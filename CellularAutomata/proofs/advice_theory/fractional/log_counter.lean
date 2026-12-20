import CellularAutomata.proofs.advice_theory.marker_future_variation

/-!
# A spatial binary divider

Feed one pulse per input symbol into the leftmost gate. Each gate remembers
whether it has received a pulse, and forwards every second pulse to the next
gate on the right. The first untouched gate is at index `⌊log₂ n⌋ + 1`.
-/

namespace CellularAutomata.Fractional.LogCounter

open CellAutomaton

variable {α : Type}

private structure Gate where
  seen : Bool
  odd : Bool
  carry : Bool
  deriving DecidableEq, Inhabited, Fintype

private structure Cell where
  inside : Bool
  stream : Bool
  gate : Gate
  leftSeen : Bool
  deriving DecidableEq, Inhabited, Fintype

private def tick (g : Gate) (pulse : Bool) : Gate :=
  if pulse then ⟨true, !g.odd, g.odd⟩ else ⟨g.seen, g.odd, false⟩

private def incoming (l c : Cell) :=
  if l.inside = false ∧ c.inside = true then c.stream else l.gate.carry

private def machine (α : Type) : CellAutomaton (Option α) Bool where
  Q := Cell
  embed a := ⟨a.isSome, a.isSome, ⟨false, false, false⟩, false⟩
  δ l c r := ⟨c.inside, r.stream, tick c.gate (incoming l c), l.gate.seen⟩
  project c := c.leftSeen && !c.gate.seen

private def cell (w : Word α) (t : ℕ) (p : ℤ) : Cell :=
  (machine α).nextt w t p

private theorem step (w : Word α) (t : ℕ) (p : ℤ) :
    cell w (t+1) p =
      let l := cell w t (p-1)
      let c := cell w t p
      let r := cell w t (p+1)
      ⟨c.inside, r.stream, tick c.gate (incoming l c), l.gate.seen⟩ := by
  unfold cell
  rw [nextt_succ, next_apply]
  rfl

private theorem wires (w : Word α) (t : ℕ) (p : ℤ) :
    ((cell w t p).inside = true ↔ 0 ≤ p ∧ p < w.length) ∧
    ((cell w t p).stream = true ↔ 0 ≤ p+t ∧ p+t < w.length) := by
  induction t generalizing p with
  | zero =>
    change ((word_to_config w p).isSome = true ↔ _) ∧
      ((word_to_config w p).isSome = true ↔ _)
    rw [word_to_config_apply]
    split <;> simp_all
  | succ t ih =>
    rw [step]
    exact ⟨(ih p).1, (ih (p+1)).2.trans (by omega)⟩

/-- Each gate adds one tick of delay and divides the pulse count by two. -/
private def count (n t p : ℕ) := min n (t-p) / 2^p

private theorem divide (n t p : ℕ) :
    count n t (p+1) = count n (t-1) p / 2 := by
  simp only [count, Nat.div_div_eq_div_mul, pow_succ, show t-(p+1) = t-1-p by omega]

private theorem single_pulse (n t p : ℕ) :
    count n t p ≤ count n (t+1) p ∧ count n (t+1) p ≤ count n t p + 1 := by
  induction p generalizing t with
  | zero => simp only [count, pow_zero, Nat.div_one]; omega
  | succ p ih =>
    rw [divide, divide, Nat.add_sub_cancel]
    cases t with
    | zero => simp
    | succ t =>
      rw [Nat.add_sub_cancel]
      have := ih t
      omega

private def display (before now : ℕ) : Gate :=
  ⟨decide (0 < now), decide (now%2 = 1), decide (before/2 < now/2)⟩

private theorem tick_display (before now next : ℕ) (pulse : Bool)
    (size : now ≤ next ∧ next ≤ now+1) (hit : pulse = true ↔ now < next) :
    tick (display before now) pulse = display now next := by
  cases pulse <;> simp [tick, display] at *
  · omega
  · refine ⟨by omega, Bool.eq_iff_iff.mpr ?_, by omega⟩
    simp
    omega

private theorem gate_spec (w : Word α) (t p : ℕ) (hne : 0 < w.length) :
    (cell w t p).gate = display (count w.length (t-1) p) (count w.length t p) := by
  induction t generalizing p with
  | zero =>
    show (⟨false, false, false⟩ : Gate) = _
    simp [display, count]
  | succ t ih =>
    rw [step, Nat.add_sub_cancel]
    change tick (cell w t p).gate (incoming (cell w t (p-1 : ℤ)) (cell w t p)) = _
    rw [ih p]
    apply tick_display _ _ _ _ (single_pulse _ _ _)
    unfold incoming
    cases p with
    | zero =>
      rw [if_pos (by rw [Bool.eq_false_iff, ne_eq, (wires _ _ _).1, (wires _ _ _).1]; omega),
        (wires _ _ _).2]
      simp only [count, pow_zero, Nat.div_one]
      omega
    | succ p =>
      rw [show (↑(p+1:ℕ) : ℤ)-1 = p by omega,
        if_neg (by rw [Bool.eq_false_iff, ne_eq, (wires _ _ _).1, (wires _ _ _).1]; omega),
        ih p, divide, divide, Nat.add_sub_cancel]
      simp only [display, decide_eq_true_eq]

/-- Read the parity of the quotient after exactly `n` pulses have
reached gate `p`. The extra input cell also covers `n = 0`. -/
theorem binary_reader : ∃ C : CArtTransducer Unit Bool, ∀ n p : ℕ,
    C.comp (List.replicate (n+1) ()) (n+p) p = n.testBit p := by
  refine ⟨{ machine Unit with project := fun c => c.gate.odd },fun n p => ?_⟩
  change (cell (List.replicate (n+1) ()) (n+p) p).gate.odd = _
  rw [gate_spec _ _ _ (by simp)]
  simp [display,count,Nat.testBit_eq_decide_div_mod_eq]

private theorem seen (w : Word α) (t p : ℕ) (hne : 0 < w.length) (ht : w.length+p ≤ t) :
    (cell w t p).gate.seen = true ↔ p ≤ Nat.log 2 w.length := by
  rw [gate_spec w t p hne, Nat.le_log_iff_pow_le Nat.one_lt_two hne.ne']
  simp only [display, decide_eq_true_eq, count, min_eq_left (by omega : w.length ≤ t-p)]
  change 1 ≤ w.length / 2^p ↔ _
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos p), one_mul]

private theorem readout (w : Word α) (t p : ℕ) (hne : 0 < w.length)
    (ready : w.length+p ≤ t) :
    (machine α).comp w t p = true ↔ p = Nat.log 2 w.length + 1 := by
  change ((cell w t p).leftSeen && !(cell w t p).gate.seen) = true ↔ _
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, seen w t p hne ready]
  cases p with
  | zero => simp
  | succ p =>
    have previous : (cell w t (p+1 : ℕ)).leftSeen = (cell w (t-1) p).gate.seen := by
      conv => lhs; rw [show t = t-1+1 by omega, step]
      simp only [show (↑(p+1:ℕ) : ℤ)-1 = p by omega]
    rw [previous, seen w (t-1) p hne (by omega)]
    omega

/-- The output is one-based. A marker beyond the word is simply absent. -/
def shiftedLog (α : Type) : Advice α Bool :=
  Advice.from_len_marker (fun n => some (Nat.log 2 n + 2))

def linear (α : Type) [Alphabet α] : (shiftedLog α).IsLtAdvice where
  c := 3
  witness := {
    C := machine α
    spec w := by
      apply List.map_congr_left
      intro p hp
      have inside := List.mem_range.mp hp
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, Option.some_beq_some, beq_iff_eq]
      by_cases small : w.length = 1
      · rw [show 3*(w.length-1) = 0 by omega]
        change _ ↔ false = true
        simp
        omega
      · rw [readout w _ p (by omega) (by omega)]
        omega
  }

/-- Forward an observation one cell to the left per tick. -/
private def fromRight (C : CellAutomaton (Option α) Bool) : CellAutomaton (Option α) Bool where
  Q := C.Q × Bool
  embed x := (C.embed x, false)
  δ l c r := (C.δ l.1 c.1 r.1, C.project r.1)
  project := Prod.snd

private theorem fromRight_comp (C : CellAutomaton (Option α) Bool) (w : Word α) (t : ℕ) (p : ℤ) :
    (fromRight C).comp w (t+1) p = C.comp w t (p+1) := by
  have keep (t : ℕ) (p : ℤ) : ((fromRight C).nextt w t p : C.Q × Bool).1 = C.nextt w t p := by
    induction t generalizing p with
    | zero => rfl
    | succ t ih =>
      rw [nextt_succ, next_apply, nextt_succ C, next_apply C]
      rw [← ih, ← ih, ← ih]
      rfl
  rw [comp_apply, nextt_succ, next_apply]
  exact congrArg C.project (keep t (p+1))

/-- Reading the boundary two cells further right gives the unshifted
marker itself, including when the boundary is outside the input. -/
def logLinear (α : Type) [Alphabet α] : (Advice.log_marker α).IsLtAdvice where
  c := 7
  witness := {
    C := fromRight (fromRight (machine α))
    spec w := by
      apply List.map_congr_left
      intro p hp
      have inside := List.mem_range.mp hp
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, log_idx, Option.some_beq_some, beq_iff_eq]
      by_cases small : w.length = 1
      · rw [show 7*(w.length-1) = 0 by omega]
        change _ ↔ false = true
        simp [small]
      · let t := 7*(w.length-1)-2
        rw [show 7*(w.length-1) = t+1+1 by unfold t; omega, fromRight_comp, fromRight_comp,
          show (p : ℤ)+1+1 = ↑(p+2 : ℕ) by omega,
          readout w t (p+2) (by omega) (by unfold t; omega)]
        omega
  }

end CellularAutomata.Fractional.LogCounter
