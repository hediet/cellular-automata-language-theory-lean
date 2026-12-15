import CellularAutomata.proofs.uniform_local.program
import CellularAutomata.proofs.basic

/-!
# Removing constant delay with opaque registers

In addition to the usual center and speculative right state, carry the
left neighbor in a third register. It is exact on the left half-line,
where the missing initial neighbor really is a border symbol. No assumption
about how the target evolves on that border is needed.
-/

namespace CellularAutomata.UniformLocal

open CellAutomaton

variable {α β : Type} (C : CellAutomaton (Option α) β) (w : Word α)

def saveOne (α β : Type) : Program (Option α) (Option α) β :=
  .localRule {
    Control := Unit
    registers := 3
    initialControl := fun _ => ()
    initialState i := .embed (.read fun a => if i.val = 0 then a else none)
    nextControl := .read fun _ => ()
    nextState i :=
      if i.val = 0 then
        .transition (.register (0,0)) (.register (1,0)) (.register (2,0))
      else if i.val = 1 then
        .transition (.register (0,1)) (.register (1,1)) (.register (1,0))
      else
        .transition (.register (1,0)) (.register (2,0)) (.register (2,2))
    project := .project (.transition (.register 1) (.register 0) (.register 2))
  }

private theorem center (t : ℕ) (p : ℤ) :
    (((saveOne α β).compile C).nextt w t p).2 0 = C.nextt w t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ, next_apply, nextt_succ C, next_apply C, ← ih, ← ih, ← ih]
    rfl

private theorem left (t : ℕ) (p : ℤ) (hp : p ≤ 0) :
    (((saveOne α β).compile C).nextt w t p).2 1 = C.nextt w t (p-1) := by
  induction t generalizing p with
  | zero =>
    show C.embed none = C.embed (word_to_config w (p-1))
    rw [word_to_config_apply, dif_neg (by omega)]
  | succ t ih =>
    rw [nextt_succ, next_apply, nextt_succ C, next_apply C, sub_add_cancel,
      ← ih (p-1) (by omega), ← ih p hp, ← center C w t p]
    rfl

private theorem right (t : ℕ) (p : ℤ) (hp : w.length ≤ p+t+1) :
    (((saveOne α β).compile C).nextt w t p).2 2 = C.nextt w t (p+1) := by
  induction t generalizing p with
  | zero =>
    show C.embed none = C.embed (word_to_config w (p+1))
    rw [word_to_config_apply, dif_neg (by omega)]
  | succ t ih =>
    rw [nextt_succ, next_apply, nextt_succ C, next_apply C, add_sub_cancel_right,
      ← ih (p+1) (by omega), ← center C w t p, ← center C w t (p+1)]
    rfl

theorem saveOne_trace (t : ℕ) (ready : w.length ≤ t+1) :
    ((saveOne α β).compile C).trace w t = C.trace w (t+1) := by
  unfold CellAutomaton.trace
  rw [comp_apply C, nextt_succ, next_apply, ← left C w t 0 le_rfl, ← center C w t 0,
    ← right C w t 0 (by omega)]
  rfl

def speedup (α β : Type) : ℕ → Program (Option α) (Option α) β
  | 0 => .target
  | k+1 => (saveOne α β).compose (speedup α β k)

theorem speedup_trace (k t : ℕ) (ready : w.length ≤ t+1) :
    ((speedup α β k).compile C).trace w t = C.trace w (t+k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    calc
      ((speedup α β (k+1)).compile C).trace w t =
          ((speedup α β k).compile C).trace w (t+1) := saveOne_trace _ _ t ready
      _ = C.trace w (t+1+k) := ih _ (by omega)
      _ = C.trace w (t+(k+1)) := by rw [Nat.add_right_comm t 1 k, Nat.add_assoc]

end CellularAutomata.UniformLocal
