import CellularAutomata.proofs.advice_theory.chunks.refresh

/-!
# Sampling a completed page

The trigger sees two bits: an epoch pulse and a mark at `m`.
The next positive boundary after the mark arms the shutter.
One boundary later it copies the old page during the reload.
-/

namespace CellularAutomata.Advice.Unary.Refresh

open UniformLocal.Pace.Packing Station Cursor

abbrev Shutter := Bool × Bool × Bool

def initial : Shutter := (false,false,false)

def advance (p : Shutter) (edge mark : Bool) : Shutter × Option Bool :=
  let fire := p.1 && edge
  ((true,(p.2.1 && !edge) || mark,if fire then p.2.1 else p.2.2),
    if fire then some p.2.2 else none)

def date (B m : ℕ) := (m/B+2)*B

def command (B m t : ℕ) :=
  if boundaryRow B t then some (decide (t = date B m)) else none

def control (B m t : ℕ) : Shutter :=
  (decide (0 < t),pending B m t,decide ((t-1)/B = m/B+1))

theorem start (B m : ℕ) : control B m 0 = initial := by simp [control,initial,pending]

variable {B : ℕ} (m : ℕ)

theorem clock (pos : 0 < B) (t : ℕ) :
    advance (control B m t) (pulse B t) (decide (t = m)) =
      (control B m (t+1),command B m t) := by
  have fire : (decide (0 < t) && pulse B t) = decide (boundaryRow B t) := by
    simp [boundaryRow,pulse]
  simp only [advance,control,fire,decide_eq_true_eq,command,decide_eq_true (Nat.succ_pos _),
    pending,Nat.add_sub_cancel]
  split
  next h =>
    have exactDiv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)
    have prev : (t-1)/B + 1 = t/B := by
      have d := Nat.succ_div_of_dvd (show B ∣ t-1+1 by
        rw [Nat.sub_add_cancel h.1]; exact Nat.dvd_of_mod_eq_zero h.2)
      rwa [Nat.sub_add_cancel h.1,eq_comm] at d
    have armed : (t-1)/B = m/B+1 ↔ t = date B m := by
      constructor
      · intro h
        rw [date,show m/B+2 = t/B by omega,exactDiv]
      · intro eq
        have d : t/B = m/B+2 := by rw [eq,date,Nat.mul_div_cancel _ pos]
        omega
    have hit := flash B m pos (t/B)
    rw [exactDiv] at hit
    simp [hit,armed]
  next h =>
    have same : (t-1)/B = t/B := by
      rcases Nat.eq_zero_or_pos t with rfl|more
      · rfl
      have d : ¬B ∣ t := fun hd => h ⟨more,Nat.dvd_iff_mod_eq_zero.mp hd⟩
      have p : ¬B ∣ t-1+1 := by rwa [Nat.sub_add_cancel more]
      have eq := Nat.succ_div_of_not_dvd p
      rw [Nat.sub_add_cancel more] at eq
      exact eq.symm
    simp [same]

theorem snap (pos : 0 < B) (t : ℕ) :
    command B m t = some true ↔ t = date B m := by
  by_cases eq : t = date B m
  · have on : boundaryRow B t := by rw [eq,date]; exact ⟨by positivity,by simp⟩
    rw [command,ite_eq_left on]; simp [eq]
  simp [command,eq]

end CellularAutomata.Advice.Unary.Refresh
