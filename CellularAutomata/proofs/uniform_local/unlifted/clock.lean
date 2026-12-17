import CellularAutomata.proofs.advice_theory.packet_restarts.signals

/-!
# A unary clock for the ends of shrinking intervals

The positive times `3^e - 3^i` have ternary digits `22…200…0`.
Feed the digit automaton its state at time `u` again at time `3*u`.
A signal sent right at `u` meets the half-speed mirror at `(2*u,u)`
and returns to zero at `3*u`.
-/

namespace CellularAutomata.UniformLocal.Unlifted

open CellAutomaton
open scoped Fin.CommRing

def Pulse (t : ℕ) := ∃ e i : ℕ, i < e ∧ t + 3^i = 3^e

theorem pulse_pos {t : ℕ} (h : Pulse t) : 0 < t := by
  obtain ⟨e,i,lt,eq⟩ := h
  have := Nat.pow_lt_pow_right (by decide : 1 < 3) lt
  omega

namespace Clock

private def Run (t : ℕ) := ∃ e : ℕ, t+1 = 3^e

private theorem run_step (t : ℕ) (pos : 0 < t) :
    Run t ↔ t%3 = 2 ∧ Run (t/3) := by
  constructor
  · rintro ⟨_|e,h⟩
    · simp at h;omega
    rw [pow_succ] at h
    exact ⟨by omega,e,by omega⟩
  · rintro ⟨_,e,h⟩
    exact ⟨e+1,by rw [pow_succ];omega⟩

private theorem pulse_step (t : ℕ) :
    Pulse t ↔ (t%3 = 2 ∧ Run (t/3)) ∨ (t%3 = 0 ∧ Pulse (t/3)) := by
  constructor
  · rintro ⟨_|e,i,lt,eq⟩
    · omega
    rw [pow_succ] at eq
    cases i with
    | zero =>
      rw [pow_zero] at eq
      exact .inl ⟨by omega,e,by omega⟩
    | succ i =>
      rw [pow_succ] at eq
      exact .inr ⟨by omega,e,i,by omega,by omega⟩
  · rintro (⟨_,e,h⟩|⟨_,e,i,lt,h⟩)
    · exact ⟨e+1,0,by omega,by rw [pow_succ,pow_zero];omega⟩
    · exact ⟨e+1,i+1,by omega,by rw [pow_succ,pow_succ];omega⟩

private abbrev Code := Bool × Bool

open Classical in
private noncomputable def code (t : ℕ) : Code := (decide (Run t),decide (Pulse t))

private def digit (a : Code) (d : Fin 3) : Code :=
  let full := decide (d.val = 2) && a.1
  (full,full || (decide (d.val = 0) && a.2))

private theorem recurrence (t : ℕ) (pos : 0 < t) :
    digit (code (t/3)) t = code t := by
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [digit,code,Fin.val_natCast,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  · exact (run_step t pos).symm
  · exact (pulse_step t).symm

private theorem initial : (true,false) = code 0 := by
  have full : Run 0 := ⟨0,rfl⟩
  have no : ¬ Pulse 0 := fun h => (pulse_pos h).false
  simp [code,full,no]

private structure Mirror where
  occupied : Bool
  first : Bool
  even : Bool
  odd : Bool
  deriving DecidableEq, Inhabited, Fintype

private structure Cell extends Mirror where
  phase : Fin 3
  memory : Code
  send : Code
  back : Code
  deriving DecidableEq, Inhabited, Fintype

private def origin (l c : Cell) := !l.occupied && c.occupied

private def tick (l c r : Cell) : Cell :=
  let phase := c.phase+1
  let back := if l.odd then l.send else r.back
  let memory := if phase.val = 0 then back else c.memory
  ⟨⟨c.occupied,false,l.odd,if c.first then origin l c else c.even⟩,
    phase,memory,if origin l c then digit memory phase else l.send,back⟩

def ca (α : Type) : CArtTransducer α Bool where
  Q := Cell
  embed a := ⟨⟨a.isSome,true,false,false⟩,0,(true,false),(true,false),default⟩
  δ := tick
  project c := c.send.2

variable {α : Type} (w : Word α) (ne : w ≠ [])

private abbrev state (t : ℕ) (p : ℤ) : Cell := (ca α).nextt w t p

private theorem step (t : ℕ) (p : ℤ) :
    state w (t+1) p = tick (state w t (p-1)) (state w t p) (state w t (p+1)) := by
  rw [state,nextt_succ,next_apply];rfl

private theorem tracks (t : ℕ) (p : ℤ) :
    (state w t p).occupied = (word_to_config w p).isSome ∧
    ((state w t p).first = true ↔ t = 0) ∧ (state w t p).phase = t := by
  induction t with
  | zero => exact ⟨rfl,iff_of_true rfl rfl,rfl⟩
  | succ t ih =>
    rw [step]
    exact ⟨ih.1,by simp [tick],by simp [tick,ih.2.2]⟩

include ne

private theorem at_origin (t : ℕ) (p : ℤ) :
    origin (state w t (p-1)) (state w t p) = true ↔ p = 0 := by
  have := List.length_pos_of_ne_nil ne
  rw [origin,(tracks w _ _).1,(tracks w _ _).1]
  simp only [word_to_config_apply]
  split_ifs <;> simp <;> omega

private theorem mirror (t : ℕ) (p : ℤ) :
    ((state w t p).even = true ↔ 0 < t ∧ (t:ℤ) = 2*p) ∧
    ((state w t p).odd = true ↔ 0 < t ∧ (t:ℤ) = 2*p+1) := by
  induction t generalizing p with
  | zero => exact ⟨by simp [state,ca,embed_config],by simp [state,ca,embed_config]⟩
  | succ t ih =>
    rw [step]
    simp only [tick,(ih (p-1)).2,(tracks w t p).2.1]
    split <;> simp only [at_origin w ne,(ih p).1] <;> omega

private theorem outgoing (u p : ℕ) :
    (state w (u+p) p).send = (state w u 0).send := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.add_succ,step]
    simp only [tick,at_origin w ne,ite_eq_right (show ¬(↑(p+1:ℕ):ℤ) = 0 by omega)]
    rw [show (↑(p+1:ℕ):ℤ)-1 = p by omega]
    exact ih

private theorem returning (u : ℕ) (pos : 0 < u) :
    (state w (3*u) 0).back = (state w u 0).send := by
  have go (j : ℕ) : (state w (2*u+j) ((u:ℤ)-j)).back = (state w u 0).send := by
    induction j with
    | zero =>
      obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*u ≠ 0 by omega)
      rw [Nat.add_zero,Int.natCast_zero,sub_zero,h,step]
      have odd := (mirror w ne k (u-1)).2.mpr (by omega)
      have hit : (state w (k+1) u).send = (state w u 0).send := by
        rw [show k+1 = u+u by omega,outgoing w ne]
      rw [step] at hit
      simp only [tick,at_origin w ne,ite_eq_right (show ¬(u:ℤ) = 0 by omega)] at hit
      simpa only [tick,odd,ite_true] using hit
    | succ j ih =>
      rw [Nat.add_succ,step]
      simp only [tick,(mirror w ne _ _).2,ite_eq_right
        (show ¬(0 < 2*u+j ∧ (↑(2*u+j:ℕ):ℤ) = 2*((u:ℤ)-↑(j+1:ℕ)-1)+1) by omega),
        show (u:ℤ)-↑(j+1:ℕ)+1 = (u:ℤ)-j by omega]
      exact ih
  simpa only [show 2*u+u = 3*u by omega,sub_self] using go u

private theorem stream (t : ℕ) :
    (state w t 0).memory = code (t/3) ∧ (state w t 0).send = code t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => exact ⟨initial,initial⟩
    | succ t =>
      have memory : (state w (t+1) 0).memory = code ((t+1)/3) := by
        have eq : (state w (t+1) 0).memory = if (state w (t+1) 0).phase.val = 0
            then (state w (t+1) 0).back else (state w t 0).memory := by rw [step];rfl
        rw [eq,(tracks w _ _).2.2,Fin.val_natCast]
        split
        · conv_lhs => rw [show t+1 = 3*((t+1)/3) by omega]
          rw [returning w ne _ (by omega)]
          exact (ih _ (by omega)).2
        · rw [(ih t (by omega)).1,show t/3 = (t+1)/3 by omega]
      refine ⟨memory,?_⟩
      rw [← recurrence (t+1) (by omega),← memory,← (tracks w (t+1) 0).2.2,step]
      simp only [tick,at_origin w ne,ite_true]

theorem emits (t : ℕ) : (ca α).trace w t = true ↔ Pulse t := by
  change (state w t 0).send.2 = true ↔ _
  rw [(stream w ne t).2]
  simp [code]

end Clock
end CellularAutomata.UniformLocal.Unlifted
