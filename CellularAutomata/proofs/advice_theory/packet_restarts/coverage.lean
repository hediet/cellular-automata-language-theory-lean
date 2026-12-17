import CellularAutomata.proofs.advice_theory.packet_restarts.timing
import CellularAutomata.proofs.advice_theory.fractional.rt_cut

/-!
# Every packet fits in one of three overlapping fields

For successive boundaries `a < b < c < d`, packets in `[a,b)` have
completed by the diagonal at `c`. Both `d-c` and the remaining input
beyond `c` pay for a fixed fraction of `c-a` (up to constants). Thus a
single band works even for the last, possibly truncated, field. Small
exceptions are sampled on a diagonal with a larger constant delay.
-/

namespace CellularAutomata.PacketRestarts.Schedule

open Fractional

variable {S : Schedule} {n a b c d : ℕ}

def Budget (S : Schedule) (n : ℕ) : Prop :=
  ∀ p, S.Q*p < n → S.Q*(S.time p+p)+8*n ≤ S.Q*(n+S.κ)+8*(S.Q*p)

theorem Budget.ready (h : S.Budget n) (p : ℕ) (hp : S.Q*p < n) :
    S.Q*(S.ready p+p)+8*n ≤ S.Q*(n+S.κ)+8*(S.Q*p) := by
  have := S.width
  have := S.startup
  induction p with
  | zero =>
    rw [Schedule.ready]
    rcases le_total 1 (S.time 0) with le|le
    · rw [max_eq_left le]; exact h _ hp
    rw [max_eq_right le]
    nlinarith
  | succ p ih =>
    have prev := ih (by rw [Nat.mul_succ] at hp; omega)
    rw [Schedule.ready]
    rcases le_total (S.ready p+1) (S.time (p+1)) with le|le
    · rw [max_eq_left le]; exact h _ hp
    rw [max_eq_right le]
    nlinarith only [prev,Nat.zero_le S.Q]

private theorem headroom (h : S.Budget n) (ha : S.Q*a < n) :
    S.Q*S.ready a+8*(n-S.Q*a) ≤ S.Q*(S.clock a+(n-S.Q*a)) := by
  have eq : S.clock a+(n-S.Q*a)+a = n+S.κ := by have := S.cone a; omega
  have le := h.ready _ ha
  rw [← eq,Nat.mul_add S.Q (S.ready a),Nat.mul_add S.Q (_ + _) a] at le
  omega

private theorem spare (h : S.Budget n) (ha : S.Q*a < n) :
    S.ready a ≤ S.clock a+(n-S.Q*a) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < S.Q by have := S.width; omega)
  exact (Nat.le_add_right ..).trans (headroom h ha)

private def Buffered (S : Schedule) (n a : ℕ) :=
  2*(S.pulse a).slow ≤ 2*S.clock a+(n-S.Q*a)+6*S.Q

private theorem growth (h : S.Budget n) (g : S.Gap a b) (ha : S.Q*a < n)
    (slow : Buffered S n a) :
    S.Q*(b-a)+2*(b-a) ≤ n-S.Q*a+6*S.Q := by
  let m := n-S.Q*a
  have hq := S.width
  have bound : (S.Q+2)*S.launch a + 2*(m+4*S.Q) ≤
      (S.Q+2)*S.clock a + S.Q*(m+4*S.Q) := by
    have extra := Nat.mul_le_mul_right m hq
    have large := Nat.mul_le_mul_right S.Q hq
    rw [launch]
    rcases le_total (S.pulse a).slow (S.ready a) with le|le
    · rw [max_eq_right le]
      rcases le_total (S.clock a) (S.ready a) with lt|lt
      · rw [max_eq_right lt]
        dsimp [m] at *
        nlinarith only [headroom h ha,spare h ha,large]
      rw [max_eq_left lt]
      nlinarith only [extra,large,Nat.zero_le m,Nat.zero_le S.Q]
    rw [max_eq_left le]
    rcases le_total (S.clock a) (S.pulse a).slow with lt|lt
    · rw [max_eq_right lt]
      change 2*(S.pulse a).slow ≤ 2*S.clock a+m+6*S.Q at slow
      nlinarith only [Nat.mul_le_mul_left (S.Q+2) slow,extra,large,Nat.zero_le m,Nat.zero_le S.Q]
    rw [max_eq_left lt]
    nlinarith only [extra,large,Nat.zero_le m,Nat.zero_le S.Q]
  have step : S.Q*(b-a)+S.clock a ≤ S.launch a+2*(b-a)+S.Q := by
    have := S.cone a
    have := S.cone b
    have := g.close
    have := g.lt
    have := Nat.mul_le_mul_left S.Q g.lt.le
    rw [Nat.mul_sub]
    omega
  have room := Nat.mul_le_mul_right S.Q hq
  apply Nat.le_of_mul_le_mul_left _ (show 0 < S.Q-2 by omega)
  have l : (S.Q-2+2)*(S.Q*(b-a)+2*(b-a)) = S.Q*(S.Q*(b-a)+2*(b-a)) := by
    rw [Nat.sub_add_cancel (by omega)]
  have r : (S.Q-2+2)*(m+6*S.Q) = S.Q*(m+6*S.Q) := by rw [Nat.sub_add_cancel (by omega)]
  change _ ≤ _ * (m+6*S.Q)
  nlinarith only [Nat.mul_le_mul_left (S.Q+2) step,bound,l,r,room,Nat.zero_le S.Q]

private theorem buffer (h : S.Budget n) (active : S.Active a) (ha : S.Q*a < n) :
    Buffered S n a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases zero : a = 0
    · have := S.width
      simp [Buffered,zero,pulse]; omega
    obtain ⟨j,g⟩ := previous active (by omega)
    have le := Nat.mul_le_mul_left S.Q g.lt.le
    have fit := growth h g (le.trans_lt ha) (ih j g.lt g.first (le.trans_lt ha))
    rw [Nat.mul_sub] at fit
    have := g.slow
    unfold Buffered
    omega

def factor (Q : ℕ) := Q*(Q+1)

def band (Q : ℕ) := RTCut.outer (factor Q+1)

private def short (Q K : ℕ) :=
  factor Q*(6*Q)+Q*Q+(factor Q+2)*K+(band Q).grid.start+1

def delay (Q K : ℕ) := factor Q*(short Q K+6*Q)+Q*Q+Q*(6*Q)

private theorem span (g : S.Gap a b) (f : S.Gap b c) (h : S.Gap c d)
    (budget : S.Budget n) (hb : S.Q*b < n) :
    S.Q*(c-a) ≤ factor S.Q*(min (n-S.Q*c) (S.Q*(d-c))+6*S.Q)+S.Q*S.Q := by
  have prev := growth budget f hb (buffer budget f.first hb)
  have bc := Nat.mul_le_mul_left S.Q f.lt.le
  rw [Nat.mul_sub] at prev
  have y : c-b ≤ min (n-S.Q*c) (S.Q*(d-c))+6*S.Q := by
    have := f.shrink h
    omega
  have x := g.shrink f
  have := g.lt
  have := f.lt
  rw [show c-a = b-a+(c-b) by omega,factor]
  nlinarith only [Nat.mul_le_mul_left S.Q x,Nat.mul_le_mul_left (S.Q*(S.Q+1)) y]

/-- The local replay starts at time `K`. The same band and fallback
delay are independent of the word and of the actual release times. -/
theorem cover (budget : S.Budget n) (K p : ℕ) (hp : S.Q*p < n) :
    S.time p ≤ S.clock p+delay S.Q K ∨
    ∃ a d, a ≤ p ∧ p < d ∧ S.Active a ∧
      (∀ i, a < i → i < d → ¬ S.Flag (S.pulse a).color i) ∧
      ∀ l ≥ min (n-S.Q*a) (S.Q*(d-a)),
        K+S.Q*(p-a) < (band S.Q).selector.lengths l ∧
        K+S.time p+p < S.κ+S.Q*a+(band S.Q).selector.lengths l := by
  obtain ⟨a,b,g,lo,hi⟩ := S.across p
  have ap := Nat.mul_le_mul_left S.Q lo
  have ab := Nat.mul_le_mul_left S.Q g.lt.le
  have ha := ap.trans_lt hp
  by_cases hb : S.Q*b < n
  case neg =>
    left
    have fit := growth budget g ha (buffer budget g.first ha)
    rw [Nat.mul_sub] at fit
    have := Nat.mul_le_mul_left S.Q (show b-a ≤ 6*S.Q by omega)
    rw [Nat.mul_sub] at this
    have := spare budget hp
    have := S.available (le_refl p)
    unfold delay
    omega
  obtain ⟨c,f⟩ := next g.last
  obtain ⟨d,h⟩ := next f.last
  let m := S.Q*(c-a)
  let z := min (n-S.Q*c) (S.Q*(d-c))
  have size : m ≤ factor S.Q*(z+6*S.Q)+S.Q*S.Q := span g f h budget hb
  have ac := Nat.mul_le_mul_left S.Q (g.lt.trans f.lt).le
  have pc := Nat.mul_le_mul_left S.Q (hi.trans f.lt).le
  have done := f.finished hi.le
  have eq : S.Q*c = S.Q*a+m := by unfold m; rw [Nat.mul_sub]; omega
  by_cases big : short S.Q K ≤ z
  case neg =>
    left
    have := Nat.mul_le_mul_left (factor S.Q) (show z+6*S.Q ≤ short S.Q K+6*S.Q by omega)
    have := S.cone p
    unfold delay
    omega
  refine .inr ⟨a,d,lo,(hi.trans f.lt).trans h.lt,g.first,g.spaced f h,?_⟩
  intro l hl
  have cd := Nat.mul_le_mul_left S.Q h.lt.le
  have enough : m+z ≤ l := by
    have pos : 0 < z := by unfold short at big; omega
    rw [Nat.mul_sub] at hl
    unfold z at *
    rw [Nat.mul_sub] at pos ⊢
    omega
  have inside : K+m < (band S.Q).selector.lengths l := by
    unfold short at big
    apply RTCut.inside (show (band S.Q).grid.start ≤ l by omega)
    rw [Nat.mul_add] at size
    have scale := Nat.mul_le_mul_left (factor S.Q+1) enough
    have slack : m+(factor S.Q+2)*K ≤ (factor S.Q+1)*z := by
      rw [Nat.succ_mul (factor S.Q) z]; omega
    nlinarith only [scale,slack]
  rw [Nat.mul_sub]
  omega

end CellularAutomata.PacketRestarts.Schedule
