import CellularAutomata.proofs.advice_theory.packet_restarts.timing

/-!
# Finite-state implementation of the adaptive boundaries

Only the held packet, the ordinary raw diagonal and the left edge are
observed. In particular neither the time function nor the choice of the
next boundary is supplied to the program.
-/

namespace CellularAutomata.PacketRestarts

open CellAutomaton LocalHorizon
open scoped Fin.CommRing

namespace Signals

set_option synthInstance.maxSize 256 in
private structure Bits where
  fast : Option (Fin 3)
  slow : Bool
  waiting : Bool
  ready : Bool
  crossed : Bool
  missed : Bool
  first : Bool
  deriving DecidableEq, Fintype, Inhabited

private instance : Alphabet Bits where

private def emit (s : Bits) : Option (Fin 3) × Bool :=
  if s.missed then (s.fast,s.slow)
  else if s.crossed && s.ready && s.slow then (s.fast.map (·+1),true)
  else (none,false)

private def step (l c : Bits) (first data ray : Bool) : Bits :=
  let f := if first then some 0 else (emit l).1
  ⟨f,first || c.waiting,!first && (emit l).2,data && (first || l.ready),
    c.crossed || ray,c.missed || (ray && f.isNone),first⟩

private def listen (color : Fin 3) (s : Bits) :=
  s.crossed && (s.first || (!s.missed && decide (s.fast = some color)))

private def bits (S : Schedule) (t p : ℕ) : Bits :=
  let v := S.pulse p
  ⟨if v.fast ≤ t then some v.color else none,decide (v.slow ≤ t),
    decide (p ≠ 0 ∧ v.slow ≤ t+1),decide (S.ready p ≤ t),decide (S.clock p ≤ t),
    decide (S.clock p ≤ t ∧ S.clock p < v.fast),decide (p = 0 ∧ 1 ≤ t)⟩

variable (S : Schedule)

private theorem clock_pos (p) : 0 < S.clock p := by
  have := S.width
  have := S.startup
  unfold Schedule.clock
  omega

private theorem zero (p) : bits S 0 p = ⟨none,false,false,false,false,false,false⟩ := by
  have := clock_pos S p
  cases p with
  | zero => simp [bits,Schedule.pulse,Schedule.ready,this.ne']
  | succ p => simp [bits,Schedule.pulse,Schedule.ready,this.ne']

private theorem emission (t p : ℕ) :
    emit (bits S t p) =
      let v := S.send p (S.pulse p)
      (if v.fast ≤ t then some v.color else none,decide (v.slow ≤ t)) := by
  have := S.ordered p
  by_cases early : (S.pulse p).fast ≤ S.clock p
  · simp [emit,bits,Schedule.send,early,not_lt.mpr early]
    split <;> split_ifs <;> first | omega | simp_all
  · simp [emit,bits,Schedule.send,early,not_le.mp early]
    by_cases crossed : S.clock p ≤ t
    · simp [crossed]
    · simp [crossed,show ¬ (S.pulse p).fast ≤ t by omega,
        show ¬(S.pulse p).slow ≤ t by omega]

private theorem root (t : ℕ) (l : Bits) :
    step l (bits S t 0) true (decide (S.time 0 ≤ t+1)) (decide (S.clock 0 = t+1)) =
      bits S (t+1) 0 := by
  have := clock_pos S 0
  simp [step,bits,Schedule.pulse,Schedule.ready]
  repeat' first | constructor | apply Bool.eq_iff_iff.mpr
  all_goals simp; omega

private theorem away (t p : ℕ) :
    step (bits S t p) (bits S t (p+1)) false (decide (S.time (p+1) ≤ t+1))
      (decide (S.clock (p+1) = t+1)) = bits S (t+1) (p+1) := by
  rw [step,emission]
  simp only [bits,Schedule.pulse,Schedule.ready]
  simp [apply_ite Option.isNone]
  repeat' first | constructor | apply Bool.eq_iff_iff.mpr
  all_goals simp; omega

private theorem listens (c : Fin 3) (p t : ℕ) :
    listen c (bits S t p) = true ↔ S.clock p ≤ t ∧ S.Flag c p := by
  have := clock_pos S p
  simp only [listen,bits,Schedule.Flag,Schedule.Active,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  split <;> simp <;> grind

variable {α Γ : Type} [Alphabet α]

private def track (Q κ : ℕ) (hq : 16 ≤ Q) (C : Source α Γ Q) :=
  letI : NeZero Q := ⟨by omega⟩
  ({ C with project := fun s => ((C.project s).isSome,s) } :
    CArtTransducer α (Bool × C.Q)) ⨂ (Normalize.raw Q κ (by omega) α).map_project Option.isSome

def ca (Q κ : ℕ) (hq : 16 ≤ Q) (C : Source α Γ Q) (c : Fin 3) :
    CArtTransducer α (Option C.Q) :=
  let T := track Q κ hq C
  { Q := T.Q × Option α × Bits
    embed x := (T.embed x,x,⟨none,false,false,false,false,false,false⟩)
    δ l m r :=
      let x := T.δ l.1 m.1 r.1
      (x,m.2.1,step l.2.2 m.2.2 (l.2.1.isNone && m.2.1.isSome)
        (T.project x).1.1 (T.project x).2)
    project x := if listen c x.2.2 then some (T.project x.1).1.2 else none }

variable {Q κ : ℕ} (hq : 16 ≤ Q) (C : Source α Γ Q) (c : Fin 3)

private theorem tracks (w : Word α) (t : ℕ) (p : ℤ) :
    ((ca Q κ hq C c).nextt w t p).1 = (track Q κ hq C).nextt w t p ∧
    ((ca Q κ hq C c).nextt w t p).2.1 = word_to_config w p := by
  induction t generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    refine ⟨?_,(ih p).2⟩
    change (track Q κ hq C).δ _ _ _ = _
    rw [(ih _).1,(ih _).1,(ih _).1]

variable {D : ℕ} {w : Word α} {y : Word Γ} (hκ : Q ≤ κ)
  (h : Ready D κ C w y)

def schedule {α Γ : Type} {Q κ D : ℕ} {C : Source α Γ Q} {w : Word α} {y : Word Γ}
    (hq : 16 ≤ Q) (hκ : Q ≤ κ) (h : Ready D κ C w y) : Schedule :=
  ⟨Q,κ,hq,hκ,h.time⟩

private theorem track_at (ne : w ≠ []) (t p : ℕ) :
    let x := (track Q κ hq C).comp w t p
    let A := schedule hq hκ h
    x.1.1 = decide (A.time p ≤ t) ∧ x.2 = decide (A.clock p = t) ∧
      x.1.2 = C.nextt w t p := by
  let _ : NeZero Q := ⟨by omega⟩
  simp only [track,ca_zip_comp,comp_of_map_project,Normalize.raw_spec κ (by omega) hκ w ne]
  refine ⟨?_,?_,rfl⟩
  · change (C.comp w t p).isSome = decide (h.time p ≤ t)
    rw [h.held]; split <;> simp_all
  · simp [schedule,Schedule.clock,apply_ite Option.isSome,eq_comm]

private theorem run (ne : w ≠ []) (t p : ℕ) :
    ((ca Q κ hq C c).nextt w t p).2.2 = bits (schedule hq hκ h) t p := by
  induction t generalizing p with
  | zero => rw [zero]; rfl
  | succ t ih =>
    let T := track Q κ hq C
    rw [nextt_succ,next_apply]
    change step _ _ _ (T.project (T.δ _ _ _)).1.1 (T.project (T.δ _ _ _)).2 = _
    simp only [(tracks hq C c w t _).1,(tracks hq C c w t _).2,Skew.edge w ne,ih]
    have pair := track_at hq C hκ h ne (t+1) p
    simp only [comp_apply,nextt_succ,next_apply] at pair
    unfold T
    rw [pair.1,pair.2.1]
    cases p with
    | zero => exact root _ _ _
    | succ p =>
      rw [show (↑(p+1 : ℕ):ℤ)-1 = ↑p by omega,ih]
      exact away _ _ _

open Classical in
theorem spec (ne : w ≠ []) (t p : ℕ) :
    let A := schedule hq hκ h
    (ca Q κ hq C c).comp w t p =
      if A.clock p ≤ t ∧ A.Flag c p then some (C.nextt w t p) else none := by
  let A := schedule hq hκ h
  let state := (ca Q κ hq C c).nextt w t p
  change (if listen c state.2.2 then some ((track Q κ hq C).project state.1).1.2 else none) = _
  unfold state
  rw [run hq C c hκ h ne,(tracks _ _ _ _ _ _).1]
  rw [← comp_apply,(track_at hq C hκ h ne t p).2.2]
  simp only [listens]

/-- The readiness track alone gives an in-order release, at least one
tick after the previous position. -/
def ordered (κ : ℕ) : Source α Γ Q :=
  { ca Q κ hq C 0 with project := fun s =>
      if s.2.2.ready then C.project ((track Q κ hq C).project s.1).1.2 else none }

theorem ordered_spec (ne : w ≠ []) (t p : ℕ) :
    (ordered hq C κ).comp w t p =
      if (schedule hq hκ h).ready p ≤ t then
        some (SpeedupKx.compress Q (word_to_config y) p) else none := by
  let A := schedule hq hκ h
  let s := (ca Q κ hq C 0).nextt w t p
  change (if s.2.2.ready then C.project ((track Q κ hq C).project s.1).1.2 else none) = _
  unfold s
  rw [run hq C 0 hκ h ne,(tracks _ _ _ _ _ _).1]
  rw [← comp_apply,(track_at hq C hκ h ne t p).2.2]
  change (if decide (A.ready p ≤ t) then C.comp w t p else none) = _
  rw [h.held]
  simp only [decide_eq_true_eq]
  split
  next ht => rw [ite_eq_left (show h.time p ≤ t from (A.available (le_refl p)).trans ht)]
  · rfl

end Signals
end CellularAutomata.PacketRestarts
