import CellularAutomata.proofs.advice_theory.intervals.block

namespace CellularAutomata.Intervals

open CellAutomaton MarkedPrefix LocalHorizon AsyncHalfLine
namespace Strip

variable {α β : Type} [Alphabet α] {q : ℕ} [NeZero q]

def arrival (q p : ℕ) := q+(q-1)*p

private def feed (α : Type) [Alphabet α] (hq : 2 ≤ q) :
    CArtTransducer (Letter α) (Option (Block α q)) :=
  (Normalize.raw q q hq (Letter α)).map_project
    (Option.map fun packet j => (packet j).join)

private theorem feed_spec (hq : 2 ≤ q) (w : Word (Letter α)) (hne : w ≠ []) (p t : ℕ) :
    (feed α hq).comp w t p =
      if t = arrival q p then some (block q w p) else none := by
  rw [feed,comp_of_map_project,Normalize.raw_spec q hq le_rfl w hne]
  unfold arrival
  split
  · apply congrArg some
    funext i
    change (word_to_config w ((p:ℤ)*q+i)).join = _
    rw [show (p:ℤ)*q+i = ↑(p*q+i.val : ℕ) by push_cast; rfl]
    unfold block
    by_cases hi : p*q+i.val < w.length
    · rw [word_to_config_natcast_eq hi,List.getElem?_eq_getElem hi]
    rw [List.getElem?_eq_none (by omega : w.length ≤ p*q+i.val)]
    unfold word_to_config
    split <;> first | rfl | omega
  · rfl

private def control (α : Type) [Alphabet α] (hq : 2 ≤ q) :
    CArtTransducer (Letter α) (Option (Block α q) × Bool) :=
  let C := feed α hq
  { PacketJoin.C C C with project := fun s => (s.latch1,(C.project s.controller1).isSome) }

private theorem control_spec (hq : 2 ≤ q) (w : Word (Letter α)) (hne : w ≠ []) (p t : ℕ) :
    (control α hq).comp w t p =
      (if arrival q p ≤ t then some (block q w p) else none,decide (t = arrival q p)) := by
  let C := feed α hq
  let s := (PacketJoin.C C C).nextt w t p
  change (s.latch1,(C.project s.controller1).isSome) = _
  unfold s C
  rw [PacketJoin.latch1_spec_at _ _ _ _ _ _ (feed_spec hq w hne p),
    PacketJoin.controller1_spec]
  change (_,((feed α hq).comp w t p).isSome) = _
  rw [feed_spec hq w hne]
  split_ifs <;> simp_all

variable (C : CellAutomaton (Fin q → Option α) β)

def dead := C.embed (fun _ => none)
def lastSlot (q : ℕ) [NeZero q] : Fin q := ⟨q-1,by have := NeZero.pos q; omega⟩

/-- Within one packet every lane simulates the interval containing it.
Across an edge only the two touching lanes can belong to a common interval. -/
private def advance (signal : Option (Block α q) × Bool)
    (L X R : Fin q → State C.Q) (i : Fin q) : State C.Q :=
  match signal.1 with
  | none => none
  | some B => FiniteStrip.step C.δ (dead C) (left B i) (right B i)
      (if signal.2 then some (C.embed (slice B i)) else none)
      (L (lastSlot q)) (X i) (R 0)

def engine (hq : 2 ≤ q) :
    CArtTransducer (Letter α) (Option (Block α q) × (Fin q → State C.Q)) :=
  let D := control α hq
  { Q := D.Q × (Fin q → State C.Q)
    embed := fun x => (D.embed x,fun _ => none)
    δ := fun l c r =>
      let d := D.δ l.1 c.1 r.1
      (d,advance C (D.project d) l.2 c.2 r.2)
    project := fun s => ((D.project s.1).1,s.2) }

variable (hq : 2 ≤ q) {w : Word (Letter α)} (hne : w ≠ [])

private theorem control_track (w : Word (Letter α)) (t : ℕ) (z : ℤ) :
    ((engine C hq).nextt w t z).1 = (control α hq).nextt w t z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    change (control α hq).δ ((engine C hq).nextt w t (z-1)).1
      ((engine C hq).nextt w t z).1 ((engine C hq).nextt w t (z+1)).1 = _
    rw [ih,ih,ih]

include hne in
theorem header (t p : ℕ) :
    ((engine C hq).comp w t p).1 =
      if arrival q p ≤ t then some (block q w p) else none := by
  change ((control α hq).project ((engine C hq).nextt w t p).1).1 = _
  rw [control_track]
  exact congrArg Prod.fst (control_spec hq w hne p t)

include hne in
private theorem update (t p : ℕ) :
    ((engine C hq).nextt w (t+1) p).2 =
      advance C (if arrival q p ≤ t+1 then some (block q w p) else none,
        decide (t+1 = arrival q p))
        ((engine C hq).nextt w t ((p:ℤ)-1)).2
        ((engine C hq).nextt w t p).2
        ((engine C hq).nextt w t ((p:ℤ)+1)).2 := by
  rw [← control_spec hq w hne p (t+1)]
  change _ = advance C ((control α hq).project ((control α hq).nextt w (t+1) p)) _ _ _
  rw [← control_track C hq,nextt_succ,next_apply]
  rfl

structure Cover (q l m a M : ℕ) : Prop where
  first : a*q ≤ l
  first' : l < a*q+q
  final : l+m ≤ (a+M)*q
  final' : (a+M)*q < l+m+q

def initial (u : Word α) (l a : ℕ) : Config C.Q :=
  C.embed_config (SpeedupKx.compress q (shifted u l a q))

def release (q a r : ℕ) := arrival q (a+r)

include hne in
theorem lane {u : Word α} {l a M : ℕ} (s : Segment w l u)
    (cover : Cover q l u.length a M) (t r : ℕ) (i : Fin q) (hr : r < M)
    (lo : l ≤ (a+r)*q+i.val) (hi : (a+r)*q+i.val < l+u.length) :
    ((engine C hq).nextt w t (↑(a+r : ℕ))).2 i =
      FiniteStrip.run C.δ (dead C) M (release q a)
        (fun z : ℕ => initial C u l a z) t r := by
  induction t generalizing r i with
  | zero =>
    rw [FiniteStrip.run_before_release _ _ _ _ _ _ _ (by unfold release arrival; omega)]
    rfl
  | succ t ih =>
    rw [update C hq hne]
    by_cases h : arrival q (a+r) ≤ t+1
    · rw [ite_eq_left h]
      obtain ⟨hl,hr'⟩ := s.edges i lo hi
      have first : (a+r)*q ≤ l ↔ r = 0 := by
        have := cover.first
        have := cover.first'
        rw [Nat.add_mul]
        constructor
        · intro le; by_contra! ne
          have := Nat.mul_le_mul_right q (show 1 ≤ r by omega)
          omega
        · rintro rfl; simp; assumption
      have final : l+u.length ≤ (a+r)*q+q ↔ r+1 = M := by
        have := cover.final
        have := cover.final'
        constructor
        · intro le; by_contra! ne
          have hm := Nat.mul_le_mul_right q (show a+r+2 ≤ a+M by omega)
          rw [Nat.add_mul (a+r) 2] at hm
          omega
        · rintro rfl
          rw [← Nat.add_assoc, Nat.succ_mul] at *
          assumption
      simp only [first,final] at hl hr'
      simp only [advance,hl,hr',s.slice_eq i a r lo hi,decide_eq_true_eq]
      rw [FiniteStrip.run]
      apply FiniteStrip.step_congr_boundaries
      · exact ih r i hr lo hi
      · intro hb
        have nz : r ≠ 0 := by simpa using hb
        have eq : (a+(r-1))*q+q = (a+r)*q := by
          rw [← Nat.succ_mul,show (a+(r-1)).succ = a+r by omega]
        have := mt first.mp nz
        rw [show (↑(a+r : ℕ) : ℤ)-1 = ↑(a+(r-1) : ℕ) by omega]
        exact ih (r-1) (lastSlot q) (by omega) (by unfold lastSlot;dsimp;omega)
          (by unfold lastSlot;dsimp;omega)
      · intro hb
        have ne : r+1 ≠ M := by simpa using hb
        have := mt final.mp ne
        rw [ite_eq_right ne,show (↑(a+r : ℕ) : ℤ)+1 = ↑(a+(r+1) : ℕ) by omega]
        apply ih (r+1) 0 (by omega) <;> rw [← Nat.add_assoc,Nat.succ_mul] <;> simp <;> omega
    · rw [ite_eq_right h,FiniteStrip.run_before_release _ _ _ _ _ _ _ (by exact Nat.lt_of_not_ge h)]
      rfl

end Strip
end CellularAutomata.Intervals
