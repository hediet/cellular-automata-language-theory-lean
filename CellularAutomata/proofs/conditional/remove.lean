import CellularAutomata.proofs.conditional.powers
import CellularAutomata.proofs.advice_theory.fractional.unaligned
import CellularAutomata.proofs.advice_theory.rt_closed.with_left_neighbor
import CellularAutomata.proofs.advice_theory.rt_closed.of_zip

/-!
# Removing patterned headers

Use the same fractional grid for all segment boundaries. Changing its
endpoint multiplier does not change the winning trigger. Consequently
one finite vector of eliminable prefix masks supplies the comparisons
needed to decode every block, with no marker at the exact middle.
-/

namespace CellularAutomata.Separation.Header.Pattern

open Fractional

variable {α : Type} [Alphabet α]

private def scale (D : ℕ) := 4*(D+2)

private def grid (D a : ℕ) (ha : a ≤ D) : Grid where
  K := 1
  A := max 1 a
  B := scale D
  g := Nat.log 2 (scale D) + 1
  posK := by decide
  posA := by omega
  posG := Nat.succ_pos _
  before := by unfold scale; omega
  separated := (Nat.lt_pow_succ_log_self Nat.one_lt_two (scale D)).trans_le
    (Nat.le_mul_of_pos_left _ (by omega))

private def units (D n : ℕ) :=
  let clock := grid D 0 (Nat.zero_le D)
  clock.digit n * clock.base^(clock.epoch n)

private theorem bounds (D n : ℕ) (hn : scale D ≤ n) :
    0 < units D n ∧ scale D * units D n ≤ n ∧ n < 2 * scale D * units D n := by
  let clock := grid D 0 (Nat.zero_le D)
  have start : clock.start ≤ n := by simpa [clock, Grid.start, grid] using hn
  have digit : 1 ≤ clock.digit n := (clock.digit_bounds start).1
  have pos : 0 < clock.base := Nat.zero_lt_one.trans clock.base_gt
  have lo := clock.trigger_bounds n
  refine ⟨Nat.mul_pos digit (pow_pos pos _), lo.1, lo.2.trans_le ?_⟩
  change scale D * ((clock.digit n+1)*clock.base^_) ≤
    2 * scale D * (clock.digit n * clock.base^_)
  calc
    _ ≤ scale D * ((2 * clock.digit n) * clock.base^(clock.epoch n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

private def sensor (α : Type) (G : Grid) :=
  (mask G.selector α).compose (Advice.with_left_neighbor Bool)

private noncomputable def sensorClosed (G : Grid) : (sensor α G).rt_closed :=
  Advice.rt_closed_compose_rt_closed _ _ (maskClosed (G.markerTwoStage α).rt_closed)
    (Advice.with_left_neighbor_rt_closed Bool)

private def flags (p h : ℕ) :=
  (decide (p < h), if 0 < p then some (decide (p ≤ h)) else none)

omit [Alphabet α] in
private theorem sensor_entry (G : Grid) (w : Word α) {p : ℕ} (hp : p < w.length) :
    (sensor α G w)[p]'(by simpa using hp) = flags p (G.selector w.length) := by
  let bits := mask G.selector α w
  have get (j : ℕ) (hj : j < w.length) : bits[j]! = decide (j < G.selector w.length) := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [bits] using hj)]
    exact mask_entry _ w j hj
  change (Advice.with_left_neighbor Bool bits)[p]'(by simpa [bits] using hp) = _
  simp only [Advice.with_left_neighbor, List.getElem_map, List.getElem_range, get p hp, flags]
  split
  · rw [get _ (by omega), decide_eq_decide.mpr (show p-1 < _ ↔ p ≤ G.selector w.length by omega)]
  · rfl

private theorem comparisons {D a n n' p q : ℕ} (ha : a ≤ D)
    (hn : scale D ≤ n) (hn' : scale D ≤ n')
    (same : flags p ((grid D a ha).selector n) = flags q ((grid D a ha).selector n')) :
    (p < a*units D n ↔ q < a*units D n') ∧ (p = a*units D n ↔ q = a*units D n') := by
  have atZero : p = 0 ↔ q = 0 := by
    have := congrArg (fun x => x.2.isSome) same
    cases p <;> cases q <;> simp [flags] at this ⊢
  by_cases zero : a = 0
  · simpa [zero] using atZero
  · have cut (x : ℕ) (hx : scale D ≤ x) : (grid D a ha).selector x = a*units D x := by
      rw [Grid.selector_eq (hn := by simpa [Grid.start, grid] using hx), Grid.point]
      change max 1 a * units D x = _
      rw [max_eq_right (by omega)]
    rw [cut n hn, cut n' hn'] at same
    have early := congrArg Prod.fst same
    have past := congrArg (fun x => x.2.getD true) same
    simp only [flags, decide_eq_decide] at early past
    split_ifs at past <;> simp at past <;> omega

private structure Bank (α : Type) [Alphabet α] (D e : ℕ) where
  Γ : Type
  [alphabet : Alphabet Γ]
  tags : Advice α Γ
  closed : tags.rt_closed
  compare : ∀ (w v : Word α), scale D ≤ w.length → scale D ≤ v.length →
    ∀ (p q : ℕ) (hp : p < w.length) (hq : q < v.length),
      (tags w)[p]'(by simpa using hp) = (tags v)[q]'(by simpa using hq) →
      Same e (units D w.length) (units D v.length) p q

attribute [instance] Bank.alphabet

private noncomputable def bank (α : Type) [Alphabet α] (D e : ℕ) (he : e ≤ D) :
    Bank α D e := by
  induction e with
  | zero =>
    refine ⟨_, sensor α (grid D 0 he), sensorClosed _, ?_⟩
    intro w v hw hv p q hp hq same a ha
    have : a = 0 := by omega
    subst a
    rw [sensor_entry _ w hp, sensor_entry _ v hq] at same
    exact comparisons he hw hv same
  | succ e ih =>
    let previous := ih (by omega)
    let G := grid D (e+1) he
    refine ⟨_, previous.tags.zip (sensor α G),
      Advice.rt_closed_zip _ _ previous.closed (sensorClosed G), ?_⟩
    intro w v hw hv p q hp hq same a ha
    simp only [Advice.zip, List.getElem_zip, Prod.mk.injEq] at same
    rcases Nat.lt_or_eq_of_le ha with lo | eq
    · exact previous.compare w v hw hv p q hp hq same.1 a (by omega)
    · subst a
      have hit := same.2
      rw [sensor_entry _ w hp, sensor_entry _ v hq] at hit
      exact comparisons he hw hv hit

private theorem room {D n k c : ℕ} (hn : scale D ≤ n) (hk : 2 ≤ k) (hc : c < k) :
    2*(D*(k*units D n)+c) ≤ (k-1)*(n-1) := by
  have ⟨pos, small, _⟩ := bounds D n hn
  unfold scale at small
  rw [Nat.mul_assoc, Nat.add_mul] at small
  calc
    _ ≤ 2*k*(D*units D n+1) := by
      have := Nat.mul_le_mul_left 2 hc.le
      nlinarith only [this]
    _ ≤ (k-1)*4*(D*units D n+1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

private theorem decoder (D c k : ℕ) {P : ℕ → Word α} (pattern : Pattern P)
    (len : ∀ b, (P b).length = D*b+c) (align : D.factorial ∣ k) (fit : c < k)
    (B : Bank α D D) :
    ∃ read : B.Γ → Fin k → Option α, ∀ w : Word α, scale D ≤ w.length →
      ∀ (i : ℕ) (hi : i < w.length),
        read ((B.tags w)[i]'(by simpa using hi)) = block k (P (k*units D w.length)) i := by
  let Site := {x : Word α × ℕ // scale D ≤ x.1.length ∧ x.2 < x.1.length}
  let visible (x : Site) := (B.tags x.val.1)[x.val.2]'(by simpa using x.property.2)
  let needed (x : Site) := block k (P (k*units D x.val.1.length)) x.val.2
  have determined : Function.FactorsThrough needed visible := by
    intro x y same
    exact block_eq pattern len align fit (B.compare _ _ x.property.1 y.property.1
      _ _ x.property.2 y.property.2 same)
  obtain ⟨read, spec⟩ := (Function.factorsThrough_iff needed).mp determined
  exact ⟨read, fun w hw i hi => (congrFun spec (⟨(w,i),hw,hi⟩ : Site)).symm⟩

/-- If the header is valid at every parameter at least the input length,
the same computation is available in real time with no header at all.
We choose an admissible parameter; we do not have to compute the exact length. -/
theorem remove {P : ℕ → Word α} (pattern : Pattern P) (C : CA_rt α) :
    ∃ (E : CA_rt α) (N : ℕ), ∀ w : Word α, N ≤ w.length →
      ∃ b ≥ w.length, E.accepts w = C.accepts (P b ++ w) := by
  obtain ⟨D,c,len⟩ := pattern.length
  let k := D.factorial * (2 * scale D + c)
  have wide : 2 * scale D + c ≤ k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos D)
  have base : 2 ≤ scale D := by unfold scale; omega
  let B := bank α D D le_rfl
  obtain ⟨read, spec⟩ := decoder D c k pattern len (Nat.dvd_mul_right _ _) (by omega) B
  obtain ⟨consumer, ok⟩ := insert C k (by omega)
  let target := consumer.map_embed (Prod.map id read)
  obtain ⟨E, erased⟩ := exists_CA_rt_of_rt_closed_advice target B.tags B.closed
  refine ⟨E, scale D, ?_⟩
  intro w hw
  let b := k*units D w.length
  have big : w.length ≤ b :=
    (bounds D w.length hw).2.2.le.trans (Nat.mul_le_mul_right _ (by omega))
  have budget : 2*(P b).length ≤ (k-1)*(w.length-1) := by
    rw [len]
    exact room hw (by omega) (by omega)
  refine ⟨b, big, ?_⟩
  calc
    E.accepts w = target.accepts (B.tags.annotate w) :=
      Bool.eq_iff_iff.mpr (Set.ext_iff.mp erased w)
    _ = consumer.accepts (w ⨂ (B.tags w).map read) := by
      rw [show target.accepts _ = _ from Bool.eq_iff_iff.mpr
        (map_embed_L consumer (Prod.map id read) (B.tags.annotate w)),
        Advice.annotate, ← List.zip_map, List.map_id]
    _ = _ := ok _ _ _ (base.trans hw) budget (by simp) (by
      intro i hi
      rw [List.getElem_map]
      exact spec w hw i (by simpa using hi))

end CellularAutomata.Separation.Header.Pattern
