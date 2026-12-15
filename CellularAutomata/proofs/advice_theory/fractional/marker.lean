import CellularAutomata.proofs.advice_theory.fractional.clock
import CellularAutomata.proofs.advice_theory.fractional.grid

namespace CellularAutomata.Fractional

open CellAutomaton FiniteStateTransducer

private inductive Search (I : Type)
  | seek | wait (lane : I) | done
  deriving DecidableEq, Inhabited, Fintype

private abbrev Letter (I : Type) := Option I × (I → Bool)

/-- Take the rightmost trigger, then the first matching endpoint to its left.
Only one of finitely many lane identities is ever stored. -/
private def advance {I : Type} (state : Search I) (x : Letter I) : Search I × Bool :=
  let accept (i : I) := if x.2 i then (Search.done, true) else (.wait i, false)
  match state with
  | .seek => x.1.elim (.seek, false) accept
  | .wait i => accept i
  | .done => (.done, false)

private def scanner (I : Type) [Alphabet I] : FiniteStateTransducer (Letter I) Bool where
  Q := Search I × Bool
  q0 := (.seek, false)
  δ state x := advance state.1 x
  f := Prod.snd

private def expected {I : Type} (lane : I) (a b i : ℕ) : Search I × Bool :=
  (if b ≤ i then .seek else if a ≤ i then .wait lane else .done, decide (i+1 = a))

private theorem scan_step {I : Type} {lane : I} (x : Letter I) {a b i : ℕ}
    (hab : a ≤ b)
    (htr : b ≤ i+1 → x.1 = if i+1 = b then some lane else none)
    (hend : a ≤ i+1 → i+1 ≤ b → (x.2 lane = true ↔ i+1 = a)) :
    advance (expected lane a b (i+1)).1 x = expected lane a b i := by
  rcases lt_trichotomy (i+1) b with hl | he | hr
  · rcases lt_trichotomy (i+1) a with h | h | h
    · simp [expected, advance, show ¬b ≤ i+1 by omega, show ¬b ≤ i by omega,
        show ¬a ≤ i+1 by omega, show ¬a ≤ i by omega, h.ne]
    · have hbit := (hend (by omega) (by omega)).2 h
      simp [expected, advance, show ¬b ≤ a by omega, show ¬b ≤ i by omega,
        show ¬a ≤ i by omega, hbit, h]
    · have hbit : x.2 lane = false := Bool.eq_false_iff.mpr fun ht =>
        (Nat.ne_of_gt h) ((hend (by omega) (by omega)).1 ht)
      simp [expected, advance, show ¬b ≤ i+1 by omega, show ¬b ≤ i by omega,
        h.le, show a ≤ i by omega, hbit, h.ne']
  · have htr' : x.1 = some lane := by simpa [he] using htr (by omega)
    by_cases h : i+1 = a
    · have hbit := (hend (by omega) (by omega)).2 h
      simp [expected, advance, show b ≤ a by omega, show ¬b ≤ i by omega, show ¬a ≤ i by omega,
        htr', hbit, h]
    · have hbit : x.2 lane = false := Bool.eq_false_iff.mpr fun ht =>
        h ((hend (by omega) (by omega)).1 ht)
      simp [expected, advance, he.ge, show ¬b ≤ i by omega, show a ≤ i by omega,
        htr', hbit, h]
  · have htr' : x.1 = none := by simpa [Nat.ne_of_gt hr] using htr (by omega)
    simp [expected, advance, hr.le, show b ≤ i by omega, show i+1 ≠ a by omega, htr']

private theorem scan_spec {I : Type} [Alphabet I] (v : Word (Letter I))
    (lane : I) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ v.length)
    (htr : ∀ i (hi : i < v.length), b ≤ i+1 →
      v[i].1 = if i+1 = b then some lane else none)
    (hend : ∀ i (hi : i < v.length), a ≤ i+1 → i+1 ≤ b →
      (v[i].2 lane = true ↔ i+1 = a)) (j : ℕ) (hj : j < v.length) :
    ((scanner I).scanr v)[j]'(by simpa using hj) = decide (j+1 = a) := by
  have suffix (i : ℕ) (hi : i ≤ v.length) :
      (scanner I).scanr_reduce (v.drop i) = expected lane a b i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      simp [expected, scanner, scanr_reduce, hb, show v.length+1 ≠ a by omega]
    | of_succ i hi ih =>
      rw [List.drop_eq_getElem_cons hi, scanr_reduce_cons, ih]
      exact scan_step v[i] hab (htr i hi) (hend i hi)
  have hentry := scanr_get'_eq2 (M := scanner I) v ⟨j,hj⟩
  simp only [Fin.getElem_fin] at hentry
  rw [hentry]
  change ((scanner I).scanr_reduce (v.drop j)).2 = _
  rw [suffix j hj.le]
  rfl

namespace Grid

variable (G : Grid) {α : Type} [Alphabet α]

private noncomputable def decode (flags : G.Index → Bool × Bool) : Letter G.Index :=
  (if h : ∃ i, (flags i).1 = true then some h.choose else none, fun i => (flags i).2)

private def clocks (α : Type) [Alphabet α] (i : G.Index) :
    CArtTransducer α (Bool × Bool) :=
  let hm : 0 < G.mantissa i := G.posK.trans_le (Nat.le_add_right ..)
  scaledClock (G.B * G.mantissa i) G.g (Nat.mul_pos (G.posA.trans G.before) hm) G.posG ⨂
    scaledClock (G.A * G.mantissa i) G.g (Nat.mul_pos G.posA hm) G.posG

private noncomputable def bank (α : Type) [Alphabet α] : CArtTransducer α (Letter G.Index) :=
  (ProdCA (G.clocks α)).map_project G.decode

private theorem flags_spec (w : Word α) (t : ℕ) (ht : t < w.length) (i : G.Index) :
    let flags := (G.clocks α i).trace w t
    (flags.1 = true ↔ ∃ k, t+1 = G.point G.B (G.mantissa i) k) ∧
    (flags.2 = true ↔ ∃ k, t+1 = G.point G.A (G.mantissa i) k) := by
  simp [clocks, ca_zip_trac, scaledClock_spec _ _ _ _ w t ht, point, Nat.mul_assoc]

private theorem bank_at (w : Word α) (t : ℕ) (ht : t < w.length) :
    ((G.bank α).trace_rt w)[t]'(by simpa using ht) =
      G.decode (fun i => (G.clocks α i).trace w t) := by
  simp [bank, trace_rt, trace_eq_comp]

private theorem long_scan (w : Word α) (hn : G.start ≤ w.length)
    (j : ℕ) (hj : j < w.length) :
    ((scanner G.Index).scanr ((G.bank α).trace_rt w))[j]'(by simpa using hj) =
      decide (j+1 = G.selector w.length) := by
  let n := w.length
  let e := G.epoch n
  let m := G.digit n
  let lane := G.index n hn
  let b := G.point G.B m e
  have hml : 0 < m := G.posK.trans_le (G.digit_bounds hn).1
  rw [G.selector_eq hn]
  apply scan_spec _ lane (b := b) (Nat.mul_le_mul_right _ G.before.le)
    (by simpa using (G.trigger_bounds n).1) _ _ j (by simpa using hj)
  · intro i hi hbi
    have hi' : i < w.length := by simpa using hi
    rw [G.bank_at w i hi']
    dsimp only [decode]
    split
    next h =>
      obtain ⟨v,hv⟩ := (G.flags_spec w i hi' h.choose).1.mp h.choose_spec
      obtain ⟨hl,he⟩ := G.unique_trigger hn h.choose v (hv ▸ hbi) (hv ▸ hi')
      have heq : i+1 = b := by simpa only [hl,he,mantissa_index, b,n,m,e] using hv
      simp [heq,hl,lane,n]
    next h =>
      have hne : i+1 ≠ b := by
        intro heq
        apply h
        exact ⟨lane,(G.flags_spec w i hi' lane).1.mpr ⟨e,by simpa [lane,b,m] using heq⟩⟩
      simp [hne]
  · intro i hi hlo hhi
    have hi' : i < w.length := by simpa using hi
    rw [G.bank_at w i hi']
    change ((G.clocks α lane).trace w i).2 = true ↔ _
    rw [(G.flags_spec w i hi' lane).2]
    simp only [lane,mantissa_index]
    constructor
    · rintro ⟨v,hv⟩
      have heq := G.unique_candidate hml (hv ▸ hlo) (hv ▸ hhi)
      simpa only [heq] using hv
    · intro heq
      exact ⟨e,heq⟩

private theorem short_scan (w : Word α) (hn : w.length < G.start)
    (j : ℕ) (hj : j < w.length) :
    ((scanner G.Index).scanr ((G.bank α).trace_rt w))[j]'(by simpa using hj) =
      decide (j+1 = G.selector w.length) := by
  have hn' : G.selector w.length = 0 := if_neg (Nat.not_le_of_lt hn)
  rw [hn']
  apply scan_spec _ (default : G.Index) (b := 0) le_rfl (Nat.zero_le _) _ _ j (by simpa using hj)
  · intro i hi _
    have hi' : i < w.length := by simpa using hi
    have hnone : ¬∃ lane, ((G.clocks α lane).trace w i).1 = true := by
      rintro ⟨lane,h⟩
      obtain ⟨v,hv⟩ := (G.flags_spec w i hi' lane).1.mp h
      have hle : G.start ≤ G.point G.B (G.mantissa lane) v :=
        Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans
          (Nat.le_mul_of_pos_right _ (pow_pos (Nat.zero_lt_one.trans G.base_gt) v)))
      omega
    rw [G.bank_at w i hi']
    simp [decode,hnone]
  · omega

noncomputable def markerTwoStage (α : Type) [Alphabet α] :
    (endpoint G.selector α).IsTwoStageAdvice where
  witness := ⟨Letter G.Index, G.bank α, scanner G.Index⟩
  spec := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro j hj _
    have hj' : j < w.length := by simpa using hj
    rw [endpoint_get _ _ j hj']
    by_cases hn : G.start ≤ w.length
    · exact G.long_scan w hn j hj'
    · exact G.short_scan w (by omega) j hj'

end Grid
end CellularAutomata.Fractional
