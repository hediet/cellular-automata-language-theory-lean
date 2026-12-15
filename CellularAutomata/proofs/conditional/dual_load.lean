import CellularAutomata.proofs.conditional.simulate

/-!
# A query that supplies its own header

Use the input bits twice. Reflect them at the origin to load the reversed
query through the ordinary slot loader. Keep the original bits on the answer
track as a mask that replaces the first `n` placeholder blocks by arbitrary
states. Neither the loader nor the program knows the mask in advance.
-/

namespace CellularAutomata.Separation.Packed

namespace Mirror

private def save := localOp fun c => { c with answer := c.arg }

private def bounce : Op := fun l c r =>
  { c with arg := r.arg, scratch := if c.origin then r.arg else l.scratch }

private def waves (y : Word Bool) (t : ℕ) :=
  run (save :: List.replicate t bounce) (start y)

private theorem next (y : Word Bool) (t : ℕ) :
    waves y (t+1) = tick bounce (waves y t) := by
  rw [waves, List.replicate_succ', ← List.cons_append, run_append]
  rfl

private theorem forward (y : Word Bool) (t : ℕ) (p : ℤ) :
    let cell := waves y t p
    cell.origin = decide (p = 0) ∧ cell.answer = (start y p).arg ∧
    cell.arg = (start y (p+t)).arg := by
  induction t generalizing p with
  | zero => exact ⟨rfl, rfl, by simp [waves, save]⟩
  | succ t ih =>
    rw [next]
    refine ⟨(ih p).1, (ih p).2.1, ?_⟩
    show (waves y t (p+1)).arg = _
    rw [(ih (p+1)).2.2, show p+1+t = p+↑(t+1) by omega]

private theorem reflected (y : Word Bool) (t p : ℕ) :
    (waves y t p).scratch = if p < t then y[t-1-p]?.getD false else false := by
  induction t generalizing p with
  | zero => simp [waves, save, start]
  | succ t ih =>
    rw [next, tick, bounce, (forward y t p).1]
    cases p with
    | zero => simp [show (1 : ℤ) + t = ↑t + 1 by omega, (forward y t 1).2.2, start]
    | succ p =>
      simp [ih p, show (↑p : ℤ) + 1 ≠ 0 by omega, show t-(p+1) = t-1-p by omega]

def code (b : ℕ) : Code :=
  (save :: List.replicate (b+1) bounce) ++ [localOp fun c => { c with arg := c.scratch }]

@[simp] theorem length (b : ℕ) : (code b).length = b+3 := by simp [code]

theorem spec (y : Word Bool) :
    let s := run (code y.length) (start y)
    (∀ p, (s p).origin = decide (p = 0)) ∧
    (∀ i : ℕ, (s (i+1)).arg = y.reverse[i]?.getD false) ∧
    ∀ p, (s p).answer = (start y p).arg := by
  rw [code, run_append]
  refine ⟨fun p => (forward y _ p).1, ?_, fun p => (forward y _ p).2.1⟩
  intro i
  show (waves y (y.length+1) (i+1)).scratch = _
  rw [← Nat.cast_succ, reflected]
  by_cases inside : i < y.length
  · rw [ite_eq_left (by omega), List.getElem?_reverse inside,
      show y.length+1-1-(i+1) = y.length-1-i by omega]
  · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]
    rfl

end Mirror

noncomputable section
variable (C : CA_rt Token)

/-- A header of `n` arbitrary states, followed by the reversed challenge
and one ignored bit, with the usual exterior on both sides. -/
def hybrid (n : ℕ) (front : Config C.Q) (y : Word Bool) : Config C.Q :=
  fun p => if 0 ≤ p ∧ p < n then front p
    else C.embed (word_to_config ((y.reverse ++ [false]).map Query.given) (p-n))

private def placeholder := Query.given false
private def blank := Slot.fixed (some placeholder)
private def slots (n b : ℕ) :=
  List.replicate n blank ++ (List.replicate b Slot.hole ++ [blank])

private def raw (n : ℕ) (y : Word Bool) :=
  List.replicate n placeholder ++ (y.reverse ++ [false]).map Query.given

private theorem fill (n : ℕ) (y : Word Bool) :
    Slot.fill (slots n y.length) y.reverse = (raw n y).map some := by
  have holes (x : Word Bool) :
      Slot.fill (List.replicate x.length Slot.hole ++ [blank]) x =
        ((x ++ [false]).map Query.given).map some := by
    induction x with
    | nil => rfl
    | cons bit x ih =>
      rw [List.length_cons, List.replicate_succ, List.cons_append, Slot.fill, Slot.rest,
        List.tail_cons, ih]
      rfl
  have back := holes y.reverse
  rw [List.length_reverse] at back
  induction n with
  | zero => exact back
  | succ n ih =>
    simp only [slots, raw, List.replicate_succ, List.cons_append, Slot.fill, blank,
      Slot.read, Slot.rest, List.map_cons] at ih ⊢
    exact congrArg (some placeholder :: ·) ih

private theorem raw_state (n : ℕ) (y : Word Bool) (p : ℤ) :
    C.embed (word_to_config (raw n y) p) =
      if 0 ≤ p ∧ p < n then C.inner placeholder
      else C.embed (word_to_config ((y.reverse ++ [false]).map Query.given) (p-n)) := by
  by_cases pos : 0 ≤ p
  · lift p to ℕ using pos
    by_cases small : p < n
    · rw [ite_eq_left (by omega), raw, word_to_config_natcast_eq (by simp; omega),
        List.getElem_append_left (by simpa), List.getElem_replicate]
      rfl
    · rw [ite_eq_right (by omega), raw]
      by_cases inside : p < n + (y.length+1)
      · rw [word_to_config_natcast_eq (by simp; omega), List.getElem_append_right (by simp; omega),
          ← Nat.cast_sub (by omega), word_to_config_natcast_eq (by simp; omega)]
        simp
      · rw [word_to_config_apply, dite_eq_right (by simp; omega),
          word_to_config_apply, dite_eq_right (by simp; omega)]
  · rw [ite_eq_right (by omega), word_to_config_apply, dite_eq_right (by omega),
      word_to_config_apply, dite_eq_right (by omega)]

private def mask (n : ℕ) (front : Config C.Q) : Word Bool :=
  List.ofFn fun j : Fin (n*width C) =>
    let i := j.val % width C
    decide (i = number C (C.inner placeholder)) ^^
      decide (i = number C (front (j.val / width C : ℕ)))

private theorem mask_bit (n : ℕ) (front : Config C.Q) (p : ℤ) (i : ℕ) (hi : i < width C) :
    (start (mask C n front) (p*width C+i+1)).arg =
      if 0 ≤ p ∧ p < n then
        decide (i = number C (C.inner placeholder)) ^^ decide (i = number C (front p))
      else false := by
  by_cases pos : 0 ≤ p
  · lift p to ℕ using pos
    have address : p * width C + i < n * width C ↔ p < n := by
      constructor
      · intro lt
        exact lt_of_not_ge (fun le => (Nat.not_le_of_gt lt)
          ((Nat.mul_le_mul_right _ le).trans (Nat.le_add_right _ _)))
      · intro lt
        have room := Nat.mul_le_mul_right (width C) lt
        rw [Nat.succ_mul] at room
        omega
    have read (j : ℕ) : (start (mask C n front) (j+1)).arg =
        (mask C n front)[j]?.getD false := by simp [start]
    rw [show (p : ℤ)*width C+i = ↑(p*width C+i) by simp, read, mask, List.getElem?_ofFn]
    by_cases active : p < n
    · rw [dite_eq_left (address.mpr active), ite_eq_left (by omega)]
      simp only [Option.getD_some, Nat.mul_comm p (width C), Nat.mul_add_mod,
        Nat.mod_eq_of_lt hi, Nat.mul_add_div (width_pos C), Nat.div_eq_of_lt hi, Nat.add_zero]
    · rw [dite_eq_right (mt address.mp active), ite_eq_right (by omega)]
      rfl
  · have bound := Int.mul_le_mul_of_nonneg_right (show p ≤ -1 by omega)
      (show 0 ≤ (width C : ℤ) by omega)
    rw [neg_one_mul] at bound
    simp [start, pos, show ¬0 < p*width C+i+1 by omega]

private def overlay : Op := fun _ c r => { c with data := c.data ^^ r.answer, answer := false }

private def setup (n b : ℕ) : Code :=
  Mirror.code b ++ load C (slots n b) ++ [overlay]

private theorem initialized (n : ℕ) (front : Config C.Q) (y : Word Bool)
    (same : start y = start (mask C n front)) :
    let s := run (setup C n y.length) (start y)
    (s 0).answer = false ∧ ∀ p : ℤ, -(↑(n+y.length) : ℤ)-1 ≤ p → p ≤ ↑(n+y.length) →
      Block C s p (hybrid C n front y p) := by
  have size : (raw n y).length = n+y.length+1 := by simp [raw, Nat.add_assoc]
  obtain ⟨pin, args, payload⟩ := Mirror.spec y
  obtain ⟨saved, blocks⟩ := load_from C _ _ _ _ pin args (fill n y)
  rw [setup, run_append, run_append (Mirror.code _), run_cons, run_nil]
  refine ⟨rfl, ?_⟩
  intro p lo hi i bound
  obtain ⟨anchor, data⟩ := blocks p (by omega) (by omega) i bound
  refine ⟨anchor, ?_⟩
  have patch := mask_bit C n front p i bound
  rw [← same] at patch
  simp only [tick, overlay, data, saved, payload, patch, raw_state, hybrid]
  split
  · rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  · rw [Bool.xor_false]

def challenge (n b : ℕ) : Code :=
  setup C n b ++ (repeatCode (n+b) (step C) ++ watch C) ++
    [localOp fun c => { c with answer := !c.answer }]

theorem challenge_spec (n b : ℕ) (fits : n*width C ≤ b) (front : Config C.Q) :
    ∃ y : Word Bool, y.length = b ∧
      eval (challenge C n b) y = !C.project (C.nextt (hybrid C n front y) (n+y.length) 0) := by
  let y := mask C n front ++ List.replicate (b-n*width C) false
  have len : y.length = b := by simp [y, mask, Nat.add_sub_of_le fits]
  obtain ⟨clear, blocks⟩ := initialized C n front y (start_pad _ _)
  refine ⟨y, len, ?_⟩
  rw [eval, challenge, ← len, run_append, run_cons, run_nil, local_tick, run_append,
    predict C _ _ _ clear blocks]

theorem challenge_length (n b : ℕ) (fits : n*width C ≤ b) :
    (challenge C n b).length ≤ (2*factor C+5)*(b+1) := by
  have big : n ≤ b := (Nat.le_mul_of_pos_right _ (width_pos C)).trans fits
  have len : (slots n b).length = n+b+1 := by simp [slots, Nat.add_assoc]
  have bound := simulate_length C (slots n b) [] (by omega)
  have scale := Nat.mul_le_mul_right (factor C) (show n+b+1 ≤ 2*(b+1) by omega)
  simp only [simulate, len, List.append_nil, List.length_nil, List.length_append,
    Nat.add_zero, Nat.add_sub_cancel, repeat_zero, challenge, setup, Mirror.length,
    List.length_singleton] at bound ⊢
  rw [Nat.mul_comm (2*factor C+5), Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ 2]
  omega

end
end CellularAutomata.Separation.Packed
