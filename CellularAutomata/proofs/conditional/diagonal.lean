import CellularAutomata.proofs.conditional.dual_load

/-!
# Diagonalization against short preprocessed prefixes

Fix the entire recognizer before choosing the program. For every budget
`n` one linear-size program disagrees with *every* header of length at
most `n`, already at the first full window. Right-aligning shorter headers
and forwarding the answer across the unused slots gives one common clock.
-/

namespace CellularAutomata.Separation.Header

open Packed

variable {α : Type} (C : CA_rt α) (send : Bool → α)

def Implements (front : Word α) (b : ℕ) (code : Code) : Prop :=
  ∀ y : Word Bool, y.length = b →
    C.accepts (front ++ (y.reverse ++ [false]).map send) = eval code y

/-- The first full window of the sliding evaluator has this exact interface. -/
theorem of_sliding {E : CA_rt Token} (all : Sliding E) (b : ℕ) (code : Code) :
    Implements E (Token.send ∘ some) (Query.body b code []) b code := by
  intro y len
  have answer := all b code [] (y.reverse ++ [false]) b le_rfl (by simp [len])
  have value : Query.window b (y.reverse ++ [false]) b = y := by
    have size : y.reverse.length = b := by simp [len]
    rw [Query.window, ← size, List.take_left, List.reverse_reverse, List.length_reverse,
      List.take_length]
  rw [value, List.append_nil] at answer
  let input := Query.body b code [] ++ (y.reverse ++ [false]).map (Token.send ∘ some)
  show E.project (E.nextt input (input.length-1) 0) = _
  rw [show input.length-1 = (Query.body b code []).length+b by simp [input, len]]
  exact answer

private def seed (a : Option α) := (C.embed a, a.isSome, C.project (C.embed a))

private def packet (v : Word α) := fun p => seed C (word_to_config v p)

/-- The second track remembers which cells initially belonged to the input.
Outside it the answer travels left, while the simulated state evolves normally. -/
private def relay : CA_rt Token where
  Q := C.Q × Bool × Bool
  embed a := seed C (a.map (send ∘ Query.readGiven))
  δ l c r :=
    let q := C.δ l.1 c.1 r.1
    (q, c.2.1, if c.2.1 then C.project q else r.2.2)
  project s := s.2.2

private def site (v : Word α) (t : ℕ) (p : ℤ) : C.Q × Bool × Bool :=
  (relay C send).nextt (packet C v) t p

private theorem tracks (v : Word α) (t : ℕ) (p : ℤ) :
    (site C send v t p).1 = C.nextt v t p ∧
    (site C send v t p).2.1 = (word_to_config v p).isSome ∧
    ((word_to_config v p).isSome = true →
      (site C send v t p).2.2 = C.project (C.nextt v t p)) := by
  induction t generalizing p with
  | zero => exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ t ih =>
    have value : C.δ (site C send v t (p-1)).1 (site C send v t p).1
        (site C send v t (p+1)).1 = C.nextt v (t+1) p := by
      rw [(ih _).1, (ih _).1, (ih _).1, CellAutomaton.nextt_succ, CellAutomaton.next_apply]
    rw [site, CellAutomaton.nextt_succ, CellAutomaton.next_apply]
    refine ⟨value, (ih p).2.1, ?_⟩
    intro inside
    change (if (site C send v t p).2.1 then C.project (C.δ _ _ _)
      else (site C send v t (p+1)).2.2) = _
    rw [(ih p).2.1, inside, ite_eq_left rfl]
    exact congrArg C.project value

private theorem forwarded (v : Word α) (pos : 0 < v.length) (gap : ℕ) :
    (site C send v (v.length-1+gap) (-gap)).2.2 = C.accepts v := by
  induction gap with
  | zero =>
    show (site C send v (v.length-1) 0).2.2 = _
    exact (tracks C send v _ _).2.2 (by simp [word_to_config, pos])
  | succ gap ih =>
    let p : ℤ := -↑(gap+1)
    let t := v.length-1+gap
    have empty : (site C send v t p).2.1 = false := by
      rw [(tracks C send v t p).2.1]
      simp [word_to_config, show ¬0 ≤ p by unfold p; omega]
    show (site C send v (t+1) p).2.2 = _
    rw [site, CellAutomaton.nextt_succ, CellAutomaton.next_apply]
    change (if (site C send v t p).2.1 then _ else (site C send v t (p+1)).2.2) = _
    rw [empty, ite_eq_right (by decide), show p+1 = -↑gap by unfold p; omega]
    exact ih

private theorem split (front back : Word α) (p : ℤ) :
    word_to_config (front ++ back) p =
      if p < front.length then word_to_config front p
      else word_to_config back (p-front.length) := by
  by_cases pos : 0 ≤ p
  · lift p to ℕ using pos
    have lookup (w : Word α) (i : ℕ) : word_to_config w i = w[i]? := by
      by_cases h : i < w.length
      · rw [word_to_config_natcast_eq h, List.getElem?_eq_getElem h]
      · rw [word_to_config_apply, dite_eq_right (by omega), List.getElem?_eq_none (by omega)]
    rw [lookup, List.getElem?_append]
    by_cases left : p < front.length
    · rw [ite_eq_left left, ite_eq_left (by omega), lookup]
    · rw [ite_eq_right left, ite_eq_right (by omega), ← Nat.cast_sub (by omega), lookup]
  · rw [ite_eq_left (by omega), word_to_config_apply, dite_eq_right (by omega),
      word_to_config_apply, dite_eq_right (by omega)]

private def align (front : Word α) (n : ℕ) : Config (relay C send).Q :=
  fun p => packet C front (p + -↑(n-front.length))

private theorem aligned (front : Word α) (n : ℕ) (fits : front.length ≤ n) (y : Word Bool) :
    hybrid (relay C send) n (align C send front n) y =
      fun p => packet C (front ++ (y.reverse ++ [false]).map send) (p + -↑(n-front.length)) := by
  funext p
  rw [hybrid, packet, split]
  by_cases left : p < n
  · rw [ite_eq_left (show p + -↑(n-front.length) < (front.length : ℤ) by omega)]
    by_cases pos : 0 ≤ p
    · rw [ite_eq_left ⟨pos,left⟩]
      rfl
    · rw [ite_eq_right (by omega), word_to_config_apply, dite_eq_right (by omega),
        word_to_config_apply, dite_eq_right (by omega)]
      rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show p + -↑(n-front.length) - front.length = p - (n : ℤ) by omega]
    simp only [word_to_config, List.length_map, List.getElem_map]
    split <;> rfl

private theorem endpoint (front : Word α) (n : ℕ) (fits : front.length ≤ n) (y : Word Bool) :
    (relay C send).project ((relay C send).nextt
      (hybrid (relay C send) n (align C send front n) y) (n+y.length) 0) =
      C.accepts (front ++ (y.reverse ++ [false]).map send) := by
  let v := front ++ (y.reverse ++ [false]).map send
  have len : v.length = front.length + y.length + 1 := by simp [v, Nat.add_assoc]
  rw [aligned C send front n fits, ← nextt_shift, zero_add,
    show n+y.length = v.length-1+(n-front.length) by omega]
  exact forwarded C send v (by omega) (n-front.length)

/-- One program defeats every header of length at most `n`, not just a
particular proposed encoder. Its instruction count is linear in the window
size, with the constant chosen before `n`. -/
theorem diagonal :
    ∃ K : ℕ, ∀ b : ℕ, ∃ code : Code, code.length ≤ K*(b+1) ∧
      ∀ front : Word α, front.length ≤ b / (4 * Fintype.card C.Q) →
        ¬Implements C send front b code := by
  let machine := relay C send
  have width_eq : width machine = 4 * Fintype.card C.Q := by
    change Fintype.card (C.Q × Bool × Bool) = _
    simp [Fintype.card_prod, Nat.mul_comm]
  refine ⟨2*factor machine+5, ?_⟩
  intro b
  let n := b / (4 * Fintype.card C.Q)
  have room : n*width machine ≤ b := by rw [width_eq]; exact Nat.div_mul_le_self _ _
  refine ⟨challenge machine n b, challenge_length machine n b room, ?_⟩
  intro front fits correct
  obtain ⟨y, size, flip⟩ := challenge_spec machine n b room (align C send front n)
  rw [endpoint C send front n fits y, correct y size] at flip
  exact (Bool.eq_not_self _).mp flip

end CellularAutomata.Separation.Header
