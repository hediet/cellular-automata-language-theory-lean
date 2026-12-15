import CellularAutomata.proofs.conditional.load

/-!
# Simulate a window of a single trace, in linear instruction length

`simulate C front back` loads the whole template once. After the last
letter of `front` becomes visible, observe every generation up to and
including the last. The cost of `back` is additive, not a multiplier.
-/

namespace CellularAutomata.Separation.Packed
noncomputable section

variable (C : CA_rt Token)

def Matches (initial : Config C.Q) (n t : ℕ) (s : Row) : Prop :=
  ∀ p : ℤ, -(n : ℤ) + t ≤ p → p + t < n → Block C s p (C.nextt initial t p)

theorem advance {initial : Config C.Q} {n t : ℕ} {s : Row}
    (ok : Matches C initial n t s) :
    Matches C initial n (t+1) (run (step C) s) := by
  intro p lo hi
  rw [CellAutomaton.nextt_succ, CellAutomaton.next_apply]
  exact step_block C (ok _ (by omega) (by omega)) (ok _ (by omega) (by omega))
    (ok _ (by omega) (by omega))

private theorem observe {w : Word Token} {t : ℕ} {s : Row} (ok : Matches C w w.length t s)
    (room : t < w.length) :
    Matches C w w.length t (run (watch C) s) ∧
      (run (watch C) s 0).answer = ((s 0).answer || C.project (C.nextt w t 0)) :=
  ⟨fun p lo hi => watch_block C (ok p lo hi),
   watch_answer C (ok 0 (by omega) (by omega))⟩

private theorem skipTo {initial : Config C.Q} {n : ℕ} {s : Row}
    (init : Matches C initial n 0 s) (t : ℕ) :
    let r := run (repeatCode t (step C)) s
    Matches C initial n t r ∧ (r 0).answer = (s 0).answer := by
  induction t with
  | zero => exact ⟨init, rfl⟩
  | succ t ih =>
    rw [repeat_succ_right, run_append]
    exact ⟨advance C ih.1, (step_answer C _).trans ih.2⟩

/-- Read just the final bit, starting at an arbitrary packed configuration. -/
theorem predict (initial : Config C.Q) (s : Row) (t : ℕ) (clear : (s 0).answer = false)
    (init : ∀ p : ℤ, -(t : ℤ)-1 ≤ p → p ≤ t → Block C s p (initial p)) :
    (run (repeatCode t (step C) ++ watch C) s 0).answer =
      C.project (C.nextt initial t 0) := by
  have startOk : Matches C initial (t+1) 0 s := fun p lo hi => init p (by omega) (by omega)
  obtain ⟨ready, kept⟩ := skipTo C startOk t
  rw [run_append, watch_answer C (ready 0 (by omega) (by omega)), kept, clear, Bool.false_or]

private theorem hits_succ (w : Word Token) (t n : ℕ) :
    Hits C w t (n+1) ↔ Hits C w t n ∨ C.project (C.nextt w (t+n) 0) = true := by
  constructor
  · rintro ⟨j,hj,hit⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact Or.inl ⟨j,lt,hit⟩
    · exact Or.inr hit
  · rintro (⟨j,hj,hit⟩ | hit)
    · exact ⟨j,by omega,hit⟩
    · exact ⟨n,by omega,hit⟩

private theorem record {w : Word Token} {s : Row} {t : ℕ}
    (ready : Matches C w w.length t s) (clear : (s 0).answer = false)
    (n : ℕ) (room : t+n < w.length) :
    let r := run (watch C ++ repeatCode n (step C ++ watch C)) s
    Matches C w w.length (t+n) r ∧ ((r 0).answer = true ↔ Hits C w t (n+1)) := by
  induction n with
  | zero =>
    rw [repeat_zero, List.append_nil]
    obtain ⟨ok, result⟩ := observe C ready room
    refine ⟨ok, ?_⟩
    rw [result, clear, hits_succ]
    simp [Hits]
  | succ n ih =>
    obtain ⟨ok, result⟩ := ih (by omega)
    obtain ⟨next, out⟩ := observe C (advance C ok) (by omega)
    rw [repeat_succ_right, ← List.append_assoc, run_append, run_append (step C)]
    refine ⟨next, ?_⟩
    rw [out, step_answer, Bool.or_eq_true, result, hits_succ C w t (n+1), Nat.add_assoc t n 1]

def simulate (front back : List Slot) : Code :=
  load C (front ++ back) ++ repeatCode (front.length-1) (step C) ++
    (watch C ++ repeatCode back.length (step C ++ watch C))

theorem simulate_spec (front back : List Slot) (input : Word Bool) (w : Word Token)
    (positive : 0 < front.length) (render : Slot.fill (front ++ back) input = w.map some) :
    eval (simulate C front back) input = true ↔ Hits C w (front.length-1) (back.length+1) := by
  have len : front.length+back.length = w.length := by simpa using congrArg List.length render
  obtain ⟨clear, blocks⟩ := load_spec C _ _ _ render
  have init : Matches C w w.length 0 (run (load C (front ++ back)) (start input)) :=
    fun p lo hi => blocks p (by omega) (by omega)
  obtain ⟨ready, empty⟩ := skipTo C init (front.length-1)
  rw [eval, simulate, run_append, run_append (load C _)]
  exact (record C ready (empty.trans clear) back.length (by omega)).2

theorem simulate_pass : Pass (fun z : List Slot × List Slot => simulate C z.1 z.2) :=
  ((((Pass.first.append Pass.second).thenDo (load_pass C)).append
    (pass_repeat (Pass.first.len.sub (Pass.number 1)) (step C))).append
      ((Pass.constant (watch C)).append (pass_repeat Pass.second.len (step C ++ watch C))))

def factor := 2*(width C+1) + width C + (step C).length + (watch C).length +
  (step C ++ watch C).length

theorem simulate_length (front back : List Slot) (positive : 0 < front.length) :
    (simulate C front back).length ≤ (front.length+back.length) * factor C := by
  let size := front.length+back.length
  have skip := Nat.mul_le_mul_right (step C).length
    (show front.length-1 ≤ size by unfold size; omega)
  have first := Nat.le_mul_of_pos_left (watch C).length
    (show 0 < size by unfold size; omega)
  have last := Nat.mul_le_mul_right (step C ++ watch C).length
    (show back.length ≤ size by unfold size; omega)
  simp only [simulate, List.length_append, load_length, repeat_length, factor, Nat.mul_add,
    Nat.add_mul, Nat.mul_two, ← Nat.mul_assoc] at *
  unfold size at skip first last
  simp only [Nat.add_mul] at skip first last
  omega

end
end CellularAutomata.Separation.Packed
