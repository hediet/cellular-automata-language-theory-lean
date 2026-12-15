import CellularAutomata.proofs.conditional.array

/-!
# A single real-time machine for all instruction words

Instructions move left. The instruction initially at k reaches (x,t) at
key x+t=k. Its three operands have keys k-2, k-1, k-1: on the right
we use the previous register. One idle slot between instructions therefore
suffices to implement a synchronous step, including to the left of zero.
-/

namespace CellularAutomata.Separation.Skew

open CellAutomaton

abbrev Tape := Word (Cell × Op)
private abbrev Site := Op × Cell × Cell

private def init (letter : Option (Cell × Op)) : Site :=
  ((letter.map Prod.snd).getD idle, (letter.map Prod.fst).getD {}, {})

private def advance (l c r : Site) : Site :=
  (r.1, r.1 l.2.1 c.2.1 r.2.2, c.2.1)

def machine : CA_rt (Cell × Op) where
  Q := Site
  embed := init
  δ := advance
  project s := s.2.1.answer

def spaced (code : Code) : Code := code.flatMap fun op => [op, idle]

@[simp] theorem spaced_length (code : Code) : (spaced code).length = 2*code.length := by
  induction code with
  | nil => rfl
  | cons op code ih =>
    change (op :: idle :: spaced code).length = _
    simp [ih]; omega

variable (w : Tape)

private def site (t : ℕ) (x : ℤ) : Site := machine.nextt w t x

private theorem step (t : ℕ) (x : ℤ) :
    site w (t+1) x = advance (site w t (x-1)) (site w t x) (site w t (x+1)) := by
  unfold site
  rw [nextt_succ, next_apply]; rfl

private theorem wire (t : ℕ) (x : ℤ) :
    (site w t x).1 = (word_to_config (w.map Prod.snd) (x+t)).getD idle := by
  induction t generalizing x with
  | zero =>
    change ((word_to_config w x).map Prod.snd).getD idle = _
    simp [word_to_config_apply]
  | succ t ih =>
    rw [step]
    exact (ih (x+1)).trans (by rw [show x+1+t = x+↑(t+1) by omega])

def seed : Row := fun x => (word_to_config (w.map Prod.fst) x).getD {}

private theorem pause (t : ℕ) (x : ℤ) (hold : (site w (t+1) x).1 = idle) :
    (site w (t+1) x).2.1 = (site w t x).2.1 := by
  rw [step] at hold ⊢
  change (site w t (x+1)).1 = idle at hold
  simp only [advance, hold]; rfl

private theorem before (base : ℕ) (rest : Code)
    (tape : w.map Prod.snd = List.replicate base idle ++ rest)
    (t : ℕ) (x : ℤ) (early : x+t < base) :
    (site w t x).2.1 = seed w x := by
  induction t with
  | zero =>
    change ((word_to_config w x).map Prod.fst).getD {} = _
    simp [seed, word_to_config_apply]
  | succ t ih =>
    refine (pause w t x ?_).trans (ih (by omega))
    rw [wire, tape, word_to_config_apply]
    split
    · next h =>
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rfl
    · rfl

private theorem arrive (front tail : Code) (op : Op)
    (tape : w.map Prod.snd = front ++ op :: tail)
    (x : ℤ) (t : ℕ) (hit : x+t = front.length) :
    (site w t x).1 = op := by
  rw [wire, tape, hit, word_to_config_natcast_eq (by simp), List.getElem_append_right le_rfl]
  simp

/-- The right edge of the required virtual cone must start before the
first instruction. No lower boundary is imposed on the physical line. -/
private def Ready (base : ℕ) (code : Code) : Prop :=
  ∀ (x : ℤ) (t : ℕ), x + code.length + 2 ≤ base →
    (base : ℤ) + 2*code.length ≤ x + t + 2 → x + t < (base : ℤ) + 2*code.length →
    (site w t x).2.1 = run code (seed w) x

private theorem execute (base : ℕ) (code : Code) (op : Op)
    (prev : Ready w base code) (x : ℤ) (t : ℕ)
    (room : x + code.length + 3 ≤ base) (hit : x+t = (base : ℤ) + 2*code.length)
    (cmd : (site w t x).1 = op) :
    (site w t x).2.1 = tick op (run code (seed w)) x := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t-2, by omega⟩
  have data : (site w (s+2) x).2.1 =
      (site w (s+2) x).1 (site w (s+1) (x-1)).2.1
        (site w (s+1) x).2.1 (site w s (x+1)).2.1 := by
    rw [step, step w s (x+1)]
    rfl
  rw [data, cmd, prev _ _ (by omega) (by omega) (by omega),
    prev _ _ (by omega) (by omega) (by omega), prev _ _ (by omega) (by omega) (by omega)]
  rfl

private theorem ready (base : ℕ) (code rest : Code)
    (tape : w.map Prod.snd = List.replicate base idle ++ spaced code ++ rest) :
    Ready w base code := by
  induction code using List.reverseRecOn generalizing rest with
  | nil =>
    intro x t _ _ early
    simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero] at early
    exact before w base (spaced [] ++ rest) (by rw [← List.append_assoc]; exact tape) t x early
  | append_singleton code op ih =>
    let front := List.replicate base idle ++ spaced code
    have last : w.map Prod.snd = front ++ op :: idle :: rest := by
      simpa [front, spaced, List.flatMap_append, List.append_assoc] using tape
    have count : front.length = base + 2*code.length := by simp [front]
    have prev := ih _ last
    intro x t room lo hi
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at room lo hi
    rw [run_append, run_cons, run_nil]
    by_cases hit : x+t = (front.length : ℤ)
    · show (site w t x).2.1 = tick op (run code (seed w)) x
      exact execute w base code op prev x t (by omega) (by omega) (arrive w _ _ _ last x t hit)
    · show (site w t x).2.1 = tick op (run code (seed w)) x
      obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
      have gap : w.map Prod.snd = (front ++ [op]) ++ idle :: rest := by
        rw [List.append_assoc]; exact last
      have delayed : x+↑(s+1) = ((front ++ [op]).length : ℤ) := by simp; omega
      rw [pause w s x (arrive w _ _ _ gap x (s+1) delayed)]
      exact execute w base code op prev x s (by omega) (by omega)
        (arrive w _ _ _ last x s (by omega))

private theorem hold (base : ℕ) (code : Code) (extra : ℕ)
    (tape : w.map Prod.snd = List.replicate base idle ++ spaced code ++ List.replicate extra idle)
    (room : code.length + 2 ≤ base)
    (t : ℕ) (enough : base + 2*code.length ≤ t+1) :
    (site w t 0).2.1 = run code (seed w) 0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases later : base + 2*code.length ≤ t+1
    · refine (pause w t 0 ?_).trans (ih later)
      rw [wire, tape, word_to_config_apply]
      split
      · next h =>
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        rfl
      · rfl
    · exact ready w base code _ tape 0 (t+1) (by omega) (by omega) (by omega)

theorem endpoint (base : ℕ) (code : Code) (extra : ℕ)
    (tape : w.map Prod.snd = List.replicate base idle ++ spaced code ++ List.replicate extra idle)
    (room : code.length + 2 ≤ base) :
    machine.accepts w = (run code (seed w) 0).answer := by
  have len := congrArg List.length tape
  simp only [List.length_map, List.length_append, List.length_replicate, spaced_length] at len
  exact congrArg Cell.answer (hold w base code extra tape room (w.length-1) (by omega))

end CellularAutomata.Separation.Skew
