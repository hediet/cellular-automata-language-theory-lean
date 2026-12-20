import CellularAutomata.proofs.advice_theory.chunks.indexed.counts

/-!
# Indexing a concatenation of variable-length blocks

The start address of a block is computable from its input prefix. We
never sum a variable number of unbounded block lengths on the machine.
-/

namespace CellularAutomata.Indexed

set_option linter.concreteInstances false

variable {α β : Type}

def stream (block : Word α → Word α → Word β) : Word α → Word β :=
  List.reverseRec [] fun p a v => v ++ block p (p ++ [a])

namespace stream

variable (block : Word α → Word α → Word β)

@[simp] theorem nil : stream block [] = [] := by simp [stream]

theorem snoc (w : Word α) (a : α) :
    stream block (w ++ [a]) = stream block w ++ block w (w ++ [a]) :=
  List.reverseRec_concat ..

private theorem get (w : Word α) (j : ℕ) (b : β) :
    (stream block w)[j]? = some b ↔ ∃ i < w.length,
      (stream block (w.take i)).length ≤ j ∧
      (block (w.take i) (w.take (i+1)))[j-(stream block (w.take i)).length]? = some b := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [snoc,List.length_append,List.length_singleton]
    have split (P : ℕ → Prop) :
        (∃ i < w.length+1, P i) ↔ (∃ i < w.length, P i) ∨ P w.length := by
      constructor
      · rintro ⟨i,lt,h⟩
        rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|less
        · exact .inr h
        exact .inl ⟨_,less,h⟩
      exact fun h => h.elim (fun ⟨i,lt,m⟩ => ⟨i,by omega,m⟩) fun m => ⟨w.length,by omega,m⟩
    rw [split,List.take_left,List.take_of_length_le (by simp :
      (w ++ [a]).length ≤ w.length+1)]
    have earlier : ((stream block w)[j]? = some b) ↔ ∃ i < w.length,
        (stream block ((w ++ [a]).take i)).length ≤ j ∧
        (block ((w ++ [a]).take i) ((w ++ [a]).take (i+1)))[j-
          (stream block ((w ++ [a]).take i)).length]? = some b := by
      rw [ih]
      exact exists_congr fun i => and_congr_right fun lt => by
        rw [List.take_append_of_le_length lt.le,List.take_append_of_le_length lt]
    rw [← earlier,List.getElem?_append]
    split
    · simp [not_le_of_gt ‹_›]
    · simp [le_of_not_gt ‹_›]

theorem row [Alphabet α] [Alphabet β] [Collapsed]
    (clock : Qty fun w => (stream block w).length)
    (blocks : ∀ {X} [Alphabet X] {p q : Word X → Word α}, Row p → Row q →
      Row fun w => block (p w) (q w)) : Row (stream block) := by
  refine Row.build clock (fun _ => le_rfl) ?_
  intro Y _ j π hj
  have input := Row.input.lift π
  refine Letter.option fun b => ?_
  simp only [get]
  refine input.length.ex fun σ i => ?_
  have x := input.lift σ
  have before := x.take i
  have cost := clock.comp_zero (by simp) before
  exact (cost.le (hj.lift σ)).conj
    ((blocks before (x.take i.succ)).get ((hj.lift σ).sub cost) (some b))

end stream
end CellularAutomata.Indexed
