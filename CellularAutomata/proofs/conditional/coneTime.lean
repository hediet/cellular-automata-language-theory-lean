import CellularAutomata.proofs.conditional.array
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FiniteCases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives

/-! A quadratic, rather than merely polynomial, clock for the last array.
Each row is a single streaming pass with two cells of lookbehind. -/

namespace CellularAutomata.Separation.Cone
open Turing.MultiTapeTM
noncomputable section

private theorem linear {α β σ : Type} [Finite α] [Finite β] [Finite σ]
    (init : σ) (next : σ × α → σ) (emit : σ × α → List β) (g : List α → List β)
    (spec : ∀ w, wordEnc β (g w) = streamEmit next (wordEnc β ∘ emit) init w)
    (short : ∀ w, (g w).length ≤ w.length) :
    ComputableInO g (wordEnc α) (wordEnc β) List.length List.length := by
  obtain ⟨d, machine⟩ := ComputableInO.streamFold_const
    (encS := encFinite σ) (encA := encFinite α) (encB := encFinite β)
    (next := next) (emit := emit) (g := g) (lMax := fun _ => 0) (B := List.length)
    init (.of_finite _) (.of_finite _) spec (Nat.card σ + Nat.card α)
    (fun _ _ _ => (length_encFinite_lt _).le.trans (by simp))
    (fun _ _ _ => (length_encFinite_lt _).le.trans (by simp))
    ⟨2 * Nat.card β + 1, fun w => (Tape.word_length_le _ (short w)).trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  refine machine.mono (2 * Nat.card α + 2) ?_ ?_ <;> intro w <;>
    have bound := Tape.word_length_le w le_rfl <;>
    simp only [wordEnc, zero_add, one_pow, mul_one] at * <;> nlinarith

private abbrev Window := Option Cell × Option Cell

private def shift (p : Window × Cell) : Window := (p.1.2, some p.2)

private def emit (op : Op) : Window × Cell → List Cell
  | ((some l, some c), r) => [op l c r]
  | _ => []

private theorem row_spec (op : Op) (l c : Cell) (rest : List Cell) :
    wordEnc Cell (step (l :: c :: rest) op) =
      streamEmit shift (wordEnc Cell ∘ emit op) (some l, some c) rest := by
  induction rest generalizing l c with
  | nil => rfl
  | cons r rest ih =>
    change wordEnc Cell (op l c r :: step (c :: r :: rest) op) = _
    rw [streamEmit, ← List.singleton_append, wordEnc, encList_append]
    exact congrArg (_ ++ ·) (ih c r)

private theorem row (op : Op) :
    ComputableInO (fun w => step w op) (wordEnc Cell) (wordEnc Cell)
      List.length List.length := by
  apply linear (none, none) shift (emit op)
  · rintro (_ | ⟨l, _ | ⟨c, rest⟩⟩)
    · rfl
    · rfl
    · exact row_spec op l c rest
  · intro w
    simp [step]
    omega

private theorem blanks :
    ComputableInO (fun code : Code => List.replicate code.length ({} : Cell))
      (wordEnc Op) (wordEnc Cell) List.length List.length := by
  apply linear () (fun _ => ()) (fun _ => [{}])
  · intro w
    induction w with
    | nil => rfl
    | cons op w ih =>
      rw [List.length_cons, List.replicate_succ, ← List.singleton_append, wordEnc,
        encList_append, streamEmit]
      exact congrArg (_ ++ ·) ih
  · simp

private def unitCost (α : Type) [Finite α] := 2 * Nat.card α + 1

private theorem build :
    ComputableInO (fun code : Code => input code.length) (wordEnc Op) (wordEnc Cell)
      List.length List.length := by
  have machine := (blanks.listAppend' (.constZero [{origin := true}])).listAppend' blanks
  refine machine.mono (unitCost Op + 2) ?_ ?_
  · intro code
    have := Tape.word_length_le code le_rfl
    unfold unitCost
    nlinarith
  · intro code
    unfold unitCost
    nlinarith

private theorem update :
    ComputableInO (fun p : List Cell × Op => step p.1 p.2)
      (encProd (wordEnc Cell) (encFinite Op)) (wordEnc Cell)
      (fun p => p.1.length) (fun p => p.1.length) := by
  have machine := ComputableInO.finite_cases
    (branch := fun op (p : List Cell × Op) => step p.1 op)
    (.snd (wordEnc Cell) (encFinite Op))
    (fun op => (row op).comp' (.fst _ _))
  refine machine.mono (4 * unitCost Cell + 2 * Nat.card Op + 3) ?_ ?_ <;>
    intro p <;> rw [length_encProd] <;>
    have := Tape.word_length_le p.1 le_rfl <;>
    have := length_encFinite_lt p.2 <;> unfold unitCost <;> nlinarith

private def rowAt (code : Code) (i : ℕ) := (code.take i).foldl step (input code.length)

private theorem small (code : Code) (i : ℕ) : (rowAt code i).length ≤ 2*code.length+1 := by
  have shrink (ops : Code) (w : List Cell) : (ops.foldl step w).length ≤ w.length := by
    induction ops generalizing w with
    | nil => exact le_rfl
    | cons op ops ih =>
      exact (ih (step w op)).trans (by simp [step]; omega)
  exact (shrink _ _).trans (by simp [input]; omega)

private theorem rows :
    ComputableInO (fun code : Code => code.foldl step (input code.length))
      (wordEnc Op) (wordEnc Cell) (fun code => (code.length+1)^2) List.length := by
  have fold := ComputableInO.foldl (step := step) (encA := encFinite Op)
    (R := fun code : Code => 2 * code.length + 1) (Q := fun code => 2 * code.length + 1)
    (B := fun code => (2 * code.length + 1) * unitCost Cell)
    .id' build update (fun code i _ => small code i) (fun code i _ => small code i)
    (fun code i _ => Tape.word_length_le _ (small code i))
  refine fold.mono (2 * unitCost Op + 2 * unitCost Cell + 4) ?_ ?_
  · intro code
    have bound : (wordEnc Op code).length ≤ code.length * unitCost Op :=
      Tape.word_length_le _ le_rfl
    generalize unitCost Op = a, unitCost Cell = b, code.length = n at *
    nlinarith [Nat.mul_le_mul_left (n+1) bound]
  · intro code
    have bound : (wordEnc Op code).length ≤ code.length * unitCost Op :=
      Tape.word_length_le _ le_rfl
    nlinarith

/-- The deterministic multitape simulation charges quadratic time and
linear workspace, including row preparation and final readout. -/
theorem eval_quadratic :
    ComputableInO (fun code : Code => eval code []) (wordEnc Op) encBool
      (fun code => (code.length+1)^2) List.length := by
  have head := (ComputableInDegree.listHeadD (encFinite Cell) {}).inO_one.comp' rows
  have out := (ComputableInDegree.of_finite (encMid := encBool) Cell.answer).inO_one.comp' head
  have result (code : Code) :
      ((code.foldl step (input code.length)).headD {}).answer = eval code [] := by
    rw [List.headD_eq_head?_getD, reduce code (start []) _ (input_spec _)]
    rfl
  simp only [result] at out
  refine out.mono (2 * unitCost Cell + Nat.card Cell + 2) ?_ ?_ <;> intro code <;>
    have fit : (code.foldl step (input code.length)).length ≤ 2*code.length + 1 := by
      simpa [rowAt] using small code code.length
  all_goals
    have := Tape.word_length_le _ fit
    have := length_encFinite_lt ((code.foldl step (input code.length)).headD {})
    unfold unitCost wordEnc at *
    nlinarith

end
end CellularAutomata.Separation.Cone
