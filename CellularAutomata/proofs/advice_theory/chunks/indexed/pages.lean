import CellularAutomata.proofs.advice_theory.chunks.indexed.records
import CellularAutomata.proofs.uniform_local.pace.frame

/-!
# Testing intermediate expressions of a frame

The expressions of a step are drawn from a finite set determined by
the three incoming controls. Evaluate a predicate of their payloads and
right heights using the indexed records of the incoming registers.
-/

namespace CellularAutomata.Indexed.Records

open UniformLocal MenuTests Diagonal
open UnitRate (row at_dir)
open Motion (move)

set_option linter.concreteInstances false
set_option synthInstance.maxSize 2048

variable {α β X R I : Type} [Alphabet X] [Alphabet α] [Alphabet β]

structure Fields (z : Word X → Term (Option β)) : Prop where
  payload : Row fun w => (z w).payload
  height : Qty fun w => (z w).height
  last : Letter fun w => (z w).last

variable [Collapsed]

private theorem fill (f : Word X → R → Term (Option β ⊕ Empty))
    (ok : ∀ i, Fields fun w => (f w i).close) (u : Term (Option β ⊕ R)) :
    Fields fun w => (u.fill (f w)).close := by
  have one {g : Word X → Option β} (h : Letter g) : Row fun w => (g w).toList := by
    exact (h.asRow.flatMap Option.toList).congr fun _ _ => List.flatMap_singleton ..
  induction u with
  | leaf a =>
    cases a with
    | inl a => exact ⟨one (Letter.const a),Qty.zero,Letter.const a⟩
    | inr i => exact ok i
  | node l c r left center right =>
    exact ⟨(left.payload.append (one center.last)).append (one right.last),
      right.height.succ,right.last⟩

variable (T : Table (Option α) (Option β)) {v : Word X → Word α} {t : Word X → ℕ}
  {p : Word X → ℤ} {P : Word X → Term (Option β) → Prop}

omit [Alphabet α] in
private theorem evaluated [DecidableEq R] (u : T.Slot → Term (Option β ⊕ R))
    (f : Word X → R → Term (Option β ⊕ Empty)) (ok : ∀ i, Fields fun w => (f w i).close)
    (test : ∀ {z}, Fields z → Test fun w => P w (z w)) :
    Test fun w => ∃ z ∈ Pace.Frame.evaluated T u (f w), P w z := by
  refine (Test.any (I := ↥(expressions T u)) fun i => test (fill f ok i.val)).congr fun w => ?_
  simp [Pace.Frame.evaluated]

omit [Collapsed] in
private theorem select [Fintype I] {i : Word X → I} (h : Letter i)
    (F : Word X → I → Prop) (each : ∀ j, Test fun w => F w j) :
    Test fun w => F w (i w) :=
  (Test.any fun j => (h j).conj (each j)).congr fun _ => by simp

private theorem initial (a : Row v) (pos : Coord p)
    (test : ∀ {z}, Fields z → Test fun w => P w (z w)) :
    Test fun w => ∃ z ∈ Pace.Frame.work T (v w) 0 (p w), P w z := by
  refine select (a.config pos)
    (fun w e => ∃ z ∈ Pace.Frame.evaluated T (T.start e).2 Empty.elim, P w z) fun e => ?_
  exact evaluated T _ (fun _ => Empty.elim) (fun i => i.elim) test

private theorem step_test (a : Row v) (time : Qty t) (pos : Coord p)
    (test : ∀ {z}, Fields z → Test fun w => P w (z w)) :
    Test fun w => ∃ z ∈ Pace.Frame.work T (v w) (t w+1) (p w), P w z := by
  let bank := fun w => row T (v w) (t w) (p w)
  let f := fun w (i : Fin 3 × T.Slot) => (bank w i.1).2 i.2
  have read (d : Fin 3) : Letter fun w => T.summary (bank w d) :=
    (summary T a time (pos.add (Coord.const (move d)))).congr fun w => by rw [← at_dir]
  have slots (i : Fin 3 × T.Slot) : Fields fun w => (f w i).close := by
    have z := pos.add (Coord.const (move i.1))
    refine ⟨(payload T a time z i.2).congr ?_,(height T a time z i.2).congr ?_,
      (read i.1).map fun s => s.2 i.2⟩ <;> intro w _ <;> rw [← at_dir]
  have control : Letter (fun w d => (bank w d).1) := Letter.pi fun d => (read d).map Prod.fst
  exact select control
    (fun w e => ∃ z ∈ Pace.Frame.evaluated T (T.step e).2 (f w), P w z)
    fun e => evaluated T _ f slots test

theorem work (a : Row v) (time : Qty t) (pos : Coord p)
    (test : ∀ {z}, Fields z → Test fun w => P w (z w)) :
    Test fun w => ∃ z ∈ Pace.Frame.work T (v w) (t w) (p w), P w z := by
  have first := time.eq Qty.zero
  have rest := step_test T a (time.sub (Qty.const 1)) pos test
  refine ((first.conj (initial T a pos test)).disj (first.neg.conj rest)).congr fun w => ?_
  cases t w <;> simp

end CellularAutomata.Indexed.Records
