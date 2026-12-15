import CellularAutomata.proofs.conditional.sat
import CellularAutomata.proofs.conditional.tracks

/-! Compile the concrete 3-CNF input by a letter map and one initial
instruction. The clause disjunction and the running conjunction are
kept at the origin. A literal never moves the assignment itself. -/

namespace CellularAutomata.Separation.SAT

def instruction : Symbol → Op
  | .variableStart => localOp fun c => { c with scratch := c.arg }
  | .stroke => pull true
  | .sign positive => localOp fun c => { c with term := c.term || (c.scratch == positive) }
  | .clauseEnd => localOp fun c => { c with answer := c.answer && c.term, term := false }

def reset := localOp fun c => { c with answer := true, term := false }

def verifier (w : List Symbol) : Code := reset :: w.map instruction

theorem verifier_pass : Pass verifier :=
  (Pass.constant [reset]).append (Pass.identity.map instruction)

@[simp] theorem verifier_length (w : List Symbol) : (verifier w).length = w.length+1 := by
  simp [verifier]

variable {v : ℕ}

def assignment (v : ℕ) (w : Word Bool) (i : Fin v) := w[i.val]?.getD false

private theorem literal (a : Literal v) (s : Row) (p : ℤ) :
    run (a.write.map instruction) s p =
      let read := (s (p+↑(a.index.val+1))).arg
      { s p with scratch := read, term := (s p).term || (read == a.positive) } := by
  have spell : a.write.map instruction =
      fetch Cell.arg ↑(a.index.val+1) ++ [instruction (.sign a.positive)] := by
    simp only [Literal.write, List.map_append, List.map_cons, List.map_replicate, List.map_nil]
    rfl
  rw [spell, run_append, run_cons, run_nil, instruction, local_tick, run_fetch]

private def carries (s : Row) (f : Fin v → Bool) : Prop :=
  (s 0).term = false ∧ ∀ i : Fin v, (s ↑(i.val+1)).arg = f i

private theorem clause (c : Clause v) {s : Row} {f : Fin v → Bool} (ready : carries s f) :
    let r := run (c.write.map instruction) s
    carries r f ∧ (r 0).answer = ((s 0).answer && c.holds f) := by
  simp only [Clause.write, List.map_append, List.map_cons, List.map_nil, run_append,
    run_cons, run_nil, instruction, carries, local_tick, literal, zero_add, ready.1,
    ready.2, Bool.false_or, Clause.holds, Literal.holds, implies_true, and_self]

private theorem formula (clauses : List (Clause v)) {s : Row} {f : Fin v → Bool}
    (ready : carries s f) :
    (run ((clauses.flatMap Clause.write).map instruction) s 0).answer =
      ((s 0).answer && clauses.all (fun c => c.holds f)) := by
  induction clauses generalizing s with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨next, out⟩ := clause c ready
    rw [List.flatMap_cons, List.map_append, run_append, ih next, out, List.all_cons,
      Bool.and_assoc]

theorem verifier_spec (I : Instance) (w : Word Bool) :
    eval (verifier (input I).2) w =
      I.clauses.all (fun c => c.holds (assignment I.vars w)) := by
  have init : carries (tick reset (start w)) (assignment I.vars w) := by
    refine ⟨rfl, ?_⟩
    intro i
    simp [reset, start, assignment]
  rw [eval, verifier, run_cons, input]
  exact (formula I.clauses init).trans (Bool.true_and _)

end CellularAutomata.Separation.SAT
