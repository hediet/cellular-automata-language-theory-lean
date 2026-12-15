import CellularAutomata.proofs.conditional.routine
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum

/-!
# Variable-count 3-SAT and the precise hardness assumptions

The input is a unary variable count and a word over a fixed alphabet.
Each literal uses a one-based unary index and a sign. Formulas have
exactly three literals per clause; shorter clauses can repeat a literal.
There is no bound on the number of clauses.
-/

namespace CellularAutomata.Separation.SAT

structure Literal (v : ℕ) where
  index : Fin v
  positive : Bool

structure Clause (v : ℕ) where
  first : Literal v
  second : Literal v
  third : Literal v

structure Instance where
  vars : ℕ
  clauses : List (Clause vars)

variable {v : ℕ}

def Literal.holds (a : Literal v) (assignment : Fin v → Bool) : Bool :=
  assignment a.index == a.positive

def Clause.holds (c : Clause v) (assignment : Fin v → Bool) : Bool :=
  c.first.holds assignment || c.second.holds assignment || c.third.holds assignment

def Satisfiable (I : Instance) : Prop :=
  ∃ assignment : Fin I.vars → Bool, I.clauses.all (fun c => c.holds assignment) = true

inductive Symbol where
  | variableStart
  | stroke
  | sign (positive : Bool)
  | clauseEnd
  deriving Fintype

def Literal.write (a : Literal v) : List Symbol :=
  .variableStart :: List.replicate (a.index.val+1) .stroke ++ [.sign a.positive]

def Clause.write (c : Clause v) : List Symbol :=
  c.first.write ++ c.second.write ++ c.third.write ++ [.clauseEnd]

def input (I : Instance) : ℕ × List Symbol := (I.vars, I.clauses.flatMap Clause.write)

theorem input_length (I : Instance) :
    (input I).2.length ≤ I.clauses.length * (3*(I.vars+2)+1) := by
  have bound (c : Clause I.vars) : c.write.length ≤ 3*(I.vars+2)+1 := by
    simp only [Clause.write, Literal.write, List.length_append, List.length_cons,
      List.length_nil, List.length_replicate]
    omega
  change (I.clauses.flatMap Clause.write).length ≤ _
  induction I.clauses with
  | nil => simp
  | cons c rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (bound c)

/-- One deterministic routine, with its actual execution cost, for
all serialized inputs. Neither a clock nor auxiliary advice is supplied. -/
def DecidesWithin (exponent : ℕ → ℕ) : Prop :=
  ∃ (answer : ℕ × List Symbol → Bool) (time : ℕ × List Symbol → ℕ) (d : ℕ),
    Routine answer time ∧
    (∀ I, time (input I) ≤ 2^(exponent I.vars) * (I.vars + (input I).2.length + 2)^d) ∧
    ∀ I, answer (input I) = true ↔ Satisfiable I

def blockSize (v : ℕ) := v.sqrt + 1

def FastSAT : Prop := ∃ k : ℕ, DecidesWithin (fun v => k * blockSize v)

def SqrtHard : Prop := ¬FastSAT

/-- Variable-count Weak ETH for the word model. The exponent condition
is the integer form of e(v) = O((v+1)^(1-1/(d+1))). It suffices to
quantify over these powers to exclude every fixed positive power saving. -/
def WeakETH : Prop :=
  ¬∃ (d k : ℕ) (e : ℕ → ℕ), 0 < d ∧
    (∀ v, e v ^ (d+1) ≤ k * (v+1)^d) ∧ DecidesWithin e

end CellularAutomata.Separation.SAT
