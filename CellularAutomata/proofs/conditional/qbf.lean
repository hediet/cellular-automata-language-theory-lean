import CellularAutomata.proofs.conditional.qbfTree
import CellularAutomata.proofs.conditional.cnf
import CellularAutomata.proofs.conditional.verifier
import CslibFrontier.Computability.Complexity.Problems.TQBF
import CslibFrontier.Logics.Propositional.QBF.QResolution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Indexed prenex CNF

Bit `i` binds variable `i` (`true` means existential), with variable zero
innermost. This fixes names by binder position, not by order of occurrence
in the matrix. Unused binders, empty clauses and the empty CNF are allowed.
The language is the pullback of Frontier's TQBF, not a solver specification.
-/

namespace CellularAutomata.Separation.Prenex
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

abbrev Formula := {p : List Bool × CNF ℕ // ∀ i ∈ p.2.vars, i < p.1.length}

def numVars (φ : Formula) := φ.val.1.length

def encoding : Formula ↪ List Bool where
  toFun φ := encProd (encList encBool) encCNF φ.val
  inj' _ _ eq := Subtype.ext ((encProd (encList encBool) encCNF).injective eq)

def binders (qs : List Bool) : List (Bool × List ℕ) :=
  qs.zipIdx.reverse.map fun p => (p.1, [p.2])

def pcnf (φ : Formula) : QBF.PCNF ℕ := ⟨binders φ.val.1, φ.val.2⟩

def language : Set Formula := {φ | (pcnf φ).toQBF ∈ TQBF}

private theorem binders_snoc (qs : List Bool) (q : Bool) :
    binders (qs ++ [q]) = (q, [qs.length]) :: binders qs := by
  simp [binders, List.zipIdx_append]

theorem wellFormed (φ : Formula) : (pcnf φ).WellFormed := by
  have indices (qs : List Bool) :
      QBF.PCNF.prefVarsList (binders qs) = (List.range qs.length).reverse := by
    induction qs using List.reverseRecOn with
    | nil => rfl
    | append_singleton qs q ih =>
      rw [binders_snoc, List.length_append, List.length_singleton, List.range_succ]
      simp [QBF.PCNF.prefVarsList] at ih ⊢
      exact ih
  change (QBF.PCNF.prefVarsList (binders φ.val.1)).Nodup ∧
    ∀ i ∈ φ.val.2.vars, i ∈ QBF.PCNF.prefVarsList (binders φ.val.1)
  rw [indices]
  simpa [List.nodup_range] using φ.property

def values (w : Word Bool) (i : ℕ) := w[i]?.getD false

def check (φ : Formula) (w : Word Bool) := CNF.eval (values w) φ.val.2

private theorem bind_eval (qs : List Bool) (ψ : CNF ℕ) (h : Word Bool) (σ : ℕ → Bool)
    (agree : ∀ i, σ (qs.length+i) = values h i) :
    bind qs (fun w => CNF.eval (values w) ψ) h =
      (QBF.PCNF.prefixQBF (binders qs) (QBF.ofCNF ψ)).eval σ := by
  induction qs using List.reverseRecOn generalizing h σ with
  | nil =>
    have eq : σ = values h := funext fun i => by simpa using agree i
    rw [eq]
    exact (QBF.eval_ofCNF _ _).symm
  | append_singleton qs q ih =>
    have next (bit : Bool) (i : ℕ) :
        Function.update σ qs.length bit (qs.length+i) = values (bit :: h) i := by
      cases i with
      | zero => simp [values]
      | succ i =>
        rw [Function.update_of_ne (by omega)]
        simpa [values, Nat.add_assoc, Nat.add_comm 1] using agree i
    rw [bind_snoc, ih _ _ (next false), ih _ _ (next true), binders_snoc]
    cases q <;> rfl

theorem truth (φ : Formula) (h : Word Bool) :
    bind φ.val.1 (check φ) h = true ↔ φ ∈ language := by
  let σ := fun i => values h (i - numVars φ)
  have eq : bind φ.val.1 (check φ) h = (pcnf φ).toQBF.eval σ :=
    bind_eval _ _ _ _ (by intro i; simp [σ, numVars])
  rw [eq, QBF.eval_eq_of_closed (wellFormed φ).closed_toQBF σ (fun _ => false)]
  exact ⟨fun yes => ⟨(wellFormed φ).closed_toQBF, yes⟩, fun yes => yes.2⟩

open SAT SAT.Frontier

def matrix (φ : Formula) := verifier (φ.val.2.flatMap writeClause)

private theorem literals (c : Cslib.Logic.PL.Clause ℕ) (s : Row) (p : ℤ) :
    let r := run ((c.flatMap writeLit).map instruction) s
    (r p).arg = (s p).arg ∧ (r p).answer = (s p).answer ∧
      (r p).term = ((s p).term || Cslib.Logic.PL.Clause.eval
        (fun i => (s (p+↑(i+1))).arg) c) := by
  induction c generalizing s with
  | nil => simp [Cslib.Logic.PL.Clause.eval]
  | cons l c ih =>
    have spell : (writeLit l).map instruction =
        fetch Cell.arg ↑(l.1+1) ++ [instruction (.sign l.2)] := by
      simp only [writeLit, List.map_append, List.map_cons, List.map_replicate, List.map_nil]
      rfl
    rw [List.flatMap_cons, List.map_append, spell, run_append, run_append, run_cons, run_nil]
    specialize ih (tick (instruction (.sign l.2)) (run (fetch Cell.arg ↑(l.1+1)) s))
    simpa only [instruction, local_tick, run_fetch, Cslib.Logic.PL.Clause.eval,
      Cslib.Logic.PL.Literal.eval, List.any_cons, Bool.or_assoc] using ih

private theorem clauses (ψ : CNF ℕ) (s : Row) (clear : (s 0).term = false) :
    (run ((ψ.flatMap writeClause).map instruction) s 0).answer =
      ((s 0).answer && CNF.eval (fun i : ℕ => (s ↑(i+1)).arg) ψ) := by
  induction ψ generalizing s with
  | nil => simp [CNF.eval]
  | cons c rest ih =>
    rw [List.flatMap_cons, List.map_append, run_append, writeClause, List.map_append,
      run_append, List.map_singleton, run_cons, run_nil, ih _ rfl]
    simp only [instruction, local_tick, (literals c s 0).2.1, (literals c s 0).2.2,
      (literals c s _).1, zero_add, clear, Bool.false_or, CNF.eval, List.all_cons, Bool.and_assoc]

theorem matrix_spec (φ : Formula) : eval (matrix φ) = check φ := by
  funext h
  rw [eval, matrix, SAT.verifier, run_cons, clauses _ _ rfl]
  simp [reset, start, check]
  rfl

theorem read_input : ComputableInPolyTime (fun φ : Formula => φ.val) encoding
    (encProd (encList encBool) encCNF) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

theorem variables_poly : ComputableInPolyTime numVars encoding encUnary :=
  (ComputableInPolyTime.length_list encBool).comp read_input.fst'

/- The cap makes the binary-to-unary conversion polynomial even on
arbitrary intermediate tapes. It is inactive for every bound variable. -/
theorem matrix_poly : ComputableInPolyTime matrix encoding (wordEnc Op) := by
  let lit := fun p : ℕ × ℕ × Bool => writeLit (min p.1 p.2.1, p.2.2)
  have one : ComputableInPolyTime lit (encProd encUnary (encProd encNat encBool))
      (wordEnc Symbol) := by
    have rest := ComputableInPolyTime.snd encUnary (encProd encNat encBool)
    exact writeLit_poly.comp (((ComputableInPolyTime.fst _ _).binary_min_unary'
      rest.fst').prod rest.snd')
  let clause := fun p : ℕ × Cslib.Logic.PL.Clause ℕ =>
    (p.2.flatMap fun l => lit (p.1, l)) ++ [Symbol.clauseEnd]
  have row : ComputableInPolyTime clause (encProd encUnary (encList (encProd encNat encBool)))
      (wordEnc Symbol) := by
    unfold clause
    simp only [List.flatMap_def]
    exact ((ComputableInPolyTime.flatten _).comp (one.mapWith (.fst _ _) (.snd _ _))).listAppend'
      (.const [Symbol.clauseEnd])
  have data := (ComputableInPolyTime.flatten _).comp
    (row.mapWith variables_poly (encA := encList (encProd encNat encBool)) read_input.snd')
  refine (verifier_pass.machine.comp data).of_enc_eq ?_
  intro φ
  simp only [Function.comp_apply, matrix, List.flatMap_def]
  congr 3
  apply List.map_congr_left
  intro c hc
  unfold clause writeClause
  simp only [List.flatMap_def]
  congr 2
  apply List.map_congr_left
  intro l hl
  have lt : l.1 < numVars φ := φ.property _ (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)
  simp [lit, min_eq_right lt.le]

end CellularAutomata.Separation.Prenex
