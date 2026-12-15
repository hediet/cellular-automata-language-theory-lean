import CellularAutomata.proofs.conditional.sat
import CellularAutomata.proofs.conditional.tape
import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel

/-!
# From Frontier's 3-SAT to the word verifier

Pad short clauses by repetition, check the resulting widths, and *then*
write the dense variable ranks in unary. In particular a huge variable
name never becomes a huge unary string. The empty conjunction passes the
width check; an empty clause or a clause wider than three fails it.
-/

namespace CellularAutomata.Separation.SAT.Frontier

open Cslib.Complexity Turing.MultiTapeTM
open Cslib.Logic.PL (CNF)

def writeLit (l : ℕ × Bool) : List Symbol :=
  .variableStart :: List.replicate (l.1 + 1) .stroke ++ [.sign l.2]

def writeClause (c : Cslib.Logic.PL.Clause ℕ) : List Symbol :=
  c.flatMap writeLit ++ [.clauseEnd]

private def reject : Instance :=
  let unit := fun b => (⟨⟨0, by decide⟩, b⟩ : Literal 1)
  ⟨1, [⟨unit true, unit true, unit true⟩, ⟨unit false, unit false, unit false⟩]⟩

private theorem reject_unsat : ¬Satisfiable reject := by
  rintro ⟨σ, h⟩
  change Fin 1 → Bool at σ
  change ((σ 0 == true || σ 0 == true || σ 0 == true) &&
    ((σ 0 == false || σ 0 == false || σ 0 == false) && true)) = true at h
  cases hb : σ 0 <;> simp [hb] at h

private def pack (ψ : CNF ℕ) : ℕ × List Symbol :=
  if ψ.all (fun c => c.length == 3) then
    (ψ.numVars, ψ.denseRelabel.flatMap writeClause)
  else input reject

def serialize (φ : CNF ℕ) := pack (toExactThreeSAT φ)

theorem writeLit_poly :
    ComputableInPolyTime writeLit (encProd encUnary encBool) (wordEnc Symbol) := by
  have count := (ComputableInPolyTime.fst encUnary encBool).unary_add' (.const 1)
  have strokes := count.replicate (ComputableInPolyTime.const
    (encOut := encFinite Symbol) Symbol.stroke)
  have sign : ComputableInPolyTime (fun b => [Symbol.sign b]) encBool (wordEnc Symbol) :=
    .of_finite _
  exact ((ComputableInPolyTime.cons _).comp ((ComputableInPolyTime.const
    Symbol.variableStart).prod strokes)).listAppend' (sign.comp (.snd _ _))

private theorem pack_poly :
    ComputableInPolyTime pack encCNF (encProd encUnary (wordEnc Symbol)) := by
  have check : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.all (fun c => c.length == 3))
      encCNF encBool := by fun_prop
  have clause : ComputableInPolyTime writeClause (encList (encProd encUnary encBool))
      (wordEnc Symbol) :=
    (Tape.flatMap writeLit_poly).listAppend' (.const [Symbol.clauseEnd])
  have emit := (Tape.flatMap clause).comp (CNF.computableInPolyTime_denseRelabel_unary encNat)
  exact check.ite (Cslib.Complexity.SAT.computableInPolyTime_numVars.prod emit)
    (.const (input reject))

theorem serialize_poly : ComputableInPolyTime serialize encCNF tapeEnc :=
  pack_poly.comp computableInPolyTime_toExactThreeSAT

private theorem pad_vars_le (φ : CNF ℕ) : (toExactThreeSAT φ).numVars ≤ φ.numVars := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨d, hd, b, hb⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  refine List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, b, ?_⟩)
  rcases c with _ | ⟨a, _ | ⟨l, _ | ⟨third, rest⟩⟩⟩ <;>
    simp [ExactThreeSAT.padClause] at hb ⊢ <;> tauto

private theorem represent_clause {v : ℕ} (c : Cslib.Logic.PL.Clause ℕ)
    (width : c.length = 3) (bound : ∀ l ∈ c, l.1 < v) :
    ∃ d : Clause v, d.write = writeClause c ∧
      ∀ σ : ℕ → Bool, d.holds (fun i => σ i.val) = Cslib.Logic.PL.Clause.eval σ c := by
  obtain ⟨first, second, third, rfl⟩ := List.length_eq_three.mp width
  let literal := fun (l : ℕ × Bool) h => (⟨⟨l.1, h⟩, l.2⟩ : Literal v)
  refine ⟨⟨literal first (bound _ (by simp)), literal second (bound _ (by simp)),
    literal third (bound _ (by simp))⟩, ?_, ?_⟩
  · simp [Clause.write, Literal.write, literal, writeClause, writeLit, List.append_assoc]
  · intro σ
    simp [Clause.holds, Literal.holds, literal, Cslib.Logic.PL.Clause.eval,
      Cslib.Logic.PL.Literal.eval, Bool.or_assoc]

private theorem represent {v : ℕ} (ψ : CNF ℕ)
    (width : ∀ c ∈ ψ, c.length = 3) (bound : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < v) :
    ∃ clauses : List (Clause v), clauses.flatMap Clause.write = ψ.flatMap writeClause ∧
      ∀ σ : ℕ → Bool, clauses.all (fun d => d.holds (fun i => σ i.val)) = CNF.eval σ ψ := by
  induction ψ with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons c rest ih =>
    obtain ⟨d, written, value⟩ := represent_clause c (width _ List.mem_cons_self)
      (bound _ List.mem_cons_self)
    obtain ⟨clauses, encoded, correct⟩ := ih
      (fun a ha => width a (List.mem_cons_of_mem _ ha))
      (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    refine ⟨d :: clauses, ?_, fun σ => ?_⟩
    · rw [List.flatMap_cons, List.flatMap_cons, written, encoded]
    · rw [List.all_cons, value, correct]
      rfl

/-- The typed formula exists to prove what the bytes mean. The machine only
computes `pack`; it does not receive any proof or a satisfying assignment. -/
private theorem pack_spec (ψ : CNF ℕ) :
    ∃ I, input I = pack ψ ∧ I.vars ≤ ψ.numVars + 1 ∧
      (Satisfiable I ↔ ψ ∈ ExactThreeSAT) := by
  unfold pack
  simp only [List.all_eq_true, beq_iff_eq]
  split
  next valid =>
    have width (c) (hc : c ∈ ψ.denseRelabel) : c.length = 3 := by
      have mem := List.mem_map_of_mem (f := List.length) hc
      rw [CNF.map_length_denseRelabel] at mem
      obtain ⟨d, hd, hlen⟩ := List.mem_map.mp mem
      exact hlen.symm.trans (valid d hd)
    obtain ⟨clauses, encoded, correct⟩ := represent (v := ψ.numVars) ψ.denseRelabel width
      (fun c hc l hl => CNF.mem_vars_denseRelabel_lt ψ (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩))
    refine ⟨⟨ψ.numVars, clauses⟩, Prod.ext rfl encoded, Nat.le_succ _, ?_⟩
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨valid, ψ.satisfiable_denseRelabel.mp ?_⟩
      let σ := fun i : ℕ => if h : i < ψ.numVars then a ⟨i, h⟩ else false
      refine ⟨σ, ?_⟩
      rw [← correct]
      simpa only [σ, Fin.isLt, ↓reduceDIte, Fin.eta] using ha
    · rintro ⟨_, sat⟩
      obtain ⟨σ, hσ⟩ := ψ.satisfiable_denseRelabel.mpr sat
      exact ⟨fun i => σ i.val, (correct σ).trans hσ⟩
  next invalid =>
    exact ⟨reject, rfl, Nat.succ_le_succ (Nat.zero_le _),
      iff_of_false reject_unsat (fun h => invalid h.1)⟩

theorem serialize_spec (φ : CNF ℕ) :
    ∃ I, input I = serialize φ ∧ I.vars ≤ φ.numVars + 1 ∧
      (Satisfiable I ↔ φ ∈ ThreeSAT) := by
  obtain ⟨I, data, bound, spec⟩ := pack_spec (toExactThreeSAT φ)
  exact ⟨I, data, bound.trans (Nat.succ_le_succ (pad_vars_le φ)),
    spec.trans (mem_ExactThreeSAT_toExactThreeSAT_iff φ)⟩

end CellularAutomata.Separation.SAT.Frontier
