import CellularAutomata.proofs.conditional.qbf
import CslibFrontier.Computability.Complexity.FineGrained.WeakExponentialTimeHypothesis

/-! A parameter-preserving many-one reduction from Frontier's 3-SAT.
The machine renames sparse variables before writing one binder per rank.
An over-width input is rejected by an empty clause, without a fresh variable. -/

namespace CellularAutomata.Separation.Prenex
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private theorem bind_exists (n : ℕ) (f : Word Bool → Bool) :
    bind (List.replicate n true) f [] = true ↔
      ∃ w : Word Bool, w.length = n ∧ f w = true := by
  induction n generalizing f with
  | zero => simp [bind]
  | succ n ih =>
    rw [List.replicate_succ]
    change bind (List.replicate n true) (fun h => f (false :: h) || f (true :: h)) [] = true ↔ _
    rw [ih]
    simp only [Bool.or_eq_true]
    constructor
    · rintro ⟨w, hw, hit | hit⟩
      · exact ⟨false :: w, by simp [hw], hit⟩
      · exact ⟨true :: w, by simp [hw], hit⟩
    · rintro ⟨_ | ⟨bit, w⟩, hw, hit⟩
      · simp at hw
      · refine ⟨w, by simpa using hw, ?_⟩
        cases bit
        · exact Or.inl hit
        · exact Or.inr hit

theorem existential_iff (φ : Formula)
    (allEx : φ.val.1 = List.replicate (numVars φ) true) :
    φ ∈ language ↔ φ.val.2.Satisfiable := by
  rw [← truth φ [], allEx, bind_exists]
  constructor
  · rintro ⟨w, _, hit⟩
    exact ⟨values w, hit⟩
  · rintro ⟨σ, sat⟩
    let w := List.ofFn fun i : Fin (numVars φ) => σ i.val
    refine ⟨w, List.length_ofFn, ?_⟩
    show CNF.eval (values w) φ.val.2 = true
    refine (CNF.eval_congr (τ := σ) ?_).trans sat
    intro i hi
    have lt : i < numVars φ := φ.property i hi
    simp [values, w, lt]

def fromThreeSAT (φ : CNF ℕ) : Formula :=
  ⟨(List.replicate φ.numVars true,
    if φ.all (fun c => decide (c.length ≤ 3)) then φ.denseRelabel else [[]]), by
    intro i hi
    simp only [List.length_replicate]
    split at hi
    · exact φ.mem_vars_denseRelabel_lt hi
    · simp [CNF.vars] at hi⟩

@[simp] theorem fromThreeSAT_numVars (φ : CNF ℕ) : numVars (fromThreeSAT φ) = φ.numVars :=
  List.length_replicate

theorem fromThreeSAT_spec (φ : CNF ℕ) : φ ∈ KSAT 3 ↔ fromThreeSAT φ ∈ language := by
  rw [existential_iff _ (by rw [fromThreeSAT_numVars]; rfl)]
  simp only [KSAT, Set.mem_ofPred_eq, fromThreeSAT, List.all_eq_true, decide_eq_true_iff]
  split
  next width => rw [CNF.satisfiable_denseRelabel, and_iff_right width]
  next wide => simp [wide, CNF.Satisfiable, CNF.eval, Clause.eval]

theorem fromThreeSAT_poly : ComputableInPolyTime fromThreeSAT encCNF encoding := by
  have binders := Cslib.Complexity.SAT.computableInPolyTime_numVars.replicate
    (ComputableInPolyTime.const (encOut := encBool) true)
  have body := (computableInPolyTime_all_length_le 3).ite
    Cslib.Complexity.SAT.computableInPolyTime_denseRelabel (.const [[]])
  exact (binders.prod body).of_enc_eq fun _ => rfl

theorem hard_of_weakETH (hard : WeakETH) :
    ¬DecidableInPowerExpTime language encoding numVars (1/2) := by
  intro fast
  apply hard (1/2) (by norm_num) (by norm_num)
  simpa only [one_mul] using DecidableInPowerExpTime.of_polyTime_reduction
    (μA := CNF.numVars) fromThreeSAT_poly fromThreeSAT_spec (K := 0) (b := 1)
    (fun φ => by simp) zero_le_one (by norm_num) fast

end CellularAutomata.Separation.Prenex
