import CellularAutomata.proofs.conditional.solver

/-!
# Uniform construction and the square-root exponent

There are two counted loops, both of b iterations: make one catalogue,
then build one program per level. Their intermediate words, not just
their final outputs, have a common bound 2^(K b) times the input size.
The final array runs by a shrinking fold over its finite cone.
-/

namespace CellularAutomata.Separation.SAT
open Packed

def budget (exponent : ℕ → ℕ) (I : Instance) : ℕ :=
  2^(exponent I.vars) * (I.vars + (input I).2.length + 1)

private theorem setup (I : Instance) :
    (verifier (input I).2).length + overhead (params I) ≤
      budget (fun v => 4*blockSize v) I := by
  let b := blockSize I.vars
  let size := I.vars + (input I).2.length + 1
  let base := 2^(b+b) * size
  have positive : 0 < b := Nat.succ_pos _
  have eng : b+1 ≤ 2^b := Nat.lt_two_pow_self
  have scale : 2^(b+b) ≤ base := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have data : size ≤ base := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have candidates : (catalog b).length ≤ base := by
    rw [catalog_length]
    exact (Nat.mul_le_mul_right _ eng).trans (by rw [← Nat.pow_add]; exact scale)
  have block : b+1 ≤ base :=
    eng.trans ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right b b)).trans scale)
  calc
    _ = size + b + (catalog b).length + 2 := by
      rw [verifier_length]
      simp only [overhead, params, size, b]; omega
    _ ≤ 4 * base := by omega
    _ = 2^(2+(b+b)) * size := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ 2^(4*b) * size :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

variable (C : CA_rt Token)

noncomputable def exponent (v : ℕ) := (multiplier C + 4) * blockSize v

theorem program_bound (I : Instance) (i : ℕ) (hi : i ≤ blockSize I.vars) :
    (program C I i).length + overhead (params I) ≤ budget (exponent C) I := by
  have small : (multiplier C)^i ≤ (2^multiplier C)^(blockSize I.vars) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le i).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hi)
  calc
    _ ≤ _ := iterate_length C (params I) (verifier (input I).2) i
    _ ≤ (2^multiplier C)^(blockSize I.vars) * budget (fun v => 4*blockSize v) I :=
      Nat.mul_le_mul small (setup I)
    _ = _ := by
      simp only [budget, exponent, Nat.add_mul, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]

private theorem ticks_fit (I : Instance) : blockSize I.vars ≤ budget (exponent C) I := by
  have init := program_bound C I 0 (Nat.zero_le _)
  simp only [overhead, params] at init
  omega

private theorem catalog_fits (I : Instance) (i : ℕ) (hi : i ≤ blockSize I.vars) :
    (catalog i).length ≤ budget (exponent C) I := by
  have init := program_bound C I 0 (Nat.zero_le _)
  simp only [overhead, params] at init
  calc
    _ ≤ (catalog (blockSize I.vars)).length := by
      rw [catalog_length, catalog_length]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hi)
    _ ≤ _ := by omega

/-- No access to the formula except via its serialized input. In
particular the finite tables of C do not vary with the instance. -/
theorem solve_runs : Runs input (budget (exponent C)) (solve C) := by
  have vars : Runs input (budget (exponent C)) Instance.vars :=
    Runs.read.apply Pass.first
  have ticks : Runs input (budget (exponent C)) (fun I => blockSize I.vars) :=
    vars.apply (Pass.root.add (Pass.number 1))
  have cat : Runs input (budget (exponent C)) (fun I => catalog (blockSize I.vars)) :=
    Runs.loop (fun (_ : ℕ) => grow) (Pass.second.thenDo pass_grow) vars ticks
      (Runs.read.apply (Pass.constant [none])) (ticks_fit C) (catalog_fits C)
  have settings : Runs input (budget (exponent C)) params := vars.pair (ticks.pair cat)
  have basic : Runs input (budget (exponent C)) (fun I => verifier (input I).2) :=
    Runs.read.apply (Pass.second.thenDo verifier_pass)
  have finalCode : Runs input (budget (exponent C)) (fun I => program C I (blockSize I.vars)) :=
    Runs.loop (quantify C) (quantify_pass C) settings ticks basic (ticks_fit C)
      (fun I i hi => (Nat.le_add_right _ _).trans (program_bound C I i hi))
  exact finalCode.apply Cone.eval_pass

private theorem absorb (I : Instance) (e : ℕ → ℕ) (d : ℕ) :
    (cells (input I) + budget e I + 2)^d ≤
      2^(e I.vars * d) * (I.vars + (input I).2.length + 2)^(2*d) := by
  let n := I.vars + (input I).2.length
  have inputSize : cells (input I) = n := rfl
  have linear : n+2 ≤ 2^(e I.vars) * (n+2) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have square : (n+2)+(n+1) ≤ (n+2)^2 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_two, Nat.two_mul]
    omega
  rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  rw [inputSize, budget]
  have bound := Nat.mul_le_mul_left (2^(e I.vars)) square
  rw [Nat.mul_add] at bound
  change n + 2^(e I.vars) * (n+1) + 2 ≤ 2^(e I.vars) * (n+2)^2
  omega

theorem fast_of_search (search : Search C) : FastSAT := by
  obtain ⟨answer, time, routine, computes, ⟨d, fit⟩, _⟩ := (solve_runs C).word
  refine ⟨d * (multiplier C + 4), answer, time, 2*d, routine, ?_, ?_⟩
  · intro I
    dsimp only
    rw [Nat.mul_assoc d, Nat.mul_comm d]
    exact (fit I).trans (absorb I (exponent C) d)
  · intro I
    rw [computes, solve_spec C search]

end CellularAutomata.Separation.SAT
