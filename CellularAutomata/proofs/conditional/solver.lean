import CellularAutomata.proofs.conditional.quantify
import CellularAutomata.proofs.conditional.verifier

/-!
# Eliminate one block per level

The same program transformation is iterated b times. Its input has v
old bits (zero-padded), so after i levels the verifier sees an arbitrary
i*b-bit prefix followed by the original input. Only the first v matter.
-/

namespace CellularAutomata.Separation.SAT

open Packed
noncomputable section

private def checks (I : Instance) (w : Word Bool) : Bool :=
  I.clauses.all fun c => c.holds (assignment I.vars w)

private theorem truncate (I : Instance) (w h : Word Bool) :
    checks I (w ++ buffer I.vars h) = checks I (w ++ h) := by
  have eq : assignment I.vars (w ++ buffer I.vars h) = assignment I.vars (w ++ h) := by
    funext i
    by_cases early : i.val < w.length
    · show (w ++ buffer I.vars h)[i.val]?.getD false = (w ++ h)[i.val]?.getD false
      rw [List.getElem?_append_left early, List.getElem?_append_left early]
    · show (w ++ buffer I.vars h)[i.val]?.getD false = (w ++ h)[i.val]?.getD false
      rw [List.getElem?_append_right (le_of_not_gt early),
        List.getElem?_append_right (le_of_not_gt early), buffer_bit (by omega)]
  rw [checks, checks, eq]

private theorem all_assignments (I : Instance) (n : ℕ) (enough : I.vars ≤ n) :
    (∃ w : Word Bool, w.length = n ∧ checks I w = true) ↔ Satisfiable I := by
  constructor
  · rintro ⟨w,_,valid⟩
    exact ⟨assignment I.vars w, valid⟩
  · rintro ⟨f,valid⟩
    let bits := List.ofFn f ++ List.replicate (n-I.vars) false
    have exactBits : assignment I.vars bits = f := by
      funext i
      rw [assignment, show bits = _ ++ _ from rfl,
        List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos i.isLt]
      rfl
    refine ⟨bits, by simp [bits]; omega, ?_⟩
    rw [checks, exactBits]
    exact valid

def params (I : Instance) : Params :=
  let b := blockSize I.vars
  (I.vars, b, catalog b)

variable (C : CA_rt Token)

def program (I : Instance) (i : ℕ) : Code :=
  (quantify C (params I))^[i] (verifier (input I).2)

def solve (I : Instance) : Bool :=
  eval (program C I (blockSize I.vars)) []

private theorem blocks (search : Search C) (I : Instance) (i : ℕ) (h : Word Bool) :
    eval (program C I i) h = true ↔
      ∃ w : Word Bool, w.length = i * blockSize I.vars ∧ checks I (w ++ h) = true := by
  induction i generalizing h with
  | zero =>
    change eval (verifier (input I).2) h = true ↔ _
    simp [verifier_spec, checks]
  | succ i ih =>
    let b := blockSize I.vars
    have next : program C I (i+1) = quantify C (I.vars,b,catalog b) (program C I i) :=
      Function.iterate_succ_apply' _ _ _
    rw [next, quantify_spec C search, Nat.succ_mul]
    constructor
    · rintro ⟨y,hy,hit⟩
      obtain ⟨w,hw,ok⟩ := (ih _).mp hit
      refine ⟨w ++ y, by rw [List.length_append, hw, hy], ?_⟩
      rw [← List.append_assoc, truncate] at ok
      exact ok
    · rintro ⟨w,hw,ok⟩
      let n := i*b
      have size : w.length = n+b := hw
      refine ⟨w.drop n, by rw [List.length_drop, size, Nat.add_sub_cancel_left], (ih _).mpr ?_⟩
      refine ⟨w.take n, List.length_take_of_le (by omega), ?_⟩
      rw [← List.append_assoc, List.take_append_drop, truncate]
      exact ok

theorem solve_spec (search : Search C) (I : Instance) :
    solve C I = true ↔ Satisfiable I := by
  rw [solve, blocks C search]
  simp only [List.append_nil]
  exact all_assignments I _ (Nat.lt_succ_sqrt I.vars).le

end
end CellularAutomata.Separation.SAT
