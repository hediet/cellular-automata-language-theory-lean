import CellularAutomata.proofs.advice_theory.chunks.indexed.cells
import CellularAutomata.proofs.advice_theory.chunks.indexed.search
import CellularAutomata.proofs.advice_theory.fractional.log_counter
import CellularAutomata.proofs.uniform_local.pace.ballot

/-!
# Indexing the binary counter labels

Gate `d` reports bit `d`. Counting its changes up to `n` gives the
quotient by `2^d`, without ever representing that possibly huge power.
-/

namespace CellularAutomata.Indexed

open UniformLocal.Pace

set_option linter.concreteInstances false

variable {X α I : Type} [Alphabet X] [Collapsed] {n k : Word X → ℕ}

namespace Qty

theorem testBit (a : Qty n) (b : Qty k) : Letter fun w => (n w).testBit (k w) := by
  obtain ⟨C,spec⟩ := Fractional.LogCounter.binary_reader
  exact ((Row.replicate a.succ ()).cell C (a.add b) b.coord).congr fun _ => spec ..

omit [Collapsed] in
private theorem flips (d m : ℕ) :
    ((Finset.range m).filter fun i => i.testBit d ≠ (i+1).testBit d).card = m / 2^d := by
  simp only [Finset.card_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.succ_div]
    split_ifs <;> simp_all
    omega

theorem divPow (a : Qty n) (b : Qty k) : Qty fun w => n w / 2^k w := by
  refine (a.count (P := fun w i => i.testBit (k w) ≠ (i+1).testBit (k w)) ?_).congr
    fun _ _ => flips ..
  intro Y _ i π hi
  exact ((hi.testBit (b.lift π)).pair (hi.succ.testBit (b.lift π))).test fun z => z.1 ≠ z.2

theorem digits (a : Qty n) (b : Qty k) : Row fun w => Counter.digits (n w) (k w) :=
  Row.range a (fun w j => (k w).testBit (n w-1-j)) fun π i =>
    (b.lift π).testBit (((a.lift π).sub (Qty.const 1)).sub i)

end Qty

theorem Search.tabulate [DecidableEq α] (h : Qty n) (f : Word X → ℕ → Word α)
    (g : ∀ {Y} [Alphabet Y] {i : Word Y → ℕ} (π : Y → X), Qty i →
      Row fun w => f (w.map π) (i w)) :
    Search fun w => (Finset.range (n w)).image (f w) := by
  refine (Search.range h (fun w i => {f w i}) fun π i =>
    Search.single (g π i)).congr fun _ => Finset.biUnion_singleton

theorem Search.grid [DecidableEq α] [Fintype I] (h : Qty n)
    (f : Word X → ℕ × I → Word α)
    (g : ∀ j, ∀ {Y} [Alphabet Y] {i : Word Y → ℕ} (π : Y → X), Qty i →
      Row fun w => f (w.map π) (i w,j)) :
    Search fun w => ((Finset.range (n w)) ×ˢ Finset.univ).image (f w) := by
  refine (Search.finite Finset.univ
    (fun w j => (Finset.range (n w)).image fun i => f w (i,j)) fun j =>
    Search.tabulate h _ (g j)).congr fun w => ?_
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_product,Finset.mem_univ,
    Prod.exists,true_and,and_true]
  grind

theorem Qty.options (a : Qty n) (b : Qty k) (g : ℕ) :
    Search fun w => Ballot.options (n w) (k w) g := by
  refine (Search.grid a (I := Fin (2^g)) (fun w z => Counter.ink (k w) g z.1 z.2)
    (fun j => fun π i =>
      ((b.lift π).digits i).append ((Qty.const g).digits (Qty.const j.val)))).congr fun w => ?_
  ext x
  simp only [Ballot.options,Finset.mem_image,Finset.mem_product,Finset.mem_range,
    Finset.mem_univ,Prod.exists,true_and,and_true]
  exact ⟨fun ⟨i,j,lt,eq⟩ => ⟨⟨i,lt⟩,j,eq⟩,fun ⟨i,j,eq⟩ => ⟨i,j,i.isLt,eq⟩⟩

theorem Row.part [Alphabet α] {v : Word X → Word α} (h : Row v) (a : Qty n) :
    Search fun w => Counter.part (v w) (n w) := by
  unfold Counter.part
  refine Search.range a _ fun π d => ?_
  have x := h.lift π
  refine Search.tabulate (x.length.divPow d).succ _ fun σ j => ?_
  exact (x.lift σ).zip ((((a.lift π).sub d).lift σ).digits j)

end CellularAutomata.Indexed
