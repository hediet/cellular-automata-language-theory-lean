import CellularAutomata.proofs.advice_theory.chunks.indexed.search

/-! # Counting constant-width fibres of an indexed family -/

namespace CellularAutomata.Indexed

open MenuTests

set_option linter.concreteInstances false

variable {X α I : Type} [Alphabet X] {n : Word X → ℕ}

namespace Qty

theorem sum (s : Finset I) (f : Word X → I → ℕ)
    (each : ∀ i, Qty fun w => f w i) : Qty fun w => ∑ i ∈ s, f w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (X := X))
  | insert a s out ih => simpa only [Finset.sum_insert out] using (each a).add ih

theorem list (s : List I) (f : Word X → I → ℕ)
    (each : ∀ i ∈ s, Qty fun w => f w i) : Qty fun w => (s.map (f w)).sum := by
  induction s with
  | nil => exact zero
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (each i List.mem_cons_self).add (ih fun j hj => each j (List.mem_cons_of_mem _ hj))

variable [Collapsed]

theorem histogram (h : Qty n) (k : ℕ) (f : Word X → ℕ → ℕ)
    (small : ∀ w i, f w i ≤ k) (each : ∀ j, Queries fun w i => j < f w i) :
    Qty fun w => ∑ i ∈ Finset.range (n w), f w i := by
  let count := fun w j => ((Finset.range (n w)).filter fun i => j < f w i).card
  refine (sum (Finset.range k) count (fun j => h.count (each j))).congr fun w _ => ?_
  unfold count
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ((Finset.range k).filter fun j => j < f w i) = Finset.range (f w i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp (fun lt => lt.trans_le (small w i))
  rw [← Finset.card_filter,e,Finset.card_range]

theorem finite (k : ℕ) (le : ∀ w, n w ≤ k) (each : ∀ j, Test fun w => j < n w) : Qty n := by
  refine of_lt (const k) le ?_
  intro Y _ i π hi
  refine (Test.any fun j : Fin k =>
    (hi.eq (const j.val)).conj ((each j.val).pull π)).congr fun w => ?_
  exact ⟨fun ⟨_,eq,lt⟩ => eq.symm ▸ lt,fun lt => ⟨⟨_,lt.trans_le (le _)⟩,rfl,lt⟩⟩

theorem product_count [Fintype I] (h : Qty n) (P : Word X → ℕ × I → Prop)
    [∀ w, DecidablePred (P w)]
    (t : ∀ j, Queries fun w i => P w (i,j)) :
    Qty fun w => (((Finset.range (n w)) ×ˢ Finset.univ).filter (P w)).card := by
  let f := fun w j => ((Finset.range (n w)).filter fun i => P w (i,j)).card
  refine (sum Finset.univ f fun j => h.count (t j)).congr fun w _ => ?_
  unfold f
  simp only [Finset.card_filter,Finset.sum_product]
  rw [Finset.sum_comm]

end Qty

theorem Search.card [Alphabet α] [Collapsed] {S : Word X → Finset (Word α)}
    (h : Search S) (k : ℕ) (small : ∀ w, (S w).card ≤ k) :
    Qty fun w => (S w).card := Qty.finite k small h.more

end CellularAutomata.Indexed
