import CellularAutomata.proofs.advice_theory.fuel.limit
import CellularAutomata.proofs.advice_theory.fuel.diagonal

/-!
# A noncomputable row, but no oracle

One fixed header suffices to approximate, simultaneously in all columns,
whether each program-input pair returns zero. There is no computable way
even to pick one correct finite sample per column.
-/

namespace CellularAutomata.Fuel

open Nat.Partrec Denumerable

noncomputable def returnsZero (n : ℕ) : Bool :=
  @decide (0 ∈ universal n) (Classical.propDecidable _)

theorem returnsZero_not_computable : ¬Computable returnsZero := by
  intro hc
  obtain ⟨r,hr⟩ := universal_meets ((Primrec.dom_finite Bool.toNat).to_comp.comp hc)
  by_cases hz : 0 ∈ universal r
  · have eq := Part.mem_unique hr hz
    simp [returnsZero,hz] at eq
  · simp [returnsZero,hz] at hr

theorem returnsZero_limit : LimitComputable (fun _ => returnsZero) := by
  let test (z : ℕ × ℕ × ℕ) :=
    decide (Code.evaln z.2.2 (ofNat Code z.2.1.unpair.1) z.2.1.unpair.2 = some 0)
  have pair : Primrec fun z : ℕ × ℕ × ℕ => z.2.1.unpair :=
    Primrec.unpair.comp (Primrec.fst.comp .snd)
  have hc : Primrec test :=
    (Primrec.eq.comp (Code.primrec_evaln.comp (((Primrec.snd.comp .snd).pair
      ((Primrec.ofNat Code).comp (Primrec.fst.comp pair))).pair (Primrec.snd.comp pair)))
        (.const (some 0))).decide
  refine ⟨test,hc.to_comp,?_⟩
  intro x i
  by_cases h : 0 ∈ universal i
  · obtain ⟨N,hN⟩ := Code.evaln_complete.mp h
    refine ⟨N,fun t ht => ?_⟩
    have hit : Code.evaln t (ofNat Code i.unpair.1) i.unpair.2 = some 0 :=
      Code.evaln_mono ht hN
    simp [test,hit,returnsZero,h]
  · refine ⟨0,fun t _ => ?_⟩
    have miss : Code.evaln t (ofNat Code i.unpair.1) i.unpair.2 ≠ some 0 :=
      fun e => h (Code.evaln_sound e)
    simp [test,miss,returnsZero,h]

theorem no_samples {α : Type} [Alphabet α] [Primcodable α] {A : Advice α Bool}
    (cl : A.rt_closed) {p : ℕ → ℕ} (hp : Computable p) :
    ∀ W : ℕ → Word α, Computable W →
      ¬∀ i, (A (W i))[p i]? = some (returnsZero i) := by
  intro W hw correct
  apply returnsZero_not_computable
  apply ((Primrec.list_getD false).to_comp.comp ((A.primrec_of_rt_closed cl).to_comp.comp hw)
    hp).of_eq
  intro i
  rw [List.getD_eq_getElem?_getD,correct]
  rfl

theorem IsUniversalTape.no_computable_samples {A : Advice Bool Bool} (univ : IsUniversalTape A)
    (cl : A.rt_closed) :
    ∃ r, (∀ i, Settles A r i (returnsZero i)) ∧
      ∀ W : ℕ → Word Bool, Computable W →
        ¬∀ i, (A (W i))[r+1+i]? = some (returnsZero i) := by
  obtain ⟨e,he⟩ := univ.presents returnsZero_limit
  let r := Nat.pair e 0
  exact ⟨r,he 0,no_samples cl (Primrec.nat_add.comp (.const (r+1)) .id).to_comp⟩

end CellularAutomata.Fuel
