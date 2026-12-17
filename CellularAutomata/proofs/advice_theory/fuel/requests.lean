import CellularAutomata.proofs.advice_theory.fuel.tape

/-!
# Simultaneous requests at one header

Search for witnesses for a countable list of computable tests. Print
the requested row of the least test not yet witnessed. At the diagonal
input an unsatisfied request would eventually take priority forever,
so its requested row would stabilize. If stabilization suffices to meet
that request, this is impossible.
-/

namespace CellularAutomata.Fuel

open Nat.Partrec

namespace Requests

variable (c : Code)

private def seen (z : ℕ × ℕ) (j : ℕ) :=
  (List.range (z.2+1)).any fun s =>
    decide (Code.evaln z.2 c (Nat.pair z.1 (Nat.pair j s)) = some 1)

private def first (r t : ℕ) :=
  (List.range (t+1)).findIdx fun j => !(seen c (r,t) j)

private theorem primitive : Primrec₂ (first c) := by
  have test : Primrec₂ (seen c) := by
    unfold Primrec₂ seen
    apply Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp .fst)))
    unfold Primrec₂
    have params : Primrec fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.1 := Primrec.fst.comp .fst
    exact (Primrec.eq.comp (Code.primrec_evaln.comp
      (((Primrec.snd.comp params).pair (.const c)).pair
        (Primrec₂.natPair.comp (Primrec.fst.comp params)
          (Primrec₂.natPair.comp (Primrec.snd.comp .fst) .snd)))) (.const (some 1))).decide
  exact Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp .snd))
    (Primrec.not.comp (test.comp .fst .snd)).to₂

variable {p : ℕ × ℕ × ℕ → Bool}
  (spec : ∀ r j s, c.eval (Nat.pair r (Nat.pair j s)) = Part.some (p (r,j,s)).toNat)
include spec

private theorem witnessed (r j : ℕ) (h : ∃ s, p (r,j,s)) :
    ∃ N, ∀ t ≥ N, seen c (r,t) j = true := by
  obtain ⟨s,hs⟩ := h
  have hit : 1 ∈ c.eval (Nat.pair r (Nat.pair j s)) := by
    rw [spec,hs]; exact Part.mem_some _
  obtain ⟨k,hk⟩ := Code.evaln_complete.mp hit
  refine ⟨max s k,fun t ht => List.any_eq_true.mpr ⟨s,List.mem_range.mpr (by dsimp; omega),?_⟩⟩
  exact decide_eq_true (Code.evaln_mono (Nat.max_le.mp ht).2 hk)

private theorem missing (r : ℕ) (bad : ∃ j, ¬∃ s, p (r,j,s)) :
    ∃ j, (¬∃ s, p (r,j,s)) ∧ ∃ N, ∀ t ≥ N, first c r t = j := by
  classical
  let j := Nat.find bad
  have none : ¬∃ s, p (r,j,s) := Nat.find_spec bad
  have before (i : Fin j) := witnessed c spec r i (not_not.mp (Nat.find_min bad i.isLt))
  choose N hN using before
  refine ⟨j,none,max j (Finset.univ.sup N),?_⟩
  intro t ht
  apply (List.findIdx_eq (show j < (List.range (t+1)).length by simp; omega)).mpr
  simp only [List.getElem_range,Bool.not_eq_true',Bool.not_eq_false']
  constructor
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨s,_,hs⟩ := List.any_eq_true.mp h
    have hit := Code.evaln_sound (x := 1) (of_decide_eq_true hs)
    rw [spec,Part.mem_some_iff,eq_comm,Bool.toNat_eq_one] at hit
    exact none ⟨s,hit⟩
  · exact fun i hi => hN ⟨i,hi⟩ t ((Finset.le_sup (Finset.mem_univ _)).trans (Nat.max_le.mp ht).2)

end Requests

open Requests

/-- One header meets every request in a computable list. Both the
requested stream and the test may depend on that very header. -/
theorem IsUniversalTape.meets {A : Advice Bool Bool} (univ : IsUniversalTape A)
    {target test : ℕ × ℕ × ℕ → Bool} (ht : Computable target) (hp : Computable test)
    (enough : ∀ r j, (∀ i, Settles A r i (target (r,j,i))) → ∃ s, test (r,j,s)) :
    ∃ r > 0, ∀ j, ∃ s, test (r,j,s) := by
  obtain ⟨c,spec⟩ := Tape.program hp
  have self : Primrec fun z : ℕ × ℕ × ℕ => Nat.pair z.1 z.1 :=
    Primrec₂.natPair.comp .fst .fst
  have next := (primitive c).comp self (Primrec.snd.comp .snd)
  have program := ht.comp (self.pair (next.pair (Primrec.fst.comp .snd))).to_comp
  obtain ⟨e,pos,he⟩ := univ _ program
  let r := Nat.pair e e
  refine ⟨r,pos.trans_le (Nat.left_le_pair _ _),?_⟩
  by_contra! bad
  obtain ⟨j,absent,N,hn⟩ := missing c spec r (by simpa using bad)
  apply absent
  apply enough
  intro i
  apply he e i
  exact ⟨N,fun t h => by dsimp; rw [hn t h]⟩

end CellularAutomata.Fuel
