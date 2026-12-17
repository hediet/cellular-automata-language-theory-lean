import CellularAutomata.proofs.advice_theory.fractional.late
import CellularAutomata.proofs.advice_theory.fractional.window

namespace CellularAutomata.Fractional

namespace Echo

variable {h : ℕ}

/-- Two even marks, followed by `h` independent odd payload bits. -/
def family (a : ℕ) (x : Fin h → Bool) : Word Bool :=
  let b := a+2*h
  List.ofFn fun i : Fin (3+2*b+8*h) =>
    if i.val % 2 = 0 then decide (i.val = 2*a ∨ i.val = 2*b)
    else if hi : 2*b+3 ≤ i.val ∧ (i.val-(2*b+3))/2 < h then
      x ⟨(i.val-(2*b+3))/2,hi.2⟩ else false

@[simp] theorem length_family (a : ℕ) (x : Fin h → Bool) :
    (family a x).length = 3+2*(a+2*h)+8*h := List.length_ofFn

theorem common (a : ℕ) (x y : Fin h → Bool) :
    (family a x).take (2*(a+2*h)+1) = (family a y).take (2*(a+2*h)+1) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp at hi
  simp [family,show ¬2*(a+2*h)+3 ≤ i by omega]

private theorem marks (a : ℕ) (x : Fin h → Bool) (p : ℕ) :
    bit (family a x) p ↔ p = a ∨ p = a+2*h := by
  unfold bit
  by_cases hp : 2*p < (family a x).length
  · rw [List.getElem?_eq_getElem hp]
    simp [family]
  rw [List.getElem?_eq_none (by omega : (family a x).length ≤ 2*p)]
  simp at hp
  simp only [reduceCtorEq,false_iff]
  omega

/-- The same output prefix recovers every payload coordinate. -/
theorem recover (a : ℕ) (x : Fin h → Bool) (j : Fin h) :
    (witness (family a x))[2*(a+2*h-(2*j.val+1))]'(by simp;omega) = x j := by
  let b := a+2*h
  let p := b-(2*j.val+1)
  let w := family a x
  have ha : a ≤ p := by dsimp [p,b]; omega
  have hp : p < b := by dsimp [p,b]; omega
  have hb : bit w b := (marks a x b).mpr (.inr rfl)
  have last : ¬seen w (b+1) := by
    rintro ⟨c,hc,bc⟩
    have := (marks a x c).mp bc
    omega
  have one (q : ℕ) (lo : a ≤ q) (hi : q < b) :
      seen w (q+1) ∧ ¬many w (q+1) := by
    refine ⟨⟨b,hi,hb⟩,?_⟩
    rintro ⟨c,hc,bc,sc⟩
    have eq : c = b := ((marks a x c).mp bc).resolve_left (by omega)
    exact last (eq ▸ sc)
  have fr : Frame (scan.advice w) a b := by
    refine ⟨(tag_eq w a).2.2.mpr ⟨(marks a x a).mpr (.inl rfl),one a le_rfl (by omega)⟩,
      by omega,(tag_eq w b).2.1.mpr ⟨hb,last⟩,?_⟩
    simp [w,b]; omega
  have key := read fr p ((tag_eq w p).1.mpr (one p ha hp)) (2*b+3+2*j.val)
    (by dsimp [p]; omega) (by simp [w,b]; omega)
  refine key.trans ?_
  have mod : (2*b+3+2*j.val)%2 ≠ 0 := by omega
  simp [w,family,b] at mod ⊢

theorem not_late : ¬Late witness := by
  rintro ⟨D,_,S,inst,code,bound⟩
  let h := Fintype.card S
  let a := D*(2+8*h)
  let k := 2*(a+2*h)+1
  have inject : Function.Injective (fun x : Fin h → Bool => code k (family a x)) := by
    intro x y eq
    have hd : D*((family a x).length-k) ≤ (family a x).length := by
      rw [length_family,show 3+2*(a+2*h)+8*h-k = 2+8*h by unfold k;omega]
      unfold a; omega
    have out := bound k (family a x) (family a y) (by simp) (by simp [k];omega)
      hd (common a x y) eq
    funext j
    have entry := List.getElem_of_eq out
      (show 2*(a+2*h-(2*j.val+1)) < ((witness (family a x)).take k).length by
        simp [k];omega)
    simpa only [List.getElem_take,recover] using entry
  have le := Fintype.card_le_of_injective _ inject
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at le
  exact (Nat.lt_two_pow_self (n := h)).not_ge le

end Echo

theorem finiteStage_ssubset_rtClosed :
    finiteStageAdvices Bool Bool ⊂ Advice.rtClosedAdvices Bool Bool := by
  refine ⟨finiteStage_subset_rtClosed,fun subset => ?_⟩
  obtain ⟨_,stages⟩ := subset (show Echo.witness ∈ Advice.rtClosedAdvices Bool Bool from
    ⟨Echo.sample_closed Echo.stream false⟩)
  exact Echo.not_late stages.late

theorem singleStage_ssubset_rtClosed :
    singleStageAdvices Bool Bool ⊂ Advice.rtClosedAdvices Bool Bool :=
  Set.ssubset_of_subset_of_ssubset singleStage_subset_finiteStage finiteStage_ssubset_rtClosed

end CellularAutomata.Fractional
