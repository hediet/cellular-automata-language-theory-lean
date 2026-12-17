import CellularAutomata.proofs.advice_theory.fuel.lengths
import CellularAutomata.proofs.advice_theory.fuel.noncomputable

/-!
# Sharp limits on length-only advice

The left field can fill all fixed positions with a prescribed limit
sequence. Alternatively, one and the same machine can serve *every*
limit-computable matrix by coding the program and both indices into a
position. There are no input queries, even on a one-letter alphabet.
The right field still realizes all finite patterns near the moving end.
-/

namespace CellularAutomata.Fuel

variable {α : Type} [Alphabet α] {d : ℕ → ℕ}

/-- The converse needs neither length-only behavior nor a local compiler.
One graph test of strong RT closure gives effective finite samples. -/
theorem limit_of_fixed {A : Advice α Bool} (cl : A.rt_closed)
    {p : ℕ → ℕ → ℕ} (hp : Computable₂ p) {g : ℕ → ℕ → Bool}
    (bits : ∀ x i, FixedBit A (p x i) (g x i)) : LimitComputable g := by
  let _ : Primcodable α := Primcodable.ofEquiv _ (Fintype.equivFin α)
  let pad := fun n => List.replicate n (default : α)
  have pads : Primrec pad := by
    simpa [pad] using Primrec.list_map Primrec.list_range (Primrec₂.const (default : α))
  let test := fun z : ℕ × ℕ × ℕ => (A (pad z.2.2)).getD (p z.1 z.2.1) false
  have hc : Computable test := (Primrec.list_getD false).to_comp.comp
    ((A.primrec_of_rt_closed cl).to_comp.comp (pads.to_comp.comp (Computable.snd.comp .snd)))
    (hp.comp .fst (Computable.fst.comp .snd))
  refine ⟨test,hc,fun x i => ?_⟩
  obtain ⟨N,hN⟩ := bits x i
  refine ⟨N,fun t ht => ?_⟩
  simp only [test,List.getD_eq_getElem?_getD,hN (pad t) (by simpa [pad]),Option.getD_some]

/-- Exact power when *every* fixed cell must converge. Even with this
requirement the advice need not belong to any fractional pipeline. -/
theorem stream_iff (α : Type) [Alphabet α] (hd : Computable d) (u : ℕ → Bool) :
    LimitComputable (fun _ => u) ↔
      ∃ A : Advice α Bool, A.IsThreeStage ∧ LengthOnly A ∧ FullLengths A d ∧
        ∀ i, FixedBit A i (u i) := by
  constructor
  · rintro ⟨h,hc,hs⟩
    obtain ⟨A,stage,len,full,bits⟩ := length_tape_with α hd
      (f := fun z => h (0,z)) (hc.comp ((Computable.const 0).pair .id))
    exact ⟨A,stage,len,full,fun i => bits i _ (hs 0 i)⟩
  · rintro ⟨_,stage,_,_,bits⟩
    exact limit_of_fixed stage.uniform.toRtClosed (p := fun _ i => i) .snd (fun _ => bits)

/-- A *single* binary-output advice for all matrices. Cells belonging to
other programs need not converge. No computable stabilization time is used. -/
theorem universal_table (α : Type) [Alphabet α] (hd : Computable d) :
    ∃ A : Advice α Bool, A.IsThreeStage ∧ LengthOnly A ∧ FullLengths A d ∧
      ∀ g, LimitComputable g ↔
        ∃ e, ∀ x i, FixedBit A (Nat.pair (Nat.pair e x) i) (g x i) := by
  obtain ⟨_,hf,all⟩ := Tape.universal_columns
  obtain ⟨A,stage,len,full,bits⟩ := length_tape_with α hd hf.to_comp
  refine ⟨A,stage,len,full,fun g => ⟨fun hg => ?_,?_⟩⟩
  · obtain ⟨e,he⟩ := all g hg
    exact ⟨e,fun x i => bits _ _ (he x i)⟩
  · rintro ⟨e,he⟩
    exact limit_of_fixed stage.uniform.toRtClosed (p := fun x i => Nat.pair (Nat.pair e x) i)
      (Primrec₂.natPair.comp (Primrec₂.natPair.comp (.const e) .fst) .snd).to_comp he

/-- With only the length as input, every coordinate can stabilize while
even choosing *one* correct sample word per coordinate is uncomputable. -/
theorem no_sample_stream (hd : Computable d) :
    ∃ A : Advice Unit Bool, A.IsThreeStage ∧ FullLengths A d ∧
      (∀ i, FixedBit A i (returnsZero i)) ∧
      ∀ W : ℕ → Word Unit, Computable W → ¬∀ i, (A (W i))[i]? = some (returnsZero i) := by
  obtain ⟨A,stage,_,full,bits⟩ := (stream_iff Unit hd returnsZero).mp returnsZero_limit
  exact ⟨A,stage,full,bits,no_samples stage.uniform.toRtClosed Computable.id⟩

end CellularAutomata.Fuel
