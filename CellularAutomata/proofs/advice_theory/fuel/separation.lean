import CellularAutomata.proofs.advice_theory.fuel.batch
import CellularAutomata.proofs.advice_theory.fuel.recurrence
import CellularAutomata.proofs.advice_theory.fractional.late

/-!
# A single movable one programs a whole late window

First use recurrence to obtain a fuel length for each of the `2^k`
possible outputs, with the same header throughout. Move the last field
boundary to supply that fuel and absorb the difference in a trailing
field. All inputs now have the same length, and agree up to the end of
the output window. An initial field moves that window arbitrarily late.
-/

namespace CellularAutomata.Fuel

open Fractional

/-- For a common prefix `p` and a fixed suffix length `t+1`, moving the
only one in the suffix realizes every assignment to the last `k` cells
of the prefix. The prefix fraction can be arbitrarily close to one. -/
def FullLate (B : Advice Bool Bool) : Prop :=
  ∀ D k : ℕ, ∃ (p : Word Bool) (t : ℕ), k ≤ p.length ∧ D*(t+1) ≤ p.length+(t+1) ∧
    ∀ v : Fin k → Bool, ∃ s ≤ t,
      ((B (p ++ query s (List.replicate (t-s) false))).drop (p.length-k)).take k = List.ofFn v

variable {A : Advice Bool Bool}

theorem FullLate.not_late (h : FullLate A) : ¬ Late A := by
  rintro ⟨D,_,S,inst,c,bound⟩
  let k := Fintype.card S
  obtain ⟨p,t,hk,late,fill⟩ := h D k
  choose s le out using fill
  let w := fun v => p ++ query (s v) (List.replicate (t-s v) false)
  have len (v) : (w v).length = p.length+(t+1) := by simp [w]; have := le v; omega
  have pref (v) : (w v).take p.length = p := List.take_left
  have inj : Function.Injective (fun v => c p.length (w v)) := by
    intro u v eq
    have same := bound p.length (w u) (w v) (by rw [len,len]) (by rw [len]; omega)
      (by rw [len,Nat.add_sub_cancel_left]; exact late) ((pref u).trans (pref v).symm) eq
    have tail := congrArg (List.drop (p.length-k)) same
    rw [List.drop_take,List.drop_take,show p.length-(p.length-k) = k by omega] at tail
    exact List.ofFn_injective ((out u).symm.trans (tail.trans (out v)))
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at size
  exact (Nat.lt_two_pow_self (n := k)).not_ge size

theorem FullLate.not_fractional (h : FullLate A) : A ∉ finiteStageAdvices Bool Bool :=
  fun ⟨_,hs⟩ => h.not_late hs.late

namespace Batch

theorem full (univ : IsUniversalTape A) (cl : A.rt_closed) : FullLate (run A) := by
  obtain ⟨_|r,pos,reach⟩ := univ.recurrence cl (Primrec₂.const 0).to_comp
  · omega
  intro D k
  have expose (v : Fin k → Bool) :
      ∃ s, ((A (field (r,k+s))).drop (r+1+1)).take k = List.ofFn v := by
    obtain ⟨n,hn,out⟩ := reach (List.ofFn v) k
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨s,?_⟩
    simpa [field,hs] using out (List.replicate n false) (by simp) (by simp)
  choose s out using expose
  let t := Finset.univ.sup s
  let pad := D*(t+1)
  let p := true :: (List.replicate pad false ++ true :: query r (List.replicate k false))
  have len : p.length = pad+1+(r+1+1)+k := by simp [p]; omega
  refine ⟨p,t,by omega,by omega,fun v => ⟨s v,Finset.le_sup (Finset.mem_univ v),?_⟩⟩
  let start := A (true :: List.replicate pad false)
  have whereAt : p.length-k = start.length+(r+1+1) := by simp [start,len]
  rw [← single pad r k (s v) (t-s v),spec,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc,whereAt,← List.drop_drop,List.drop_left,
    List.drop_append_of_le_length (by simp [field]),List.take_append_of_le_length (by simp [field])]
  exact out v

theorem each_not_fractional (univ : IsUniversalTape A) (cl : A.rt_closed) :
    Fields.each A ∉ finiteStageAdvices (Bool × Bool) Bool := by
  rintro ⟨_,stages⟩
  have first : SingleStageAt ⟨1,2,4,by decide,by decide⟩ prepare.advice :=
    twoStage_subset_singleStageAt _ ⟨prepare,rfl⟩
  exact (full univ cl).not_late ((Stages.single first).late.comp stages.late)

end Batch

/-- The same binary advice supports ordinary tape programs, arbitrarily
many independent jobs, and maximal variation on a late output window.
Neither it nor the raw field restart belongs to any finite fractional
pipeline. Each requires only one locally clocked packet layer. -/
theorem binary_tape (band : Band) :
    ∃ A ∈ prefixLTAdvices band Bool Bool, IsUniversalTape A ∧
      (Fields.each A).IsThreeStage ∧ Fields.each A ∉ finiteStageAdvices (Bool × Bool) Bool ∧
      (Batch.run A).IsThreeStage ∧ IsUniversalTape (Batch.run A) ∧
      FullLate (Batch.run A) ∧ Batch.run A ∉ finiteStageAdvices Bool Bool := by
  obtain ⟨A,univ,mem,fields,uniform⟩ := universal_tape band
  have fill := Batch.full univ uniform.toRtClosed
  exact ⟨A,mem,univ,fields,Batch.each_not_fractional univ uniform.toRtClosed,
    Batch.threeStage fields,Batch.universal univ,fill,fill.not_fractional⟩

end CellularAutomata.Fuel
