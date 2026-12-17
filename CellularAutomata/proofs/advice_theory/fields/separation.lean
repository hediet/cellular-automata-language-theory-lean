import CellularAutomata.proofs.advice_theory.fields.prefix
import CellularAutomata.proofs.advice_theory.fractional.separation
import CellularAutomata.proofs.advice_theory.fractional.late

namespace CellularAutomata.Fields

open CellAutomaton Fractional MarkedPrefix RevNotFiniteFutureVariation

variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

/-- Start the second field at the first letter unequal to `a`. -/
def firstChange (a : α) : CArtTransducer α (α × Bool) where
  Q := Option α × Bool
  embed x := (x,true)
  δ _ c r := (r.1,c.2 && decide (c.1 = some a))
  project c := (c.1.getD default,c.2 && decide (c.1 ≠ some a))

theorem firstChange_spec {a b : α} (hab : a ≠ b) (r : ℕ) (v : Word α) :
    (firstChange a).trace_rt (List.replicate r a ++ b::v) =
      List.replicate r (a,false) ++ (b,true)::v.map (fun x => (x,false)) := by
  let w := List.replicate r a ++ b::v
  let C := firstChange a
  have raw (t : ℕ) (p : ℤ) : (C.nextt w t p).1 = word_to_config w (p+t) := by
    induction t generalizing p with
    | zero => rw [Nat.cast_zero,add_zero];rfl
    | succ t ih =>
      rw [nextt_succ,next_apply]
      change (C.nextt w t (p+1)).1 = _
      rw [ih,show p+1+(t:ℤ) = p+↑(t+1:ℕ) by omega]
  have entry (t : ℕ) (ht : t < w.length) : (C.nextt w t 0).1 = some w[t] := by
    rw [raw,zero_add,word_to_config_natcast_eq ht]
  have state (t : ℕ) : (C.nextt w t 0).2 = decide (t ≤ r) := by
    induction t with
    | zero => simp [C,firstChange,embed_config]
    | succ t ih =>
      rw [nextt_succ,next_apply]
      change ((C.nextt w t 0).2 && decide ((C.nextt w t 0).1 = some a)) = _
      rw [ih]
      rcases lt_trichotomy t r with h|rfl|h
      · rw [entry t (by simp [w];omega)]
        simp [w,List.getElem_append_left,h,h.le]
      · rw [entry t (by simp [w])]
        simp [w,List.getElem_append_right,hab.symm]
      · simp [h.not_ge,show ¬ t+1 ≤ r by omega]
  apply List.ext_getElem (by simp)
  intro i hi _
  have hin : i < w.length := by simpa [w] using hi
  change (C.trace_rt w)[i]'(by simpa using hin) = _
  simp only [trace_rt,List.getElem_map,List.getElem_range,trace_eq_comp,comp_apply]
  change ((C.nextt w i 0).1.getD default,(C.nextt w i 0).2 &&
    decide ((C.nextt w i 0).1 ≠ some a)) = _
  rw [entry i hin,state]
  rcases lt_trichotomy i r with h|rfl|h
  · simp [w,List.getElem_append_left,h]
  · simp [w,List.getElem_append_right,hab.symm]
  · obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le h
    have e : i-r = j+1 := by omega
    simp [w,List.getElem_append_right,h.le,h.not_ge,e]

noncomputable def reversal (band : Band) (a : α) (code : α → Γ) (blank : Γ) :=
  (firstChange a).advice.compose
    (each (prefixTransform band.selector.lengths ((Advice.rev α).map code) blank))

theorem reversal_threeStage (band : Band) (a : α) (code : α → Γ) (blank : Γ) :
    (reversal band a code blank).IsThreeStage := by
  have h := band_threeStage band (show ((Advice.rev α).map code).IsRtAdvice from
    Advice.rev_is_rt_advice.map code).toLtAdvice blank
  unfold reversal
  rw [← ca_to_two_stage_advice_eq]
  exact h.precompose _

/-- Already two fields defeat every finite fractional pipeline. The
initial constant field moves a fixed-length reversal arbitrarily late. -/
theorem reversal_not_late (band : Band) {a b : α} (code : α → Γ)
    (different : code a ≠ code b) (blank : Γ) : ¬Late (reversal band a code blank) := by
  rintro ⟨D,_,S,inst,c,bound⟩
  let N := Fintype.card S
  let p := b :: List.replicate N a
  let A := prefixTransform band.selector.lengths ((Advice.rev α).map code) blank
  obtain ⟨n,room⟩ := exists_long_prefix band (2*p.length)
  have hp : p.length = N+1 := by simp [p]
  have hn := band.selector.lengths.bound n
  have expose (j : Fin (N+1)) : ∃ tail, (p ++ tail).length = n ∧
      (A (p ++ tail)).take p.length = suffixFamily (code a) (code b) (N+1) j.val := by
    obtain ⟨tail,len,out⟩ := expose_word band.selector.lengths code blank p
      (suffixFamily a b (N+1) j.val) ((suffixFamily_length a b j.isLt.le).trans hp.symm) room
    exact ⟨tail,len,by simpa [rel_repr,A,suffixFamily] using out⟩
  choose tail len out using expose
  let r := D*n
  let z := List.replicate r a
  let w := fun j => z ++ (p ++ tail j)
  let k := r+p.length
  have size (j) : (w j).length = r+n := by simp [w,z,len]
  have input (j) : (w j).take k = z ++ p := by
    rw [show w j = (z ++ p) ++ tail j by simp [w],List.take_left' (by simp [k,z])]
  have output (j) : ((reversal band a code blank) (w j)).take k =
      A z ++ suffixFamily (code a) (code b) (N+1) j.val := by
    change (each A ((firstChange a).trace_rt
      (List.replicate r a ++ b::(List.replicate N a ++ tail j)))).take k = _
    rw [firstChange_spec (fun h => different (congrArg code h)),each_two]
    change (A z ++ A (p ++ tail j)).take k = _
    rw [List.take_append,List.take_of_length_le (by simp [k,z]),
      show k-(A z).length = p.length by simp [k,z],out]
  have inject : Function.Injective (fun j => c k (w j)) := by
    intro i j eq
    have hd : D*((w i).length-k) ≤ (w i).length := by
      rw [size]
      have := Nat.mul_le_mul_left D (show r+n-k ≤ n by unfold k;omega)
      unfold r at *; omega
    have hs := bound k (w i) (w j) (by rw [size,size]) (by rw [size];unfold k;omega)
      hd ((input i).trans (input j).symm) eq
    rw [output,output,List.append_cancel_left_eq] at hs
    exact Fin.ext (suffixFamily_injective _ _ different _ i.isLt.le j.isLt.le hs)
  have bad := Fintype.card_le_of_injective _ inject
  rw [Fintype.card_fin] at bad
  exact Nat.not_succ_le_self N bad

theorem strict (band : Band) (hα : 2 ≤ Fintype.card α) (hΓ : 2 ≤ Fintype.card Γ) :
    ∃ (a : α) (code : α → Γ) (blank : Γ),
      (reversal band a code blank).IsThreeStage ∧
      reversal band a code blank ∉ finiteStageAdvices α Γ := by
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card α from hα)
  obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card Γ from hΓ)
  let code := fun z => if z = a then x else y
  refine ⟨a,code,x,reversal_threeStage band a code x,?_⟩
  rintro ⟨_,stages⟩
  exact reversal_not_late band code (a := a) (b := b) (by simp [code,hab.symm,hxy]) x stages.late

end CellularAutomata.Fields
