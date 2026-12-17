import CellularAutomata.proofs.advice_theory.fuel.limit
import CellularAutomata.proofs.advice_theory.middle_exp_two_stage

/-!
# Replay a fixed tape header using only the length

For length `P+s`, with `P` a power of two and `s < P`, use the rightmost
power-of-two pulse as the program delimiter. Walking left `r` cells in a
finite scan supplies the field start. The field to its left runs the
zero header, with enough space for every fixed column in the limit.
-/

namespace CellularAutomata.Fuel

/-- One fixed output coordinate settles on *all* sufficiently long words,
without any header supplied by the input. -/
def FixedBit {α : Type} (A : Advice α Bool) (i : ℕ) (b : Bool) : Prop :=
  ∃ N, ∀ w : Word α, N ≤ w.length → (A w)[i]? = some b

namespace Dyadic

open FiniteStateTransducer

private def cap (r i : ℕ) : Fin (r+2) := ⟨min i (r+1),by omega⟩

private def scan (r : ℕ) : FiniteStateTransducer Bool (Bool × Bool) where
  Q := Option (Fin (r+2))
  q0 := none
  δ s a := match s with
    | none => if a then some (cap r 0) else none
    | some j => some (cap r (j.val+1))
  f s := (s.any (fun j => decide (j.val=0 ∨ j.val=r+1)),s.any (fun j => decide (j.val=r)))

private def prepare (r : ℕ) (α : Type) [Alphabet α] : TwoStageAdvice α (Bool × Bool) :=
  ⟨Bool,exp_prefix_CA,scan r⟩

variable {α : Type} [Alphabet α] {r e s : ℕ} {w : Word α}

private theorem entry (r : ℕ) (len : w.length = 2^e+s) (short : s < 2^e)
    (i : ℕ) (hi : i < w.length) :
    ((prepare r α).advice w)[i]'(by simpa using hi) =
      (decide (i+1=2^e ∨ i+(r+1)<2^e),decide (i+(r+1)=2^e)) := by
  let v := exp_prefix_CA.trace_rt w
  have size : v.length = 2^e+s := by simpa [v] using len
  have state (j : ℕ) (hj : j ≤ v.length) : (scan r).scanr_reduce (v.drop j) =
      if j < 2^e then some (cap r (2^e-(j+1))) else none := by
    induction hj using Nat.decreasingInduction with
    | self => rw [List.drop_length,scanr_reduce_empty,ite_eq_right (by omega)]; rfl
    | of_succ j hj ih =>
      rw [List.drop_eq_getElem_cons hj,scanr_reduce_cons,ih]
      have letter : v[j] = isPowerOfTwo (j+1) := exp_prefix_CA_trace_spec w _ (by omega)
      rcases lt_trichotomy (j+1) (2^e) with before|pulse|after
      · rw [ite_eq_left before,ite_eq_left (by omega)]
        change some (cap r ((cap r _).val+1)) = _
        apply congrArg some
        apply Fin.ext
        simp only [cap]
        omega
      · have on := (isPowerOfTwo_iff _).mpr ⟨e,pulse⟩
        simp [scan,letter.trans on,show j < 2^e by omega,pulse]
      · have off : isPowerOfTwo (j+1) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          obtain ⟨k,hk⟩ := (isPowerOfTwo_iff _).mp h
          rcases le_or_gt k e with le|gt
          · have := Nat.pow_le_pow_right (n := 2) (by decide) le
            omega
          · have := Nat.pow_le_pow_right (n := 2) (by decide) gt
            rw [pow_succ] at this
            omega
        simp [scan,letter,off,show ¬ j+1 < 2^e by omega,show ¬ j < 2^e by omega]
  have read := scanr_get'_eq2 (M := scan r) v ⟨i,by omega⟩
  simp only [Fin.getElem_fin] at read
  change ((scan r).scanr v)[i]'(by simp [v,hi]) = _
  rw [read,state i (by omega)]
  split
  · apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;> simp [scan,cap] <;> omega
  · simp [scan]; omega

private theorem data {j : ℕ} (hj : j < (query r (List.replicate s false)).length) :
    (query r (List.replicate s false))[j] = decide (j=r) := by
  rcases lt_trichotomy j r with lt|eq|gt
  · simp [query,List.getElem_append_left,lt,lt.ne]
  · simp [query,List.getElem_append_right,eq]
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le gt
    simp [query,List.getElem_append_right,gt.le,gt.ne',show j-r=i+1 by omega]

private theorem prepare_spec (len : w.length = 2^e+s) (short : s < 2^e) (room : r+1 ≤ 2^e) :
    (prepare r α).advice w = List.replicate (2^e-(r+1)) (true,false) ++
      Fields.mark (query r (List.replicate s false)) := by
  apply List.ext_getElem (by simp [len]; omega)
  intro i hi _
  rw [entry r len short i (by simpa using hi)]
  by_cases early : i < 2^e-(r+1)
  · rw [List.getElem_append_left (by simpa using early),List.getElem_replicate]
    simp; omega
  rw [List.getElem_append_right (by simp;omega)]
  simp only [Fields.mark,List.getElem_mapIdx,data,List.length_replicate,Prod.mk.injEq]
  simp [show ¬ i+(r+1)<2^e by omega]; omega

def replay (A : Advice Bool Bool) (r : ℕ) (α : Type) [Alphabet α] :=
  (prepare r α).advice.compose (Fields.each A)

theorem threeStage {A : Advice Bool Bool} (h : (Fields.each A).IsThreeStage)
    (r : ℕ) (α : Type) [Alphabet α] : (replay A r α).IsThreeStage := h.precompose _

theorem length_only (A : Advice Bool Bool) (r : ℕ) {u v : Word α}
    (len : u.length = v.length) : replay A r α u = replay A r α v := by
  have pulses : exp_prefix_CA.trace_rt u = exp_prefix_CA.trace_rt v := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    rw [exp_prefix_CA_trace_spec u _ (by simpa using hi),
      exp_prefix_CA_trace_spec v _ (by simpa using hj)]
  exact congrArg (fun z => Fields.each A ((scan r).scanr z)) pulses

private theorem fields (A : Advice Bool Bool) (len : w.length = 2^e+s)
    (short : s < 2^e) (room : r+1 ≤ 2^e) :
    replay A r α w = A (List.replicate (2^e-(r+1)) true) ++
      A (query r (List.replicate s false)) := by
  change Fields.each A ((prepare r α).advice w) = _
  rw [prepare_spec len short room]
  simpa [Fields.encode] using Fields.each_fields A (List.replicate (2^e-(r+1)) true)
    [query r (List.replicate s false)]

/-- Exact, not just eventual, equality for every fuel amount fitting
between two consecutive powers. -/
theorem spec (A : Advice Bool Bool) (len : w.length = 2^e+s)
    (short : s < 2^e) (room : r+1 ≤ 2^e) :
    (replay A r α w).drop (2^e) = (A (query r (List.replicate s false))).drop (r+1) := by
  have len' : 2^e = (A (List.replicate (2^e-(r+1)) true)).length+(r+1) := by simp;omega
  rw [len',fields A len short room,← List.drop_drop,List.drop_left]

theorem fixed {A : Advice Bool Bool} {i : ℕ} {b : Bool} (h : SettlesAt A 0 i b) (r : ℕ) :
    FixedBit (replay A r α) i b := by
  obtain ⟨N,hN⟩ := h
  refine ⟨2*(N+i+r+2),fun w hw => ?_⟩
  let e := Nat.log 2 w.length
  have lo : 2^e ≤ w.length := Nat.pow_log_le_self 2 (by omega)
  have hi : w.length < 2^e*2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self Nat.one_lt_two w.length
  rw [fields A (s := w.length-2^e) (by omega) (by omega) (by omega : r+1 ≤ 2^e),
    List.getElem?_append_left (by simp; omega)]
  apply hN _ _ (by simp; omega)
  obtain ⟨t,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2^e-(r+1) ≠ 0)
  simp [eq,List.replicate_succ]

end Dyadic
end CellularAutomata.Fuel
