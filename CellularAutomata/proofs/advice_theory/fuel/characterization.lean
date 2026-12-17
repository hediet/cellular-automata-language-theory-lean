import CellularAutomata.proofs.advice_theory.fuel.advice
import CellularAutomata.proofs.advice_theory.fuel.effective
import CellularAutomata.proofs.language.dfa_to_left_indep_ca

/-!
# Exactly the partial recursive functions

To check a proposed value `y` on `r`, put a second one at offset `y`
after the delimiter. Even weak closure eliminates a fixed regular test
for coincidence of input and output ones. Searching over values and
padding recovers the partial function, without a time bound for success.
-/

namespace CellularAutomata.Fuel

open Fractional

private def coincidence : DFA (Bool × Bool) Bool where
  start := false
  step b a := b || decide (a = (true,true))
  accept := {true}

private instance : DecidablePred (· ∈ coincidence.accept) :=
  fun b => inferInstanceAs (Decidable (b = true))

private def check : CA_rt (Bool × Bool) := toRtCa (DFAtoCA coincidence)

private theorem check_iff (w : Word (Bool × Bool)) :
    check.accepts w ↔ (true,true) ∈ w := by
  have go (v : Word (Bool × Bool)) (b : Bool) :
      coincidence.evalFrom b v = true ↔ b = true ∨ (true,true) ∈ v := by
    induction v generalizing b with
    | nil => simp [DFA.evalFrom]
    | cons a v ih =>
      rw [DFA.evalFrom_cons,ih]
      simp only [coincidence,Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,or_assoc]
      grind
  rw [check,DFAtoCA.accepts_iff]
  change coincidence.evalFrom false w = true ↔ _
  simp [go]

private theorem query_at (r j : ℕ) (v : Word Bool) : (query r v)[r+1+j]? = v[j]? := by
  rw [query,List.getElem?_append_right (by simp; omega),List.length_replicate,
    show r+1+j-r = j+1 by omega,List.getElem?_cons_succ]

private theorem isolated (y n z : ℕ) :
    (query y (List.replicate n false))[z]? = some true ↔ z = y := by
  by_cases h : z < y
  · rw [query,List.getElem?_append_left (by simpa using h),List.getElem?_replicate_of_lt h]
    simp [h.ne]
  obtain rfl|gt := eq_or_lt_of_le (Nat.le_of_not_gt h)
  · simp [query]
  rw [show z = y+1+(z-(y+1)) by omega,query_at,List.getElem?_replicate]
  split <;> simp <;> omega

variable {A : Advice Bool Bool} {f : ℕ →. ℕ}

private def trial (r y n : ℕ) := query r (query y (List.replicate n false))

private theorem witness (h : OneShot f A) (closed : A.weak_rt_closed) (r y : ℕ) :
    y ∈ f r ↔ ∃ n, (closed.map check).accepts (trial r y n) := by
  have test (n : ℕ) : (closed.map check).accepts (trial r y n) ↔
      ∃ i : ℕ, (trial r y n)[i]? = some true ∧ (A (trial r y n))[i]? = some true := by
    change trial r y n ∈ (closed.map check).L ↔ _
    rw [closed.spec]
    change check.accepts (A.annotate (trial r y n)) ↔ _
    simp only [check_iff,Advice.annotate,List.mem_iff_getElem?,List.getElem?_zip_eq_some]
  constructor
  · intro hy
    obtain ⟨N,hN⟩ := h.complete r y hy
    refine ⟨N,(test N).mpr ⟨r+1+y,?_,hN _ (by simp [trial]) (by simp [trial]; omega)⟩⟩
    rw [trial,query_at,isolated]
  · rintro ⟨n,accept⟩
    obtain ⟨i,bit,out⟩ := (test n).mp accept
    obtain ⟨z,hz,eq⟩ := h.sound _ _ out
    simp only [trial,query_start] at hz eq
    rw [eq,trial,query_at,isolated] at bit
    exact bit ▸ hz

private def attempt (C : CA_rt Bool) (r k : ℕ) :=
  bif C.accepts (trial r k.unpair.1 k.unpair.2) then some k.unpair.1 else none

private theorem attempt_primrec (C : CA_rt Bool) : Primrec₂ (attempt C) := by
  have y : Primrec fun x : ℕ × ℕ => x.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp .snd)
  have n : Primrec fun x : ℕ × ℕ => x.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp .snd)
  exact Primrec.cond (C.primrec_accepts.comp
    (query_primrec.comp .fst (query_primrec.comp y (zeros_primrec.comp n))))
    (Primrec.option_some.comp y) (.const none)

theorem OneShot.partrec (h : OneShot f A) (closed : A.weak_rt_closed) : Partrec f := by
  let C := closed.map check
  have hit (r y : ℕ) : y ∈ f r ↔ ∃ k, y ∈ attempt C r k := by
    rw [witness h closed]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨Nat.pair y n,by simp [attempt,C,hn]⟩
    · rintro ⟨k,hk⟩
      cases e : C.accepts (trial r k.unpair.1 k.unpair.2) with
      | false => simp [attempt,e] at hk
      | true =>
        have eq : k.unpair.1 = y := by simpa [attempt,e] using hk
        exact ⟨k.unpair.2,eq ▸ e⟩
  apply (Partrec.rfindOpt (attempt_primrec C).to_comp).of_eq
  intro r
  apply Part.ext
  intro y
  have sound {a} (ha : a ∈ Nat.rfindOpt (attempt C r)) : a ∈ f r :=
    (hit r a).mpr (Nat.rfindOpt_spec ha)
  refine ⟨sound,fun hy => ?_⟩
  obtain ⟨k,hk⟩ := (hit r y).mp hy
  have hz := Part.get_mem (Nat.rfindOpt_dom.mpr ⟨k,y,hk⟩ : (Nat.rfindOpt (attempt C r)).Dom)
  exact Part.mem_unique (sound hz) hy ▸ hz

/-- Even permitting arbitrary weakly closed advice does not increase the
one-shot power of one fractional spatial transducer. -/
theorem partrec_iff_weak (f : ℕ →. ℕ) :
    Partrec f ↔ ∃ A : Advice Bool Bool, OneShot f A ∧ Nonempty A.weak_rt_closed := by
  constructor
  · intro hf
    let band : Band := ⟨1,2,4,by decide,by decide⟩
    obtain ⟨A,h,mem,_⟩ := construct hf band
    obtain ⟨cl⟩ := (prefixLT_subset_singleStageAt band mem).sound
    exact ⟨A,h,⟨Advice.rt_closed_implies_weak_rt_closed cl⟩⟩
  · rintro ⟨A,h,⟨cl⟩⟩
    exact h.partrec cl

theorem partrec_iff_prefixLT (f : ℕ →. ℕ) (band : Band) :
    Partrec f ↔ ∃ A ∈ prefixLTAdvices band Bool Bool, OneShot f A := by
  constructor
  · intro hf
    obtain ⟨A,h,mem,_⟩ := construct hf band
    exact ⟨A,mem,h⟩
  · rintro ⟨A,mem,h⟩
    obtain ⟨cl⟩ := (prefixLT_subset_singleStageAt band mem).sound
    exact h.partrec (Advice.rt_closed_implies_weak_rt_closed cl)

end CellularAutomata.Fuel
