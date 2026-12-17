import CellularAutomata.proofs.advice_theory.fuel.advice
import CellularAutomata.proofs.advice_theory.fuel.effective
import CellularAutomata.proofs.language.dfa_to_left_indep_ca

/-!
# Exactly the partial recursive functions

To check a proposed value `y` on `r`, put a second one at offset `y`
after the delimiter. Even weak closure eliminates the fixed regular test
reading the advice bit at the last input one. Searching over values and
padding recovers the partial function, without a time bound for success.
-/

namespace CellularAutomata.Fuel

open Fractional

private def lastMarked : DFA (Bool × Bool) Bool where
  start := false
  step b a := if a.1 then a.2 else b
  accept := {true}

private instance : DecidablePred (· ∈ lastMarked.accept) :=
  fun b => inferInstanceAs (Decidable (b = true))

private theorem scan (r : ℕ) (w v : Word Bool) (s b : Bool) (h : v[r]? = some b) :
    lastMarked.evalFrom s (query r w ⨂ v) = lastMarked.evalFrom b (w ⨂ v.drop (r+1)) := by
  induction r generalizing v with
  | zero =>
    cases v with
    | nil => contradiction
    | cons a v => obtain rfl := Option.some.inj h; rfl
  | succ r ih =>
    cases v with
    | nil => simp at h
    | cons a v =>
      rw [query,List.replicate_succ,List.cons_append,List.zip_cons_cons,DFA.evalFrom_cons]
      exact ih v h

variable {A : Advice Bool Bool} {f : ℕ →. ℕ}

def trial (r y n : ℕ) := query r (query y (List.replicate n false))

def reader (closed : A.weak_rt_closed) : CA_rt Bool :=
  closed.map (toRtCa (DFAtoCA lastMarked))

theorem reader_iff (closed : A.weak_rt_closed) (r y n : ℕ) :
    (reader closed).accepts (trial r y n) ↔ (A (trial r y n))[r+1+y]? = some true := by
  let v := A (trial r y n)
  have len : v.length = r+1+(y+1+n) := by simp [v,trial]
  have hr : r < v.length := by omega
  have hi : r+1+y < v.length := by omega
  have hy : (v.drop (r+1))[y]? = some v[r+1+y] := by
    rw [List.getElem?_drop,List.getElem?_eq_getElem hi]
  have zeros (k : ℕ) (l : Word Bool) (s : Bool) :
      lastMarked.evalFrom s (List.replicate k false ⨂ l) = s := by
    induction k generalizing l with
    | zero => rfl
    | succ k ih =>
      cases l with
      | nil => rw [List.zip_nil_right]; rfl
      | cons a l => rw [List.replicate_succ,List.zip_cons_cons,DFA.evalFrom_cons]; exact ih l
  change trial r y n ∈ (reader closed).L ↔ _
  rw [reader,closed.spec]
  change (toRtCa (DFAtoCA lastMarked)).accepts (trial r y n ⨂ v) ↔ v[r+1+y]? = some true
  rw [DFAtoCA.accepts_iff,List.getElem?_eq_getElem hi,Option.some_inj]
  change lastMarked.evalFrom false (trial r y n ⨂ v) = true ↔ _
  rw [trial,scan _ _ _ _ _ (List.getElem?_eq_getElem hr),scan _ _ _ _ _ hy,zeros]

private theorem witness (h : OneShot f A) (closed : A.weak_rt_closed) (r y : ℕ) :
    y ∈ f r ↔ ∃ n, (reader closed).accepts (trial r y n) := by
  simp only [reader_iff]
  constructor
  · intro hy
    obtain ⟨N,hN⟩ := h.complete r y hy
    exact ⟨N,hN _ (by simp [trial]) (by simp [trial]; omega)⟩
  · rintro ⟨n,out⟩
    obtain ⟨z,hz,eq⟩ := h.sound _ _ out
    simp only [trial,query_start] at hz eq
    exact (show z = y by omega) ▸ hz

private def attempt (C : CA_rt Bool) (r k : ℕ) :=
  bif C.accepts (trial r k.unpair.1 k.unpair.2) then some k.unpair.1 else none

private theorem attempt_primrec (C : CA_rt Bool) : Primrec₂ (attempt C) := by
  have y : Primrec fun x : ℕ × ℕ => x.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp .snd)
  have n : Primrec fun x : ℕ × ℕ => x.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp .snd)
  exact Primrec.cond (C.primrec_accepts.comp
    (query_primrec.comp .fst (query_primrec.comp y (zeros_primrec.comp n))))
    (Primrec.option_some.comp y) (.const none)

theorem OneShot.partrec (h : OneShot f A) (closed : A.weak_rt_closed) : Partrec f := by
  let C := reader closed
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
