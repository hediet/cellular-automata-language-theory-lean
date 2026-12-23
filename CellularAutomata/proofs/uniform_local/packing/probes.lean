import CellularAutomata.proofs.uniform_local.packing.payload
import CellularAutomata.proofs.advice_theory.is_two_stage_of_rt_closed_and_causal

/-!
# Checking packets and reading missing letters

Only the comparison gates use the proposed letters. Relabelling the
input preserves the whole answer because the underlying input is unary.
Both kinds of probes run on the bare labels at the real-time deadline.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle

open PrefixStableProof

variable {β : Type} [Alphabet β] (A : Advice Unit β)

def lifted := A.lift (fun _ : Label β => ())

def answer (n : ℕ) := A (List.replicate n ())

theorem annotated {u : Word (Label β)} {n : ℕ} (len : u.length = n) :
    (lifted A).retainInput u = u.zip (answer A n) := by
  simp only [Advice.retainInput_apply,lifted,Advice.lift,List.map_const',len,answer]

omit [Alphabet β] in
@[simp] theorem answer_length (n : ℕ) : (answer A n).length = n := by simp [answer]

abbrev Tests (β : Type) := Fin 12 → CA_rt (Label β)

def tests (closed : A.rt_closed) : Tests β :=
  fun i => (closed (Label β) (fun _ => ())).map (reader i).checker

variable (r : Rectangle) (z : Fin 12) (ds : Word Bool)

def expected := (r.payload z (answer A r.n) ds).map Prod.snd

@[simp] theorem expected_length : (expected A r z ds).length = r.L := by
  rw [expected,List.length_map,payload_length]

theorem letter {i : ℕ} (lt : i < r.L) :
    (expected A r z ds)[i]'(by rwa [expected_length]) =
      (r.value z (answer A r.n) (number ds+2^r.k*i)).2 := by
  simp [expected,payload]

def mask (i : ℕ) (v : β) : Word (Option β) :=
  (List.range r.L).map fun j => if j = i then some v else none

def repair (C : Tests β) : Word β :=
  (List.range r.L).map fun i =>
    first_true_or_default fun v => (C (r.lane z)).accepts (r.query ds (r.mask i v))

variable {r ds} (cl : A.rt_closed) (valid : r.Valid) (bits : ds.length = r.k)

include valid bits

theorem ask_eq {vs : Word (Option β)} (size : vs.length = r.L) :
    (tests A cl (r.lane z)).accepts (r.query ds vs) = true ↔
      ∀ i hi, matchesLetter vs[i]
        (r.value z (answer A r.n) (number ds+2^r.k*i)) = true := by
  have total := (dimensions valid).1
  have len : (r.query ds vs).length = r.n := by
    simp [query,input,bits,size,Nat.add_comm r.k r.L,total]
  change r.query ds vs ∈ (tests A cl (r.lane z)).L ↔ _
  rw [tests,Advice.WeakRtClosed.spec]
  change (lifted A).retainInput (r.query ds vs) ∈ (reader (r.lane z)).checker.L ↔ _
  rw [annotated _ len]
  exact comparison z valid (answer_length ..) bits size

theorem check {v : Word β} (size : v.length = r.L) :
    (tests A cl (r.lane z)).accepts (r.query ds (v.map some)) = true ↔
      v = expected A r z ds := by
  rw [ask_eq A z cl valid bits (by simpa)]
  constructor
  · intro ok
    apply List.ext_getElem (by rw [size,expected_length])
    intro i hi _
    have e := ok i (by simpa)
    rw [List.getElem_map] at e
    rw [letter A r z ds (by omega)]
    exact (of_decide_eq_true e).symm
  rintro rfl i hi
  rw [List.getElem_map,letter A r z ds (by simpa using hi)]
  exact decide_eq_true rfl

theorem get {i : ℕ} (lt : i < r.L) (v : β) :
    (tests A cl (r.lane z)).accepts (r.query ds (r.mask i v)) =
      decide ((expected A r z ds)[i]'(by rwa [expected_length]) = v) := by
  apply Bool.eq_iff_iff.mpr
  rw [ask_eq A z cl valid bits (by simp [mask]),decide_eq_true_eq,letter A r z ds lt]
  constructor
  · intro all
    have hit := all i (by simpa [mask])
    simp [mask,matchesLetter] at hit
    exact hit
  intro eq j hj
  by_cases same : j = i
  · subst j; simp [mask,matchesLetter,eq]
  simp [mask,matchesLetter,same]

theorem repaired : r.repair z ds (tests A cl) = expected A r z ds := by
  apply List.ext_getElem (by simp [repair])
  intro i hi _
  have lt : i < r.L := by simpa [repair] using hi
  simp only [repair,List.getElem_map,List.getElem_range,get A z cl valid bits lt,
    first_true_or_default_spec]

end CellularAutomata.UniformLocal.Pace.Packing.Rectangle
