import CellularAutomata.proofs.conditional.orbitClock
import CellularAutomata.proofs.conditional.qbfTrace
import Mathlib.Data.List.FinRange

/-! Split-state powering. Only high parts are guessed. Each slot reads a
table once, holding the incoming low address fixed until the end. -/

namespace CellularAutomata.Separation.Orbit.Power
open Cslib
noncomputable section

variable {h l : ℕ}
abbrev State (h l : ℕ) := BitString h × BitString l
abbrev Record (h l : ℕ) := BitString l × State h l

def lows (l : ℕ) := List.ofFn (BitString.equivFin l).symm

def table (f : State h l → State h l) (high : BitString h) :=
  (lows l).map fun low => (low, f (high, low))

def select (addr : BitString l) (saved : Option (State h l)) (r : Record h l) :=
  if r.1 = addr then some r.2 else saved

theorem read_table (f : State h l → State h l) (x : State h l) :
    (table f x.1).foldl (select x.2) none = some (f x) := by
  have scan (keys : List (BitString l)) (init : Option (State h l)) :
      (keys.map fun low => (low, f (x.1, low))).foldl (select x.2) init =
        if x.2 ∈ keys then some (f x) else init := by
    induction keys generalizing init with
    | nil => simp
    | cons key keys ih =>
      rw [List.map_cons, List.foldl_cons, ih]
      by_cases matchKey : key = x.2
      · simp [select, matchKey]
      · simp [select, matchKey, Ne.symm matchKey]
  have covered : x.2 ∈ lows l :=
    List.mem_ofFn.mpr ⟨BitString.equivFin l x.2, Equiv.symm_apply_apply _ _⟩
  exact (scan _ none).trans (ite_eq_left covered)

def follow : List (BitString h × List (Record h l)) → State h l → Option (State h l)
  | [], x => some x
  | (high, records) :: rest, x =>
    if x.1 = high then (records.foldl (select x.2) none).bind (follow rest)
    else none

def tables (f : State h l → State h l) (highs : List (BitString h)) :=
  highs.map fun high => (high, table f high)

def actual (f : State h l → State h l) : ℕ → State h l → List (BitString h)
  | 0, _ => []
  | n+1, x => x.1 :: actual f n (f x)

private theorem follow_iff (f : State h l → State h l) (x y : State h l)
    (highs : List (BitString h)) :
    follow (tables f highs) x = some y ↔
      highs = actual f highs.length x ∧ f^[highs.length] x = y := by
  induction highs generalizing x with
  | nil => simp [tables, follow, actual]
  | cons high highs ih =>
    change follow ((high, table f high) :: tables f highs) x = some y ↔ _
    rw [follow, List.length_cons, actual, Function.iterate_succ_apply]
    by_cases good : x.1 = high
    · subst high
      simp [read_table, ih]
    · simp [good, Ne.symm good]

/-- `B = n+1` slots require only `n` guessed high words. There is a
unique consistent guess, including when the requested output bit is zero. -/
theorem power_iff (f : State h l → State h l) (x : State h l) (n : ℕ)
    (read : State h l → Bool) :
    read (f^[n+1] x) = true ↔
      ∃ guess : List (BitString h), guess.length = n ∧
        ∃ y, follow (tables f (x.1 :: guess)) x = some y ∧ read y = true := by
  constructor
  · intro bit
    have len (i : ℕ) (z : State h l) : (actual f i z).length = i := by
      induction i generalizing z <;> simp [actual, *]
    refine ⟨actual f n (f x), len _ _, f^[n+1] x, (follow_iff ..).mpr ?_, bit⟩
    simp [len, actual]
  · rintro ⟨guess, size, y, pass, bit⟩
    have out := ((follow_iff ..).mp pass).2
    rw [List.length_cons, size] at out
    exact out.symm ▸ bit

def bits (x : State h l) : BitString (h+l) := Fin.append x.1 x.2

/-- The table stream has implicit addresses: the same enumeration of
low words is used in every slot. -/
def stream (f : State h l → State h l) (highs : List (BitString h)) :=
  highs.flatMap fun high =>
    (table f high).flatMap fun record => List.ofFn (bits record.2)

abbrev Index (n l p : ℕ) := Fin n × BitString l × Fin p

def indices (n l p : ℕ) : List (Index n l p) :=
  (List.finRange n).flatMap fun i =>
    (lows l).flatMap fun low => (List.finRange p).map fun j => (i, low, j)

theorem indices_length (n l p : ℕ) :
    (indices n l p).length = n * (2^l * p) := by
  have len : (lows l).length = 2^l := List.length_ofFn
  simp [indices, List.length_flatMap, len]

private theorem stream_eq {n : ℕ} (f : State h l → State h l) (highs : Fin n → BitString h) :
    (indices n l (h+l)).map (fun i =>
      bits (f (highs i.1, i.2.1)) i.2.2) = stream f (List.ofFn highs) := by
  have assemble {α β : Type} {n : ℕ} (g : Fin n → α) (k : α → List β) :
      (List.finRange n).flatMap (fun i => k (g i)) = (List.ofFn g).flatMap k := by
    rw [List.ofFn_eq_map, List.flatMap_map]
  simp only [indices, List.map_flatMap, List.map_ofFn, Function.comp_def,
    ← List.ofFn_eq_map, stream, table, List.flatMap_map]
  exact assemble highs (fun high => (lows l).flatMap fun low => List.ofFn (bits (f (high,low))))

/-- A single child code stream suffices for *all* slots and addresses.
The interface to the child is a label decoder and a common argument.
The latter is still available to the subsequent scan. -/
theorem vector_tables (C : CA_rt Token) (ordered : Query.Ordered C)
    (f : State h l → State h l) {n : ℕ} (highs : Fin n → BitString h)
    (child : Code) (common : Word Bool) {b : ℕ}
    (label : Index n l (h+l) → BitString b)
    (query : ∀ i, eval child (List.ofFn (label i) ++ common) =
      bits (f (highs i.1, i.2.1)) i.2.2) :
    let labels := (indices n l (h+l)).map (List.ofFn ∘ label)
    let code := Prenex.vector C common.length b child labels
    let result := run code (start common)
    Prenex.Stores result 0 (stream f (List.ofFn highs) ++ false :: common) ∧
      ∀ p, (result p).origin = decide (p = 0) := by
  intro labels code
  have valid : ∀ y ∈ labels, y.length = b := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    simp
  have result := Prenex.vector_spec C ordered b child common labels valid
  rw [← stream_eq]
  simpa only [code, labels, List.map_map, Function.comp_def, query] using result

def unpack (n h : ℕ) : BitString (n*h) ≃ (Fin n → BitString h) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

def slots (n : ℕ) (x : State h l) (w : Word Bool) : Fin (n+1) → BitString h :=
  Fin.cons x.1 (unpack n h (BitString.ofList (n*h) w))

private theorem packed_guesses (f : State h l → State h l) (x : State h l) (n : ℕ)
    (read : State h l → Bool) :
    read (f^[n+1] x) = true ↔
      ∃ w : Word Bool, w.length = n*h ∧
        ∃ y, follow (tables f (List.ofFn (slots n x w))) x = some y ∧ read y = true := by
  rw [power_iff]
  simp only [slots, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨guess, rfl, ok⟩
    refine ⟨List.ofFn ((unpack _ h).symm guess.get), List.length_ofFn, ?_⟩
    simpa only [BitString.ofList_ofFn, Equiv.apply_symm_apply, List.ofFn_get] using ok
  · rintro ⟨w, _, ok⟩
    exact ⟨_, List.length_ofFn, ok⟩

variable (C : CA_rt Token) (n : ℕ) {b : ℕ}

/-- One existential layer and one ordered layer. `route` rearranges
the query fields before the child runs, `scan` consumes the result. -/
def compile (v : ℕ) (label : Index (n+1) l (h+l) → BitString b)
    (route child scan : Code) : Code :=
  let labels := (indices (n+1) l (h+l)).map (List.ofFn ∘ label)
  Packed.quantify C (v, n*h, catalog (n*h))
    (Prenex.vector C (n*h+v) b (route ++ child) labels ++ scan)

theorem compile_spec (ordered : Query.Ordered C) (search : Search C)
    (f : State h l → State h l) (x : State h l) (read : State h l → Bool)
    (common : Word Bool) (label : Index (n+1) l (h+l) → BitString b)
    (route child scan : Code)
    (query : ∀ w : Word Bool, w.length = n*h → ∀ i,
      eval (route ++ child) (List.ofFn (label i) ++ (w ++ common)) =
        bits (f (slots n x w i.1, i.2.1)) i.2.2)
    (check : ∀ w : Word Bool, w.length = n*h → ∀ row : Row,
      Prenex.Stores row 0 (stream f (List.ofFn (slots n x w)) ++ false :: (w ++ common)) →
      (∀ p, (row p).origin = decide (p = 0)) →
      ((run scan row 0).answer = true ↔
        ∃ y, follow (tables f (List.ofFn (slots n x w))) x = some y ∧ read y = true)) :
    eval (compile C n common.length label route child scan) common = read (f^[n+1] x) := by
  rw [Bool.eq_iff_iff, compile, Packed.quantify_spec C search, buffer_self, packed_guesses]
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  have out := vector_tables C ordered f (slots n x w) (route ++ child) (w ++ common) label
    (query w hw)
  simp only [List.length_append, hw] at out
  rw [eval, run_append]
  exact check w hw _ out.1 out.2

def growth := Packed.multiplier C * Prenex.expansion C

/-- No factor depending on the number of slots multiplies the child.
The additive cost is the same compiler applied to the empty child,
before the final existential layer. -/
theorem compile_length (v : ℕ) (label : Index (n+1) l (h+l) → BitString b)
    (route child scan : Code) :
    let labels := (indices (n+1) l (h+l)).map (List.ofFn ∘ label)
    let fixed := (Prenex.vector C (n*h+v) b route labels).length + scan.length +
      Packed.overhead (v, n*h, catalog (n*h))
    (compile C n v label route child scan).length ≤
      growth C * child.length + Packed.multiplier C * fixed := by
  intro labels fixed
  have valid : ∀ y ∈ labels, y.length = b := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    simp
  have len : (Prenex.vector C (n*h+v) b (route ++ child) labels).length =
      Prenex.expansion C * child.length + (Prenex.vector C (n*h+v) b route labels).length := by
    have both := Prenex.vector_length C (n*h+v) b (route ++ child) labels valid
    rw [List.length_append, Nat.mul_add] at both
    have := Prenex.vector_length C (n*h+v) b route labels valid
    omega
  have bound := Packed.quantify_length C (v, n*h, catalog (n*h))
    (Prenex.vector C (n*h+v) b (route ++ child) labels ++ scan)
  rw [List.length_append, len] at bound
  exact le_trans ((Nat.le_add_right _ _).trans bound) (le_of_eq (by unfold growth fixed; ring))

end
end CellularAutomata.Separation.Orbit.Power
