import CellularAutomata.proofs.uniform_local.packing.gates

/-!
# Binary addresses and serial verification

Read low bits first. The same fixed gates support full-packet checks
and one-letter repairs by allowing a wildcard at comparison columns.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

def number : Word Bool → ℕ
  | [] => 0
  | d :: ds => d.toNat + 2*number ds

def digits : ℕ → ℕ → Word Bool
  | 0,_ => []
  | k+1,j => decide (j%2 = 1) :: digits k (j/2)

theorem number_lt (ds : Word Bool) : number ds < 2^ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    rw [number,List.length_cons,pow_succ]
    cases d <;> simp <;> omega

theorem digits_number (ds : Word Bool) : digits ds.length (number ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,number,digits,
      show (d.toNat+2*number ds)/2 = number ds by cases d <;> simp; omega,ih]
    cases d <;> simp

theorem digits_length (k j : ℕ) : (digits k j).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [digits,List.length_cons,ih]

theorem number_digits {k j : ℕ} (lt : j < 2^k) : number (digits k j) = j := by
  induction k generalizing j with
  | zero => rw [digits,number]; rw [pow_zero] at lt; omega
  | succ k ih =>
    rw [pow_succ] at lt
    rw [digits,number,ih (by omega)]
    by_cases eq : j%2 = 1 <;> simp [eq] <;> omega

namespace Gate

variable {E V : Type} (test : V → E → Bool) {b s l t : ℕ} {f : ℕ → E}

abbrev Flow (E : Type) := ℕ → Register E

def data (u : Flow E) (t : ℕ) := (u t).2

def chain (u : Flow E) (gs : Word (Gate V)) : Flow E :=
  gs.foldl (fun v g => run test g (data v)) u

theorem chain_append (u : Flow E) (gs hs : Word (Gate V)) :
    chain test u (gs ++ hs) = chain test (chain test u gs) hs := List.foldl_append

theorem skip (n : ℕ) {u : Flow E} (h : Train (data u) b s l f) :
    Train (data (chain test u (List.replicate n .pass))) (b+n) s l f := by
  induction n generalizing b u with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ,show b+(n+1) = b+1+n by omega]
    exact ih (u := run test .pass (data u)) (delay test h)

theorem select_all (ds : Word Bool) {u : Flow E} (pos : 0 < s)
    (h : Train (data u) b s (2^ds.length*l) f) :
    Train (data (chain test u (ds.map .bit))) (b+ds.length+s*number ds) (s*2^ds.length)
      l (fun i => f (number ds+2^ds.length*i)) := by
  induction ds generalizing u b s f with
  | nil => simpa [number,chain] using h
  | cons d ds ih =>
    rw [List.length_cons,pow_succ',Nat.mul_assoc] at h
    have done := ih (u := run test (.bit d) (data u)) (by omega : 0 < s*2) (select test pos h d)
    rw [List.length_cons,number,pow_succ']
    have eq : (fun i => f (d.toNat+2*number ds+2*2^ds.length*i)) =
        (fun i => f (d.toNat+2*(number ds+2^ds.length*i))) := by
      funext i; congr 1; ring
    rw [eq,show b+(ds.length+1)+s*(d.toNat+2*number ds) =
      b+1+s*d.toNat+ds.length+s*2*number ds by ring,← Nat.mul_assoc s]
    exact done

def verified (u : Flow E) (vs : Word V) (t : ℕ) :=
  (chain test u (vs.map .check) t).1 = some true

private theorem no_input (vs : Word V) (live : vs ≠ []) {u : Flow E}
    (h : Train (data u) b s 0 f) (t : ℕ) : ¬verified test u vs t := by
  induction vs generalizing u with
  | nil => contradiction
  | cons v vs ih =>
    cases vs with
    | nil =>
      have empty : Train.seen (data u) t = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro i _
        cases eq : data u i with
        | none => rfl
        | some x => simp [h i x] at eq
      change (run test (.check v) (data u) t).1 ≠ some true
      rw [head,empty]
      exact nofun
    | cons w vs =>
      exact ih (by simp) (u := run test (.check v) (data u)) (stopped test h _ b f)

theorem verify (vs : Word V) (live : vs ≠ []) {u : Flow E} (pos : 0 < s)
    (h : Train (data u) b s vs.length f)
    (time : ∀ i < vs.length, b+s*i+vs.length ≤ t) :
    verified test u vs t ↔ ∀ i hi, test vs[i] (f i) = true := by
  induction vs generalizing u b f with
  | nil => contradiction
  | cons v vs ih =>
    rw [List.length_cons] at h time
    have tests : (∀ i hi, test (v :: vs)[i] (f i) = true) ↔
        test v (f 0) = true ∧ ∀ i hi, test vs[i] (f (i+1)) = true := by
      refine ⟨fun pass => ⟨pass 0 (by simp),fun i hi => pass (i+1) (by simpa)⟩,?_⟩
      rintro ⟨ok,rest⟩ (_|i) hi
      · exact ok
      exact rest i (by simpa using hi)
    rw [tests]
    by_cases last : vs = []
    · subst vs
      have all := h.before pos le_rfl (t := t) (by intro i hi; have := time i hi; omega)
        (.inl rfl)
      change (run test (.check v) (data u) t).1 = some true ↔ _
      rw [head,all]
      simp
    have tail := consume test pos h v
    let w := run test (.check v) (data u)
    change verified test w vs t ↔ _
    split at tail
    next ok =>
      rw [and_iff_right ok]
      refine ih last (u := w) tail ?_
      intro i hi
      have after := time (i+1) (by omega)
      rw [Nat.mul_succ] at after
      omega
    next bad =>
      exact iff_of_false (no_input test vs last (u := w) tail t) (fun z => bad z.1)

end Gate
end CellularAutomata.UniformLocal.Pace.Packing
