import CellularAutomata.proofs.uniform_local.packing.sizes

/-!
# Printing the address fan with bounded nesting

Each branch forwards the incoming pair of column streams unchanged
while a new bus runs its printed bits. The sublayout lives on that
new bus. The nesting bound, not the address length, determines how
many streams pass a single site.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

namespace Fan

def names : ℕ → List (Word Bool)
  | 0 => [[]]
  | k+1 => (names k).map (false :: ·) ++ (names k).map (true :: ·)

@[simp] theorem length (k : ℕ) : (names k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [names,ih,pow_succ]; omega

@[simp] theorem mem {ds : Word Bool} {k : ℕ} : ds ∈ names k ↔ ds.length = k := by
  induction k generalizing ds with
  | zero => simp [names]
  | succ k ih =>
    cases ds with
    | nil => simp [names]
    | cons d ds => cases d <;> simp [names,ih]

theorem parts (l j : ℕ) :
    (names l).flatMap (fun u => (names j).map (u ++ ·)) = names (l+j) := by
  induction l with
  | zero => simp [names]
  | succ l ih =>
    rw [names,List.flatMap_append,List.flatMap_map,List.flatMap_map,Nat.succ_add,names,← ih,
      List.map_flatMap,List.map_flatMap]
    simp [List.map_map,Function.comp_def]

/-- Names reached by following a printed branch from the current bus. -/
def leaves : ℕ → ℕ → List (Word Bool)
  | 0,k => names k
  | a+1,k =>
    let j := Nat.log 2 k
    (names (k-j)).flatMap fun u => (leaves a j).map (u ++ ·)

theorem order (a k : ℕ) : leaves a k = names k := by
  induction a generalizing k with
  | zero => rfl
  | succ a ih =>
    simp only [leaves,ih,parts,Nat.sub_add_cancel (Nat.log_le_self ..)]

/-- One site per bit, with entry and exit for every branch and a
terminal at each leaf. Group interiors are charged separately. -/
def sites : ℕ → ℕ → ℕ
  | 0,k => 2^k*(k+3)
  | a+1,k =>
    let j := Nat.log 2 k
    2^(k-j)*(k-j+2+sites a j)

theorem bound (a k : ℕ) : sites a k ≤ 2^k*(logs a k+3+3*a) := by
  induction a generalizing k with
  | zero => simp [sites,logs]
  | succ a ih =>
    let j := Nat.log 2 k
    have top : k < 2^j*2 := by
      rw [← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have cost : k-j+2 ≤ 2^j*3 := by omega
    have split : 2^k = 2^(k-j)*2^j := by
      rw [← pow_add,Nat.sub_add_cancel (Nat.log_le_self ..)]
    rw [sites,split,logs,Function.iterate_succ_apply,Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ((Nat.add_le_add cost (ih j)).trans ?_)
    change 2^j*3 + 2^j*(logs a j+3+3*a) ≤ 2^j*(logs a j+3+3*(a+1))
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

private theorem square (k : ℕ) : k*k ≤ 2*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

end Fan

namespace Rectangle

/-- One layout per slice, including the header, the upper branches,
one-hot copies of all prefix stations, and a packet page per station.
This is a space count, not a command clock. -/
def layout (a : ℕ) (r : Rectangle) :=
  r.d + Fan.sites a (r.k-r.G) + 2^(r.k-r.G)*(2*2^r.G)*(r.G*r.G+r.L)

variable {β : Type} [Alphabet β] {T : Reader (Label β) β} {D H a n d : ℕ}

private theorem overhead (ok : (shape a n d).Sized T D H) :
    let r := shape a n d
    r.L*r.L ≤ 2^r.k ∧ r.G*r.G ≤ 8*r.L ∧
      Fan.sites a (r.k-r.G) ≤ r.width*(5+3*a) := by
  let r := shape a n d
  have g : r.G ≤ r.k := (ok.ready 0).valid.group.1
  have l : 0 < r.L := (ok.ready 0).valid.live
  refine ⟨?_,?_,?_⟩
  · change 2^level a d * 2^level a d ≤ 2^r.k
    rw [← pow_add,← two_mul]
    exact Nat.pow_le_pow_right (by decide) g
  · change 2*level a d * (2*level a d) ≤ 8*2^level a d
    rw [show 2*level a d * (2*level a d) = 4*(level a d*level a d) by ring]
    have := Fan.square (level a d)
    omega
  change Fan.sites a (r.k-r.G) ≤ r.width*(5+3*a)
  have small : r.k-r.G ≤ d := (Nat.sub_le ..).trans ((Nat.sub_le ..).trans (Nat.log_le_self ..))
  have big : logs a d < r.L*2 := by
    change logs a d < 2^level a d * 2
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have add := Nat.mul_le_mul_right (3+3*a) (show 1 ≤ r.L from l)
  rw [one_mul] at add
  refine (Fan.bound a (r.k-r.G)).trans ?_
  rw [width,Nat.mul_assoc]
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have := logs_mono a small
  rw [show 5+3*a = 2+(3+3*a) by omega,Nat.mul_add]
  omega

theorem layout_bound (ok : (shape a n d).Sized T D H) :
    let r := shape a n d
    (r.L+r.k)*(r.L+r.k) ≤ d ∧ r.layout a ≤ (24+3*a)*d := by
  let r := shape a n d
  have g : r.G ≤ r.k := (ok.ready 0).valid.group.1
  have low : 64*r.width ≤ d := ok.lower
  obtain ⟨paid,copies,fan⟩ := overhead ok
  change r.L*r.L ≤ 2^r.k at paid
  change r.G*r.G ≤ 8*r.L at copies
  change Fan.sites a (r.k-r.G) ≤ r.width*(5+3*a) at fan
  change (r.L+r.k)*(r.L+r.k) ≤ d ∧ r.layout a ≤ (24+3*a)*d
  constructor
  · have short : (r.L+r.k)*(r.L+r.k) ≤ 4*(r.L*r.L+r.k*r.k) := by
      have bound (x : ℕ) (le : r.L+r.k ≤ 2*x) :
          (r.L+r.k)*(r.L+r.k) ≤ 4*(x*x) :=
        (Nat.mul_le_mul le le).trans_eq (by ring)
      rcases le_total r.L r.k with le|le
      · exact (bound r.k (by omega)).trans (by omega)
      exact (bound r.L (by omega)).trans (by omega)
    have fits : 2^r.k ≤ r.width := Nat.le_mul_of_pos_right _ (ok.ready 0).valid.live
    have := Fan.square r.k
    omega
  have split : 2^(r.k-r.G)*(2*2^r.G) = 2*2^r.k := by
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel g]
  have pages : 2*2^r.k*(r.G*r.G+r.L) ≤ 18*r.width := by
    refine (Nat.mul_le_mul_left _ (show r.G*r.G+r.L ≤ 9*r.L by omega)).trans ?_
    unfold width; exact le_of_eq (by ring)
  rw [layout,split,show r.d = d by rfl]
  have enough := Nat.mul_le_mul_right (5+3*a) (show r.width ≤ d by omega)
  rw [Nat.mul_comm (24+3*a),Nat.mul_add d 24,Nat.mul_add d 5] at *
  omega

end Rectangle
end CellularAutomata.UniformLocal.Pace.Packing
