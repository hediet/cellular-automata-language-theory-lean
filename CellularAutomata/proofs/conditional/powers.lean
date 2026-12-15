import CellularAutomata.proofs.conditional.insert

/-!
# Headers made of fixed words and powers

The same parameter `b` controls every power. Set `b = k*m`, choosing the
packing width `k` larger than all the literal material and divisible by
each period. The block at position `p` is then determined just by comparing
`p` with the finitely many boundaries `a*m`, including equality.
-/

namespace CellularAutomata.Separation.Header

variable {α β : Type}

def copies (b : ℕ) (u : Word α) := (List.replicate b ()).flatMap (fun _ => u)

inductive Pattern : (ℕ → Word α) → Prop
  | literal (u : Word α) : Pattern (fun _ => u)
  | power (u : Word α) : Pattern (fun b => copies b u)
  | append {P R : ℕ → Word α} (left : Pattern P) (right : Pattern R) :
      Pattern (fun b => P b ++ R b)

namespace Pattern

variable {P : ℕ → Word α}

theorem flatMap (h : Pattern P) (f : α → Word β) :
    Pattern (fun b => (P b).flatMap f) := by
  induction h with
  | literal u => exact .literal _
  | power u =>
    simp only [copies, List.flatMap_assoc]
    exact .power (u.flatMap f)
  | append _ _ ih₁ ih₂ =>
    simp only [List.flatMap_append]
    exact ih₁.append ih₂

theorem map (h : Pattern P) (f : α → β) : Pattern (fun b => (P b).map f) := by
  simp only [List.map_eq_flatMap]
  exact h.flatMap _

theorem reverse (h : Pattern P) : Pattern (fun b => (P b).reverse) := by
  induction h with
  | literal _ => exact .literal _
  | power u =>
    simp only [copies, List.reverse_flatMap, List.reverse_replicate]
    exact .power u.reverse
  | append _ _ ih₁ ih₂ =>
    simp only [List.reverse_append]
    exact ih₂.append ih₁

theorem fill (h : Pattern P) (x : β) :
    Pattern (fun b => List.replicate (P b).length x) := by
  simpa only [List.map_const'] using h.map (fun _ => x)

private theorem size (b : ℕ) (u : Word α) : (copies b u).length = u.length*b := by
  simp only [copies, List.length_flatMap, List.map_replicate, List.sum_replicate_nat,
    Nat.mul_comm b]

theorem length (h : Pattern P) : ∃ d c : ℕ, ∀ b, (P b).length = d*b+c := by
  induction h with
  | literal u => exact ⟨0, u.length, by simp⟩
  | power u => exact ⟨u.length, 0, by simp [size]⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨d,c,left⟩ := ih₁
    obtain ⟨e,l,right⟩ := ih₂
    refine ⟨d+e,c+l,?_⟩
    intro b
    rw [List.length_append, left, right, Nat.add_mul]
    omega

private theorem periodic (b : ℕ) (u : Word α) (i : ℕ) (inside : i < u.length*b) :
    (copies b u)[i]? = u[i % u.length]? := by
  induction b generalizing i with
  | zero => simp at inside
  | succ b ih =>
    change (u ++ copies b u)[i]? = _
    by_cases first : i < u.length
    · rw [List.getElem?_append_left first, Nat.mod_eq_of_lt first]
    · rw [Nat.mul_succ] at inside
      rw [List.getElem?_append_right (by omega), Nat.mod_eq_sub_mod (by omega), ih _ (by omega)]

def Same (D m n p q : ℕ) : Prop :=
  ∀ a ≤ D, (p < a*m ↔ q < a*n) ∧ (p = a*m ↔ q = a*n)

variable {D k m n p q j : ℕ}

private theorem offset_lt (r s i c : ℕ) (hi : i < k) (hc : c < k) :
    k*r+i < k*s+c ↔ r < s ∨ r = s ∧ i < c := by
  rcases lt_trichotomy r s with lt | eq | gt
  · have mul := Nat.mul_le_mul_left k lt
    rw [Nat.mul_succ] at mul
    omega
  · subst r; omega
  · have mul := Nat.mul_le_mul_left k gt
    rw [Nat.mul_succ] at mul
    omega

private theorem before_offset (same : Same D m n p q) {a c : ℕ}
    (ha : a ≤ D) (hj : j < k) (hc : c < k) :
    k*p+j < k*(a*m)+c ↔ k*q+j < k*(a*n)+c := by
  rw [offset_lt _ _ _ _ hj hc, offset_lt _ _ _ _ hj hc, (same a ha).1, (same a ha).2]

/-- Query a segment from the right. `start` is the length of the suffix
following that segment, so an append simply changes this offset. -/
private def fetch (u : Word α) (start i : ℕ) :=
  if i < start then none else u.reverse[i-start]?

private theorem fetch_append (u v : Word α) (s i : ℕ) :
    fetch (u ++ v) s i = if i < s+v.length then fetch v s i else fetch u (s+v.length) i := by
  by_cases early : i < s
  · simp [fetch, early, show i < s+v.length by omega]
  · rw [fetch, ite_eq_right early, List.reverse_append, List.getElem?_append, List.length_reverse]
    simp only [Nat.sub_lt_iff_lt_add' (le_of_not_gt early)]
    split <;> simp [fetch, *, Nat.sub_sub]

private theorem literal_agree (u : Word α) (same : Same D m n p q) {a c : ℕ}
    (ha : a ≤ D) (hj : j < k) (hc : c+u.length < k) :
    fetch u (k*(a*m)+c) (k*p+j) = fetch u (k*(a*n)+c) (k*q+j) := by
  rcases lt_trichotomy p (a*m) with lt | eq | gt
  · have early := (offset_lt p (a*m) _ _ hj (show c < k by omega)).mpr (Or.inl lt)
    rw [fetch, fetch, ite_eq_left early,
      ite_eq_left ((before_offset same ha hj (by omega)).mp early)]
  · have eq' := (same a ha).2.mp eq
    simp [fetch, eq, eq', Nat.add_sub_add_left]
  · have past (r s : ℕ) (h : r > s) : fetch u (k*s+c) (k*r+j) = none := by
      have mul := Nat.mul_le_mul_left k h
      rw [Nat.mul_succ] at mul
      rw [fetch, ite_eq_right (by omega), List.getElem?_eq_none (by rw [List.length_reverse]; omega)]
    have := same a ha
    rw [past p _ gt, past q _ (by omega)]

private theorem fetch_power (u : Word α) (b s i : ℕ) :
    fetch (copies b u) s i =
      if i < s then none else if i < s+u.length*b then u.reverse[(i-s)%u.length]? else none := by
  have rev : (copies b u).reverse = copies b u.reverse := by
    rw [copies, List.reverse_flatMap, List.reverse_replicate]
    rfl
  rw [fetch, rev]
  split
  · rfl
  · split
    · simpa only [List.length_reverse] using periodic b u.reverse (i-s) (by simp; omega)
    · rw [List.getElem?_eq_none (by rw [size, List.length_reverse]; omega)]

private theorem power_agree (u : Word α) (same : Same D m n p q) {a c : ℕ}
    (ha : a+u.length ≤ D) (hj : j < k) (hc : c < k) (align : D.factorial ∣ k) :
    fetch (copies (k*m) u) (k*(a*m)+c) (k*p+j) =
      fetch (copies (k*n) u) (k*(a*n)+c) (k*q+j) := by
  have endPos (t : ℕ) : k*(a*t)+c+u.length*(k*t) = k*((a+u.length)*t)+c := by ring
  by_cases empty : u.length = 0
  · simp [fetch_power, empty]
  have period := (Nat.dvd_factorial (Nat.pos_of_ne_zero empty) (by omega : u.length ≤ D)).trans align
  have phase (x y r : ℕ) : k*x+r ≡ k*y+r [MOD k] := by
    simp [Nat.ModEq]
  have start := before_offset same (by omega : a ≤ D) hj hc
  have eq : k*p+j-(k*(a*m)+c) ≡ k*q+j-(k*(a*n)+c) [MOD u.length] :=
    (Nat.ModEq.sub' (not_lt.symm.trans (start.not.trans not_lt))
      (phase p q j) (phase (a*m) (a*n) c)).of_dvd period
  rw [fetch_power, fetch_power, endPos, endPos]
  exact if_congr start rfl (if_congr (before_offset same ha hj hc)
    (congrArg (fun i => u.reverse[i]?) eq) rfl)

private theorem fetch_agree (same : Same D m n p q) (hj : j < k) (align : D.factorial ∣ k)
    (pattern : Pattern P) {d c : ℕ} (len : ∀ b, (P b).length = d*b+c)
    {a l : ℕ} (room : a+d ≤ D) (fit : l+c < k) :
    fetch (P (k*m)) (k*(a*m)+l) (k*p+j) = fetch (P (k*n)) (k*(a*n)+l) (k*q+j) := by
  induction pattern generalizing d c a l with
  | literal u =>
    have := len 0
    simp only [Nat.mul_zero, Nat.zero_add] at this
    exact literal_agree u same (by omega) hj (by omega)
  | power u =>
    have scale := len 1
    have base := len 0
    simp only [size, Nat.mul_one, Nat.mul_zero, Nat.zero_add] at base scale
    exact power_agree u same (by omega) hj (by omega) align
  | @append left right hl hr ih₁ ih₂ =>
    obtain ⟨x,r,ll⟩ := hl.length
    obtain ⟨y,s,lr⟩ := hr.length
    have base := len 0
    have scale := len 1
    simp only [List.length_append, ll, lr, Nat.mul_zero, Nat.mul_one, Nat.zero_add] at base scale
    have shift (t : ℕ) : k*(a*t)+l+(right (k*t)).length = k*((a+y)*t)+(l+s) := by
      rw [lr]; ring
    rw [fetch_append, fetch_append, shift, shift]
    exact if_congr (before_offset same (by omega : a+y ≤ D) hj (by omega : l+s < k))
      (ih₂ lr (by omega) (by omega)) (ih₁ ll (by omega) (by omega))

theorem block_eq (pattern : Pattern P) {c : ℕ} (len : ∀ b, (P b).length = D*b+c)
    (align : D.factorial ∣ k) (fit : c < k) (same : Same D m n p q) :
    block k (P (k*m)) p = block k (P (k*n)) q := by
  funext j
  have step := fetch_agree same (show k-1-j.val < k by omega) align pattern len
    (by omega : 0+D ≤ D) (by omega : 0+c < k)
  simpa only [fetch, block, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.not_lt_zero,
    ite_false, Nat.sub_zero] using step

end Pattern
end CellularAutomata.Separation.Header
