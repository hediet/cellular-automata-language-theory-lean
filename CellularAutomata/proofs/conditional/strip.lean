import CellularAutomata.proofs.conditional.search

/-!
# The suffix-dependent part of a real-time computation

Put column `j` at physical position `N + j - t`, where `N` is the
prefix length. The two columns just to the left of the suffix never
see a suffix letter. All other columns can be computed in a finite
one-way array driven by those two boundary traces.
-/

namespace CellularAutomata.Separation.Strip

variable {Q α : Type} {r : ℕ}

def extend (wall : Q × Q) (cells : Fin r → Q) : Fin (r+2) → Q :=
  Fin.cons wall.1 (Fin.cons wall.2 cells)

theorem neighbor (wall : Q × Q) (cells : Fin r → Q) (j : Fin r) :
    extend wall cells j.succ.castSucc =
      if h : 0 < j.val then cells ⟨j.val-1, by omega⟩ else wall.2 := by
  cases r with
  | zero => exact Fin.elim0 j
  | succ r => cases j using Fin.cases <;> rfl

def step (rule : Q → Q → Q → Q) (wall : Q × Q) (cells : Fin r → Q) (j : Fin r) : Q :=
  let padded := extend wall cells
  rule (padded j.castSucc.castSucc) (padded j.succ.castSucc) (cells j)

/-- At each tick only `r` new states are computed. No right boundary is needed. -/
def row (rule : Q → Q → Q → Q) (wall : Trace (Q × Q)) (initial : Fin r → Q) :
    ℕ → Fin r → Q
  | 0 => initial
  | t+1 => step rule (wall t) (row rule wall initial t)

/-- Project one component of a product strip, including its two input wires. -/
theorem row_map {R : Type} {rule : Q → Q → Q → Q} {subrule : R → R → R → R}
    {wall : Trace (Q × Q)} {subwall : Trace (R × R)} {initial : Fin r → Q}
    {seed : Fin r → R} (π : Q → R)
    (commute : ∀ l c d, π (rule l c d) = subrule (π l) (π c) (π d))
    (init : ∀ j, π (initial j) = seed j)
    (edge : ∀ t, Prod.map π π (wall t) = subwall t) (t : ℕ) (j : Fin r) :
    π (row rule wall initial t j) = row subrule subwall seed t j := by
  induction t generalizing j with
  | zero => exact init j
  | succ t ih =>
    have padded (i : Fin (r+2)) :
        π (extend (wall t) (row rule wall initial t) i) =
          extend (subwall t) (row subrule subwall seed t) i := by
      rw [← edge]
      refine Fin.cases rfl (fun k => Fin.cases rfl (fun p => ih p) k) i
    simp only [row, step, commute, padded, ih]

section Cuts

variable (rule : Q → Q → Q → Q) {wall other : Trace (Q × Q)}

theorem row_eq_later {u v : Fin r → Q} {t T : ℕ}
    (same : row rule wall u t = row rule wall v t) (later : t ≤ T) :
    row rule wall u T = row rule wall v T := by
  induction T, later using Nat.le_induction with
  | base => exact same
  | succ T _ ih => exact congrArg (step rule (wall T)) ih

private theorem padded_eq {a b : Q × Q} {u v : Fin r → Q} {j : Fin r}
    (edge : j.val < 2 → a = b) (prev : ∀ k : Fin r, j.val ≤ k.val+2 → u k = v k)
    (i : Fin (r+2)) (right : j.val ≤ i.val) :
    extend a u i = extend b v i := by
  cases i using Fin.cases with
  | zero => exact congrArg Prod.fst (edge (lt_of_le_of_lt right (by simp)))
  | succ i =>
    cases i using Fin.cases with
    | zero => exact congrArg Prod.snd (edge (lt_of_le_of_lt right (by simp)))
    | succ i => exact prev i right

/-- After the walls diverge, the disagreement advances at most two columns
per tick. In particular, only `N + ceil(j/2)` wall pairs can affect `(N+j,j)`. -/
theorem row_eq_of_wall_prefix {n : ℕ} (same : ∀ i < n, wall i = other i)
    (initial : Fin r → Q) (t : ℕ) (j : Fin r) (outside : 2*t ≤ 2*n + j.val) :
    row rule wall initial t j = row rule other initial t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have paired := padded_eq (j := j) (fun _ => same t (by omega))
      (fun k _ => ih k (by omega))
    show step rule (wall t) _ j = step rule (other t) _ j
    simp only [step, paired j.castSucc.castSucc le_rfl, paired j.succ.castSucc (by simp),
      ih j (by omega)]

end Cuts

section Geometry

variable (C : CA_rt α) (front : Word α)

/-- Prepared once, independently of both the suffix and its length. -/
def boundary (t : ℕ) : C.Q × C.Q :=
  (C.nextt front t (front.length - (t : ℤ) - 2),
   C.nextt front t (front.length - (t : ℤ) - 1))

private theorem before (back : Word α) (t : ℕ) (p : ℤ) (early : p + t < front.length) :
    C.nextt front t p = C.nextt (front ++ back) t p := by
  apply nextt_congr
  intro x hx
  show C.embed (word_to_config front x) = C.embed (word_to_config (front ++ back) x)
  by_cases pos : 0 ≤ x
  · have lo : 0 ≤ x ∧ x < front.length := ⟨pos, by omega⟩
    have hi : 0 ≤ x ∧ x < (front ++ back).length := ⟨pos, by rw [List.length_append]; omega⟩
    simp only [word_to_config, lo, hi, List.getElem_append_left (show
      x.toNat < front.length by omega)]
  · simp [word_to_config, pos]

private theorem extended_diagonal (back : Word α) (t : ℕ) (cells : Fin r → C.Q)
    (matchesRow : ∀ j : Fin r, cells j =
      C.nextt (front ++ back) t (front.length + (j.val : ℤ) - t)) (i : Fin (r+2)) :
    extend (boundary C front t) cells i =
      C.nextt (front ++ back) t (front.length + (i.val : ℤ) - t - 2) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · show (boundary C front t).1 = _
    simp only [boundary, Fin.val_zero, Nat.cast_zero, add_zero]
    exact before C front back t _ (by omega)
  · show (boundary C front t).2 = _
    simp only [boundary, Fin.val_succ, Fin.val_zero]
    rw [show (front.length : ℤ) + ↑(0+1 : ℕ) - t - 2 = front.length - (t : ℤ) - 1 by omega]
    exact before C front back t _ (by omega)
  · show cells k = _
    rw [matchesRow, Fin.val_succ, Fin.val_succ]
    congr 1
    omega

/-- Exact state equality, including for machines with a changing exterior. -/
theorem diagonal (stream : Fin r → α) (t : ℕ) (j : Fin r) :
    row C.δ (boundary C front) (C.inner ∘ stream) t j =
      C.nextt (front ++ List.ofFn stream) t (front.length + (j.val : ℤ) - t) := by
  induction t generalizing j with
  | zero =>
    show C.inner (stream j) = C.embed (word_to_config (front ++ List.ofFn stream) _)
    rw [Nat.cast_zero, sub_zero, ← Nat.cast_add, word_to_config_natcast_eq (by simp),
      List.getElem_append_right (by omega), List.getElem_ofFn]
    simp [CellAutomaton.inner]
  | succ t ih =>
    show step C.δ (boundary C front t) _ j = _
    rw [CellAutomaton.nextt_succ, CellAutomaton.next_apply]
    simp only [step, extended_diagonal C front _ t _ ih, ih, Fin.val_castSucc, Fin.val_succ]
    congr 1 <;> congr 1 <;> omega

theorem endpoint (stream : Fin r → α) (j : Fin r) :
    row C.δ (boundary C front) (C.inner ∘ stream) (front.length+j.val) j =
      C.nextt (front ++ List.ofFn stream) (front.length+j.val) 0 := by
  rw [diagonal, Nat.cast_add, sub_self]

end Geometry

/-- All full windows, with one fixed boundary even as the stream grows.
The offset `N` is the time at column zero. -/
def Realizes (D : CellAutomaton Bool Bool) (wall : Trace (D.Q × D.Q))
    (N b : ℕ) (f : Word Bool → Bool) : Prop :=
  ∀ {r : ℕ} (stream : Fin r → Bool) (j : Fin r), b ≤ j.val →
    D.project (row D.δ wall (D.embed ∘ stream) (N+j.val) j) =
      f (Query.window b (List.ofFn stream) j.val)

/-- Even allowing arbitrary preprocessing, the local device must be fixed
before the program and all window sizes. -/
def Universal (D : CellAutomaton Bool Bool) : Prop :=
  ∀ (b : ℕ) (code : Code) (h : Word Bool), ∃ wall,
    Realizes D wall (b+h.length+3*code.length+2) b (fun y => eval code (y ++ h))

theorem universal_of_sliding {C : CA_rt Token} (all : Sliding C) :
    Universal (C.toCellAutomaton.map_embed (some ∘ Token.send ∘ some)) := by
  intro b code h
  refine ⟨boundary C (Query.body b code h), ?_⟩
  intro r stream j full
  rw [← Query.body_length]
  have answer := all b code h (List.ofFn stream) j.val full (by simp)
  rw [List.map_ofFn, ← endpoint] at answer
  exact answer

theorem universal_of_binary (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    ∃ D, Universal D := by
  obtain ⟨C, all, _⟩ := Query.sliding_and_search_of_binary collapse
  exact ⟨_, universal_of_sliding all⟩

theorem strict_of_no_universal (lower : ¬∃ D, Universal D) :
    ℒ (CA_rt Bool) ⊂ ℒ (CA_lt Bool) :=
  ssubset_of_subset_of_ne ca_rt_subset_ca_lt (fun collapse => lower (universal_of_binary collapse))

end CellularAutomata.Separation.Strip
