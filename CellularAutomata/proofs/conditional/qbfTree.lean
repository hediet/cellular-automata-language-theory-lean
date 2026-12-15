import CellularAutomata.proofs.conditional.tracks

/-!
The newest answer sits at the origin. Enumerate assignments in reverse
order, varying the innermost bit fastest. At stride `2^i` the same
instruction combines every pair of adjacent subtrees of height `i`.
-/

namespace CellularAutomata.Separation.Prenex

def gate (q a b : Bool) := if q then a || b else a && b

def bind (qs : List Bool) (f : Word Bool → Bool) : Word Bool → Bool :=
  qs.foldl (fun g q h => gate q (g (false :: h)) (g (true :: h))) f

theorem bind_snoc (qs : List Bool) (q : Bool) (f : Word Bool → Bool) (h : Word Bool) :
    bind (qs ++ [q]) f h = gate q (bind qs f (false :: h)) (bind qs f (true :: h)) := by
  rw [bind, List.foldl_append]
  rfl

def choices : ℕ → List (Word Bool)
  | 0 => [[]]
  | b+1 => (choices b).map (· ++ [false]) ++ (choices b).map (· ++ [true])

@[simp] theorem choices_length (b : ℕ) : (choices b).length = 2^b := by
  induction b <;> simp [choices, *, pow_succ, Nat.mul_two]

theorem choice_length {b : ℕ} {y : Word Bool} (hy : y ∈ choices b) : y.length = b := by
  induction b generalizing y with
  | zero => simp [choices] at hy; simp [hy]
  | succ b ih =>
    simp only [choices, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> simp [ih hw]

def Stores (s : Row) (p : ℤ) (xs : List Bool) : Prop :=
  ∀ i : ℕ, ∀ hi : i < xs.length, (s (p+i)).answer = xs[i]

private theorem split_store {s : Row} {p : ℤ} {xs ys : List Bool}
    (ok : Stores s p (xs ++ ys)) : Stores s p xs ∧ Stores s (p+xs.length) ys := by
  constructor
  · intro i hi
    exact (ok i (by simp; omega)).trans (List.getElem_append_left hi)
  · intro i hi
    rw [add_assoc, ← Nat.cast_add, ok _ (by simp [hi]), List.getElem_append_right (by omega)]
    simp

def roundCode (stride : ℕ) (q : Bool) : Code :=
  fetch Cell.answer stride ++ [localOp fun c => { c with answer := gate q c.answer c.scratch }]

def extend (state : ℕ × Code) (q : Bool) : ℕ × Code :=
  (state.1 * 2, state.2 ++ roundCode state.1 q)

def tree (qs : List Bool) : Code := (qs.foldl extend (1, [])).2

theorem stride (qs : List Bool) : (qs.foldl extend (1, [])).1 = 2^qs.length := by
  induction qs using List.reverseRecOn with
  | nil => rfl
  | append_singleton qs q ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, extend, ih]
    simp [pow_succ]

theorem tree_snoc (qs : List Bool) (q : Bool) :
    tree (qs ++ [q]) = tree qs ++ roundCode (2^qs.length) q := by
  simp only [tree, List.foldl_append, List.foldl_cons, List.foldl_nil, extend, stride]

theorem tree_length (qs : List Bool) : (tree qs).length + 1 = 2^qs.length + 2*qs.length := by
  induction qs using List.reverseRecOn with
  | nil => rfl
  | append_singleton qs q ih =>
    rw [tree_snoc, List.length_append]
    have len (n : ℕ) : (roundCode n q).length = n+2 := by
      change ((_ :: List.replicate n (pull true)) ++ [_] : Code).length = _
      simp
    rw [len, List.length_append, List.length_singleton, pow_succ]
    omega

theorem tree_spec (qs : List Bool) (f : Word Bool → Bool) (h : Word Bool)
    (s : Row) (p : ℤ)
    (ok : Stores s p ((choices qs.length).map fun y => f (y ++ h))) :
    (run (tree qs) s p).answer = bind qs f h := by
  induction qs using List.reverseRecOn generalizing h p with
  | nil => simpa [tree, bind, choices] using ok 0 (by simp [choices])
  | append_singleton qs q ih =>
    simp only [List.length_append, List.length_singleton, choices, List.map_append,
      List.map_map, Function.comp_def, List.append_assoc, List.singleton_append] at ok
    obtain ⟨left, right⟩ := split_store ok
    rw [List.length_map, choices_length] at right
    rw [tree_snoc, bind_snoc, roundCode, run_append, run_append, run_cons, run_nil,
      local_tick, run_fetch]
    exact congrArg₂ (gate q) (ih _ _ left) (ih _ _ right)

end CellularAutomata.Separation.Prenex
