import CellularAutomata.proofs.conditional.orbitLandmarks
import CellularAutomata.proofs.conditional.quantify

/-! Serialize both landmark families in one fixed-width witness, then
eliminate its blocks with the same searcher used inside power layers. -/

namespace CellularAutomata.Separation.Orbit
open Cslib Clock Landmarks
noncomputable section

variable {R h v h' v' : ℕ}

private def serialize (family : Fin R → Seed h v) : List Bool :=
  (List.ofFn family).flatMap fun seed => List.ofFn seed.1 ++ List.ofFn seed.2

private theorem serialize_length (family : Fin R → Seed h v) :
    (serialize family).length = R * seedWidth h v := by
  simp [serialize, List.length_flatMap, seedWidth, Function.comp_def, List.ofFn_const]

private theorem skip {α : Type} (xs ys : List α) {n : ℕ} (len : xs.length = n) :
    (xs ++ ys).drop n = ys := len ▸ List.drop_left

private theorem bank_serialize (family : Fin R → Seed h v) (tail : List Bool) :
    bank h v (serialize family ++ tail) = family := by
  induction R with
  | zero => exact funext fun i => i.elim0
  | succ R ih =>
    let rest := fun j : Fin R => family j.succ
    have more : serialize family ++ tail =
        (List.ofFn (family 0).1 ++ List.ofFn (family 0).2) ++ (serialize rest ++ tail) := by
      simp only [serialize, List.ofFn_succ (f := family), List.flatMap_cons, List.append_assoc, rest]
    rw [more]
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [bank, Fin.val_zero, Nat.zero_mul, List.drop_zero, List.append_assoc,
        skip _ _ (List.length_ofFn (f := (family 0).1)), BitString.ofList_ofFn_append]
    | succ i =>
      have move : ((List.ofFn (family 0).1 ++ List.ofFn (family 0).2) ++
          (serialize rest ++ tail)).drop (i.succ.val * seedWidth h v) =
          (serialize rest ++ tail).drop (i.val * seedWidth h v) := by
        rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
          skip _ _ (by simp [seedWidth])]
      simp only [bank, move]
      exact congrFun (ih rest) i

theorem bank_pair (a : Fin R → Seed h v) (b : Fin R → Seed h' v') {n : ℕ}
    (fit : R * (seedWidth h v + seedWidth h' v') ≤ n) :
    ∃ w : List Bool, w.length = n ∧ bank h v w = a ∧
      bank h' v' (w.drop (R * seedWidth h v)) = b := by
  let padding := List.replicate (n - R * (seedWidth h v + seedWidth h' v')) false
  refine ⟨serialize a ++ (serialize b ++ padding), ?_, bank_serialize _ _, ?_⟩
  · simp only [List.length_append, serialize_length, padding, List.length_replicate]
    rw [Nat.mul_add] at fit ⊢
    omega
  · rw [skip _ _ (serialize_length a), bank_serialize]

def blockCount (k : ℕ) := 4 * graphs k * D k

def withSeeds (k : ℕ) (p : Instance) (w : List Bool) : Prop :=
  let m := block k p.1
  let first := bank (R := graphs k) (raw k*m) (fine k*m) w
  let second := bank (R := graphs k) (outerHigh k p.1) (coarse k*m)
    (w.drop (graphs k * seedWidth (raw k*m) (fine k*m)))
  let inner := jump (originalFields k p.1) first (p.2.1.eval Circuits.Boolean.interpretation)
    p.2.2.1 p.2.2.2 (2^m * 2^(raw k*m))
  let outer := jump (labelFields k p.1) second inner (some none) none (fan k ^ (depth k*m))
  outer^[(2^m)^D k] (some none) = none

theorem test_withSeeds (k : ℕ) (p : Instance) :
    test k p ↔ ∃ w : List Bool, w.length = blockCount k * block k p.1 ∧ withSeeds k p w := by
  constructor
  · rintro ⟨first, second, accept⟩
    obtain ⟨w, length, a, b⟩ := bank_pair first second (seed_blocks k p.1)
    refine ⟨w, length, ?_⟩
    simp only [withSeeds, a, b]
    exact accept
  · rintro ⟨w, _, accept⟩
    exact ⟨bank _ _ w, bank _ _ (w.drop (graphs k *
      seedWidth (raw k * block k p.1) (fine k * block k p.1))), accept⟩

variable (C : CA_rt Token)

def eliminate (m : ℕ) : ℕ → Code → Code
  | 0, child => child
  | n+1, child => eliminate m n (Packed.quantify C (n*m,m,catalog m) child)

theorem eliminate_spec (search : Search C) (m n : ℕ) (child : Code) :
    eval (eliminate C m n child) [] = true ↔
      ∃ w : List Bool, w.length = n*m ∧ eval child w = true := by
  induction n generalizing child with
  | zero => simp [eliminate]
  | succ n ih =>
    rw [eliminate, ih, Nat.succ_mul]
    constructor
    · rintro ⟨tail, len, ok⟩
      rw [Packed.quantify_spec C search, ← len, buffer_self] at ok
      obtain ⟨head, size, accept⟩ := ok
      exact ⟨head ++ tail, by simp [size, len, Nat.add_comm], accept⟩
    · rintro ⟨w, len, accept⟩
      have size : (w.drop m).length = n*m := by simp [len]
      refine ⟨w.drop m, size, ?_⟩
      rw [Packed.quantify_spec C search, ← size, buffer_self]
      exact ⟨w.take m, by simp [len], by rwa [List.take_append_drop]⟩

theorem close_seeds (search : Search C) (k : ℕ) (p : Instance) (child : Code)
    (correct : ∀ w : List Bool, w.length = blockCount k * block k p.1 →
      (eval child w = true ↔ withSeeds k p w)) :
    test k p ↔ eval (eliminate C (block k p.1) (blockCount k) child) [] = true := by
  rw [test_withSeeds, eliminate_spec C search]
  exact exists_congr fun w => and_congr_right fun len => (correct w len).symm

end
end CellularAutomata.Separation.Orbit
