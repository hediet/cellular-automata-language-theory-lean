import CellularAutomata.proofs.conditional.words
import Mathlib.Data.Fintype.Option

/-! A uniform list of witnesses. At a separator the reversal starts
with the separator followed by the current block in forward order. -/

namespace CellularAutomata.Separation

abbrev Catalog := List (Option Bool)

private def extend (bit : Bool) : Option Bool → Catalog
  | none => [some bit, none]
  | some v => [some v]

def grow (s : Catalog) := s.flatMap (extend false) ++ s.flatMap (extend true)

theorem pass_grow : Pass grow :=
  (Pass.identity.flatMap (extend false)).append (Pass.identity.flatMap (extend true))

def catalog (b : ℕ) : Catalog := grow^[b] [none]

private def blocks : ℕ → List (List Bool)
  | 0 => [[]]
  | b+1 => (blocks b).map (false :: ·) ++ (blocks b).map (true :: ·)

private theorem mem_blocks (b : ℕ) (y : List Bool) : y ∈ blocks b ↔ y.length = b := by
  induction b generalizing y with
  | zero => simp [blocks]
  | succ b ih =>
    cases y with
    | nil => simp [blocks]
    | cons bit rest => cases bit <;> simp [blocks, ih]

private def emit (y : List Bool) : Catalog := y.reverse.map some ++ [none]

private theorem extend_emit (bit : Bool) (y : List Bool) :
    (emit y).flatMap (extend bit) = emit (bit :: y) := by
  have keep (w : List Bool) : (w.map some).flatMap (extend bit) = w.map some := by
    induction w <;> simp_all [extend]
  rw [emit, List.flatMap_append, keep]
  simp [emit, extend, List.append_assoc]

private theorem as_blocks (b : ℕ) : catalog b = (blocks b).flatMap emit := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show catalog (b+1) = grow (catalog b) from Function.iterate_succ_apply' _ _ _,
      ih, grow, blocks, List.flatMap_append, List.flatMap_map, List.flatMap_map,
      List.flatMap_assoc, List.flatMap_assoc]
    simp only [extend_emit]

theorem catalog_covers {b : ℕ} (y : List Bool) (hy : y.length = b) :
    ∃ pre post : Catalog, catalog b = pre ++ (y.reverse.map some ++ [none]) ++ post := by
  obtain ⟨us,vs,eq⟩ := List.mem_iff_append.mp ((mem_blocks b y).mpr hy)
  refine ⟨us.flatMap emit, vs.flatMap emit, ?_⟩
  rw [as_blocks, eq, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rfl

@[simp] theorem catalog_length (b : ℕ) : (catalog b).length = (b+1)*2^b := by
  have count : (blocks b).length = 2^b := by
    induction b with
    | zero => rfl
    | succ b ih => simp [blocks, ih, pow_succ, Nat.mul_two]
  have same : (blocks b).map (fun y => (emit y).length) =
      List.replicate (blocks b).length (b+1) := by
    apply List.map_eq_replicate_iff.mpr
    intro y hy
    simp [emit, (mem_blocks b y).mp hy]
  rw [as_blocks, List.length_flatMap, same, count]
  simp [Nat.mul_comm]

end CellularAutomata.Separation
