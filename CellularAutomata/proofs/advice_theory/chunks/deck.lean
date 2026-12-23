import CellularAutomata.proofs.advice_theory.chunks.reservations

/-!
# Edges on a finite tape

Each record contains the groups of letters in forward order, then
one header with the old parent and copy instructions. Read the records
in decreasing deadline order. Neither colors nor resolved pointers
are supplied on the tape.
-/

namespace CellularAutomata.Advice.Unary.Edges

open MenuLinks

variable {I β : Type} {R W N n t : ℕ}

abbrev Card (I β : Type) (R : ℕ) := Option I → Piece β R
abbrev Header (I : Type) := I × (I → Option I)
abbrev Token (I β : Type) (R : ℕ) := Card I β R ⊕ Header I
abbrev Color (W : ℕ) := Fin (W+1)

variable (e : Edges I β) (R : ℕ)

def header (n : ℕ) : Header I :=
  (e.parent n,fun i => (e.save n i).elim some (fun _ => none))

def deck (n : ℕ) : ℕ → List (Card I β R)
  | 0 => []
  | t+1 =>
    if R*(n-(t+1)) < (e.label n).length then
      e.appendage R t n :: deck n t
    else []

def record (n : ℕ) : Word (Token I β R) :=
  (e.deck R n n).reverse.map Sum.inl ++ [.inr (e.header n)]

def script : ℕ → Word (Token I β R)
  | 0 => []
  | n+1 => e.record R (n+1) ++ script n

variable {e R}

theorem deck_cost (e : Edges I β) (pos : 0 < R) (n : ℕ) (le : t ≤ n) :
    (e.deck R n t).length ≤ e.amount R t n := by
  induction t with
  | zero => simp [deck]
  | succ t ih =>
    rw [deck]
    split
    next live =>
      have step : R*(n-t) = R*(n-(t+1))+R := by
        rw [show n-t = n-(t+1)+1 by omega,Nat.mul_succ]
      have := ih (by omega)
      unfold amount at *
      rw [List.length_cons]
      omega
    exact Nat.zero_le _

theorem script_cost (e : Edges I β) (pos : 0 < R) (N : ℕ) :
    (e.script R N).length ≤ N + ∑ n ∈ Finset.range (N+1), (e.label n).length := by
  induction N with
  | zero => simp [script]
  | succ N ih =>
    have cost := e.deck_cost pos (N+1) le_rfl
    simp only [amount,Nat.sub_self,Nat.mul_zero,Nat.sub_zero] at cost
    rw [script,record,List.length_append,List.length_append,List.length_map,List.length_reverse,
      List.length_singleton,Finset.sum_range_succ _ (N+1)]
    omega

theorem deck_empty (ok : e.Valid) (pos : 0 < R) (hn : 0 < n) :
    e.deck R n t = [] ↔ e.amount R t n = 0 := by
  cases t with
  | zero =>
    have size : (e.label n).length ≤ n := by
      have h := ok.length n hn
      rw [answer,List.length_append] at h
      omega
    simp [deck,amount,size.trans (Nat.le_mul_of_pos_left n pos)]
  | succ t =>
    rw [deck,amount]
    split <;> simp <;> omega

theorem coloring_at (e : Edges I β) (R W : ℕ) (le : t ≤ N) :
    let f := e.coloring R W N
    f t = free (((Finset.Ioc t N).filter fun j => e.Live R t j).image f) := by
  have same (k l i : ℕ) (after : N < i+k) (bound : k+l ≤ N+1) :
      e.paint R W N (k+l) i = e.paint R W N k i := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [← Nat.add_assoc,paint]
      dsimp only
      rw [ite_eq_right (by omega : i ≠ N-(k+l))]
      exact ih (by omega)
  let k := N-t
  have atTime : e.paint R W N (N+1) t = e.paint R W N (k+1) t := by
    rw [show N+1 = k+1+t by unfold k; omega]
    exact same _ _ _ (by unfold k; omega) (by unfold k; omega)
  dsimp only [coloring]
  rw [atTime,paint]
  dsimp only
  rw [show N-k = t by unfold k; omega,ite_eq_left rfl]
  congr 1
  apply Finset.image_congr
  intro i hi
  have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).1
  rw [show N+1 = k+(t+1) by unfold k; omega]
  exact (same _ _ _ (by unfold k; omega) (by unfold k; omega)).symm

end CellularAutomata.Advice.Unary.Edges
