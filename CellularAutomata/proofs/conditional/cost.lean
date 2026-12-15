import CellularAutomata.proofs.conditional.routine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option

/-!
# Cost bounds for composing deterministic word routines

We charge both execution time and output size. The input to a loop body
is bounded afresh at each iteration; composing a polynomial time estimate
with itself a variable number of times would not give a polynomial.
-/

namespace CellularAutomata.Separation

open Turing.MultiTapeTM

/-- A word uses one fixed finite table, even for function-valued instructions. -/
noncomputable abbrev wordEnc (α : Type) [Finite α] := encList (encFinite α)

class Register (α : Type) where
  cells : α → ℕ
  tapeEnc : α ↪ List Bool

export Register (cells tapeEnc)

instance : Register ℕ := ⟨id, encUnary⟩
instance : Register Bool := ⟨fun _ => 1, encBool⟩
noncomputable instance [Finite α] : Register (List α) := ⟨List.length, wordEnc α⟩
instance [Register α] [Register β] : Register (α × β) :=
  ⟨fun p => cells p.1 + cells p.2, encProd tapeEnc tapeEnc⟩
noncomputable instance (priority := low) [Fintype α] : Register α := ⟨fun _ => 1, encFinite α⟩

@[simp] theorem cells_pair [Register α] [Register β] (x : α × β) :
    cells x = cells x.1 + cells x.2 := rfl
@[simp] theorem cells_word [Finite α] (w : List α) : cells w = w.length := rfl
@[simp] theorem cells_nat (n : ℕ) : cells n = n := rfl

def Poly {X : Type} (size cost : X → ℕ) : Prop :=
  ∃ d : ℕ, ∀ x, cost x ≤ (size x + 2)^d

namespace Poly
variable {X Y : Type} {u f g : X → ℕ}

theorem base : Poly u u := ⟨1, fun x => by rw [Nat.pow_one]; omega⟩

theorem constant (k : ℕ) : Poly u (fun _ => k) :=
  ⟨k, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k)⟩

theorem mono (h : Poly u f) (bound : ∀ x, g x ≤ f x) : Poly u g := by
  obtain ⟨d,fit⟩ := h
  exact ⟨d, fun x => (bound x).trans (fit x)⟩

theorem add (a : Poly u f) (b : Poly u g) : Poly u (fun x => f x + g x) := by
  obtain ⟨d,fit⟩ := a
  obtain ⟨e,other⟩ := b
  refine ⟨max d e + 1, fun x => ?_⟩
  have left := (fit x).trans (Nat.pow_le_pow_right (by omega) (le_max_left d e))
  have right := (other x).trans (Nat.pow_le_pow_right (by omega) (le_max_right d e))
  rw [Nat.pow_succ]
  exact (Nat.add_le_add left right).trans
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

theorem mul (a : Poly u f) (b : Poly u g) : Poly u (fun x => f x * g x) := by
  obtain ⟨d,fit⟩ := a
  obtain ⟨e,other⟩ := b
  exact ⟨d+e, fun x => by rw [Nat.pow_add]; exact Nat.mul_le_mul (fit x) (other x)⟩

theorem pow (a : Poly u f) (n : ℕ) : Poly u (fun x => (f x)^n) := by
  obtain ⟨d,fit⟩ := a
  exact ⟨d*n, fun x => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (fit x) n⟩

theorem after {v cost : Y → ℕ} (b : Poly v cost) (map : X → Y)
    (a : Poly u (fun x => v (map x))) : Poly u (fun x => cost (map x)) := by
  obtain ⟨d,fit⟩ := b
  exact ((a.add (constant 2)).pow d).mono fun x => fit (map x)

end Poly

theorem substitution_bound [Fintype α] (f : α → List β) :
    Poly cells (fun w : List α => (w.flatMap f).length) := by
  let limit := Finset.univ.sup (fun a => (f a).length)
  refine ((Poly.base (u := cells)).mul (Poly.constant limit)).mono ?_
  intro w
  rw [cells_word]
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (Finset.le_sup (f := fun b => (f b).length) (Finset.mem_univ a))

/-- A fold dispatches on a finite alphabet. Take a common degree over
all branches, and bound the work on each successively shorter word. -/
theorem fold_bound [Finite α] [Fintype β] (f : List α → β → List α) (cost : β → List α → ℕ)
    (per : ∀ a, Poly cells (cost a)) (size : ∀ w a, (f w a).length ≤ w.length) :
    Poly cells (fun x : List α × List β => foldTime f cost x.1 x.2) ∧
    Poly cells (fun x : List α × List β => (x.2.foldl f x.1).length) := by
  obtain ⟨degree,fit⟩ := Classical.skolem.mp per
  let d := Finset.univ.sup degree
  have total (w : List α) (as : List β) :
      foldTime f cost w as ≤ as.length * ((w.length+2)^d+1) + 1 ∧
      (as.foldl f w).length ≤ w.length := by
    induction as generalizing w with
    | nil => simp [foldTime]
    | cons a as ih =>
      obtain ⟨rest,small⟩ := ih (f w a)
      have step : cost a w ≤ (w.length+2)^d :=
        (fit a w).trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ a)))
      have less := Nat.pow_le_pow_left (Nat.add_le_add_right (size w a) 2) d
      have bound := rest.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right less 1)) 1)
      refine ⟨?_, small.trans (size w a)⟩
      rw [foldTime, List.length_cons, Nat.succ_mul]
      omega
  have left : Poly cells (fun x : List α × List β => x.1.length) :=
    Poly.base.mono fun _ => Nat.le_add_right _ _
  have right : Poly cells (fun x : List α × List β => x.2.length) :=
    Poly.base.mono fun _ => Nat.le_add_left _ _
  have tick := ((left.add (Poly.constant 2)).pow d).add (Poly.constant 1)
  exact ⟨((right.mul tick).add (Poly.constant 1)).mono fun x => (total x.1 x.2).1,
    left.mono fun x => (total x.1 x.2).2⟩

theorem loop_bound [Finite α] [Register β] (f : β → List α → List α) {cost : β × List α → ℕ}
    (per : Poly cells cost) {u budget : X → ℕ} {args : X → β} {count : X → ℕ}
    {init : X → List α} (params : Poly u (fun x => cells (args x))) (cap : Poly u budget)
    (short : ∀ x, count x ≤ budget x)
    (small : ∀ x i, i ≤ count x → ((f (args x))^[i] (init x)).length ≤ budget x) :
    Poly u (fun x => loopTime f cost (args x) (init x) (count x)) := by
  obtain ⟨d,fit⟩ := per
  have tick := (((params.add cap).add (Poly.constant 2)).pow d).add (Poly.constant 1)
  refine (((cap.mono short).mul tick).add (Poly.constant 1)).mono ?_
  intro x
  suffices ∀ i ≤ count x, loopTime f cost (args x) (init x) i ≤
      i * ((cells (args x) + budget x + 2)^d + 1) + 1 from this _ le_rfl
  intro i hi
  induction i with
  | zero => simp [loopTime]
  | succ i ih =>
    have next := fit (args x, (f (args x))^[i] (init x))
    simp only [cells_pair, cells_word] at next
    have step := next.trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_left (small x i (by omega)) _) 2) d)
    have prev := ih (by omega)
    rw [loopTime, Nat.succ_mul]
    omega

end CellularAutomata.Separation
