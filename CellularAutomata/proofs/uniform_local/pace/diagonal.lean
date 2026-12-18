import CellularAutomata.proofs.uniform_local.pace.pyramid
import CellularAutomata.proofs.uniform_local.unit.terms

/-!
# Leaving a diagonal within bounded target depth

Designate one direction as free. Backwards, the other two directions
leave the diagonal. A literal or a departing reference has cost zero;
copying a free register costs nothing, even over arbitrarily many ticks.
At a target transition we pay one and choose the cheaper of the left and
middle subtrees. Both choices preserve `payload.length ≤ height + 1`.

Include the intermediate expressions of a local step on its pebble board.
This permits arbitrary nesting in the table without charging any cost for
the *physical* length of the search.
-/

namespace CellularAutomata.UniformLocal.Diagonal

open UnitRate (row at_dir run_step)
open Pyramid
open Motion (move)

variable {α β R : Type}

def cost (c : R → ℕ) : Term (Option β ⊕ R) → ℕ
  | .leaf (.inl _) => 0
  | .leaf (.inr j) => c j
  | .node l m _ => min (cost c l) (cost c m) + 1

def middle {γ : Type} : Term γ → ℕ
  | .leaf _ => 0
  | .node _ m _ => middle m + 1

variable (T : Table (Option α) (Option β)) (d : Fin 3) (w : Word α)

def distance : ℕ → ℤ → T.Slot → ℕ
  | 0,p,i => cost Empty.elim ((T.start (word_to_config w p)).2 i)
  | t+1,p,i =>
    cost (fun j => if j.1 = d then distance t (p+move d) j.2 else 0)
      ((T.step fun e => (row T w t p e).1).2 i)

section Board

variable [DecidableEq β] [DecidableEq R]

def expressions (u : T.Slot → Term (Option β ⊕ R)) :=
  Finset.univ.biUnion fun i => (u i).nodes

private def boardOf (u : T.Slot → Term (Option β ⊕ R)) (f : R → Term (Option β ⊕ Empty))
    (c : R → ℕ) : Finset (Pebble β) :=
  (expressions T u).image fun x => ((x.fill f).close,cost c x)

private theorem boardOf_has (u : T.Slot → Term (Option β ⊕ R)) (f : R → Term (Option β ⊕ Empty))
    (c : R → ℕ) (i : T.Slot) :
    ((u i |>.fill f |>.close),cost c (u i)) ∈ boardOf T u f c :=
  Finset.mem_image.mpr ⟨_,Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Term.mem_nodes _⟩,rfl⟩

private theorem boardOf_move (u : T.Slot → Term (Option β ⊕ R)) (f : R → Term (Option β ⊕ Empty))
    (c : R → ℕ) (old : Finset (Pebble β))
    (free : ∀ j, 0 < c j → ((f j).close,c j) ∈ old) :
    Move old (boardOf T u f c) := by
  rintro b l m r ⟨z,hz,same,large⟩
  obtain ⟨x,mem,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨i,_,inside⟩ := Finset.mem_biUnion.mp mem
  have sub (y : Term (Option β ⊕ R)) (hy : y ∈ x.nodes) (big : b < cost c y) :
      Supported (boardOf T u f c) b (y.fill f).close := by
    have incl {a v : Term (Option β ⊕ R)} (ha : a ∈ v.nodes) : a.nodes ⊆ v.nodes := by
      induction v with
      | leaf => simp only [Term.nodes,Finset.mem_singleton] at ha;rw [ha]
      | node l m r il im ir =>
        rw [Term.nodes,Finset.mem_insert,Finset.mem_union,Finset.mem_union] at ha
        rcases ha with rfl|(h|h)|h
        · exact Finset.Subset.refl _
        · exact (il h).trans (by rw [Term.nodes];grind)
        · exact (im h).trans (by rw [Term.nodes];grind)
        · exact (ir h).trans (by rw [Term.nodes];grind)
    exact ⟨_,Finset.mem_image.mpr ⟨y,Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,incl inside hy⟩,rfl⟩,rfl,big⟩
  change b+1 < cost c x at large
  change (x.fill f).close = .node l m r at same
  cases x with
  | leaf x =>
    cases x with
    | inl => contradiction
    | inr j => exact .inl ⟨_,free j (Nat.zero_lt_of_lt large),same,large⟩
  | node x y z =>
    rw [Term.fill,Term.close,Term.node.injEq] at same
    rw [cost] at large
    rw [← same.1,← same.2.1]
    exact .inr ⟨sub _ (by simp [Term.nodes]) (by omega),sub _ (by simp [Term.nodes]) (by omega)⟩

private def board : ℕ → ℤ → Finset (Pebble β)
  | 0,p => boardOf T (T.start (word_to_config w p)).2 Empty.elim Empty.elim
  | t+1,p => boardOf T (T.step fun e => (row T w t p e).1).2
      (fun j => (row T w t p j.1).2 j.2)
      (fun j => if j.1 = d then distance T d w t (p+move d) j.2 else 0)

private theorem contains (t : ℕ) (p : ℤ) (i : T.Slot) :
    (((T.run w t p).2 i).close,distance T d w t p i) ∈ board T d w t p := by
  cases t <;> exact boardOf_has T _ _ _ i

private theorem shift (t : ℕ) (p : ℤ) :
    Move (board T d w t (p+move d)) (board T d w (t+1) p) := by
  apply boardOf_move
  rintro ⟨e,i⟩
  by_cases same : e = d
  · subst e
    simp only [ite_true,at_dir]
    exact fun _ => contains T d w t (p+move d) i
  · simp [same]

variable [Alphabet α]

def width : ℕ :=
  (Finset.univ.sup fun a => (expressions T (T.start a).2).card) +
    (Finset.univ.sup fun s => (expressions T (T.step s).2).card)

theorem start_width (a : Option α) :
    (expressions T (T.start a).2).card ≤ width T :=
  Nat.le_add_right_of_le (Finset.le_sup
    (f := fun b => (expressions T (T.start b).2).card) (Finset.mem_univ a))

theorem step_width (s : Fin 3 → T.Control) :
    (expressions T (T.step s).2).card ≤ width T :=
  Nat.le_add_left_of_le (Finset.le_sup
    (f := fun d => (expressions T (T.step d).2).card) (Finset.mem_univ s))

private theorem size (t : ℕ) (p : ℤ) : (board T d w t p).card ≤ width T := by
  cases t with
  | zero => exact Finset.card_image_le.trans (start_width T _)
  | succ t => exact Finset.card_image_le.trans (step_width T _)

def budget := 2 * width T

theorem middle_bound (s : Fin 3 → T.Control) (i : T.Slot) :
    middle ((T.step s).2 i) ≤ budget T := by
  have sub (u : Term (Option β ⊕ Fin 3 × T.Slot)) :
      ∀ j ≤ middle u, ∃ y ∈ u.nodes, middle y = j := by
    induction u with
    | leaf x =>
      intro j le
      exact ⟨_,Term.mem_nodes _,(Nat.eq_zero_of_le_zero le).symm⟩
    | node l m r _ ih _ =>
      intro j le
      rcases eq_or_lt_of_le le with rfl|lt
      · exact ⟨_,Term.mem_nodes _,rfl⟩
      obtain ⟨y,mem,h⟩ := ih j (Nat.le_of_lt_succ lt)
      exact ⟨y,by simp [Term.nodes,mem],h⟩
  let u := (T.step s).2 i
  have inc : Finset.range (middle u+1) ⊆ (expressions T (T.step s).2).image middle := by
    intro j hj
    obtain ⟨y,mem,h⟩ := sub u j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact Finset.mem_image.mpr ⟨y,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩,h⟩
  have small := ((Finset.card_le_card inc).trans Finset.card_image_le).trans (step_width T s)
  rw [Finset.card_range] at small
  unfold budget
  unfold u at small
  omega

theorem bound {h t : ℕ} {v : Word β} {p : ℤ} {i : T.Slot}
    (hit : ((T.run w t p).2 i).close = tip h v)
    (fits : v.length ≤ h+1) (long : 2*budget T < v.length) :
    distance T d w t p i ≤ budget T := by
  have tall : budget T ≤ h := by omega
  have path (s : ℕ) (z : ℤ) : Open h v (budget T) (board T d w s z) := by
    induction s generalizing z with
    | zero =>
      refine (empty h v (budget T)).advance tall fits long ?_ ?_
      · rw [Finset.card_empty,budget]
        have := size T d w 0 z
        omega
      · exact boardOf_move T _ _ _ _ (fun j => j.elim)
    | succ s ih =>
      refine (ih (z+move d)).advance tall fits long ?_ (shift T d w s z)
      rw [budget]
      have := size T d w s (z+move d)
      have := size T d w (s+1) z
      omega
  exact Nat.le_of_not_gt fun gt => (path t p).free ⟨_,contains T d w t p i,hit,gt⟩

end Board
end CellularAutomata.UniformLocal.Diagonal
