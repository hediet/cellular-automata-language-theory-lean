import CellularAutomata.proofs.advice_theory.chunks.flat

/-!
# The attachment points advance on finitely many tracks

Use one trunk for each possible parent, not one trunk for all deadlines.
An installation takes every valid new entry strictly beyond the old
base. Even an entry copied from the lower tier satisfies this inequality.
Thus the jobs can run in deadline order, with no sort or inverse sort.
-/

namespace CellularAutomata.Advice

namespace Unary.Edges

variable {I β : Type} (e : Edges I β)

def Forward :=
  ∀ m n, 0 < m → m ≤ n → e.parent m = e.parent n →
    (e.stem m).length ≤ (e.stem n).length

end Unary.Edges

namespace Tiers

open Unary

variable {β : Type} [DecidableEq β] {y : ℕ → Word β} {c K j r : ℕ}
    {w : ℕ → ℕ × ℕ}

theorem held_mono (len : ∀ n, (y n).length = n) (lo : 1 ≤ r) (hi : r ≤ j) :
    Monotone fun t => (held y c (ledger y c t j) r).length := by
  apply monotone_nat_of_le_succ
  intro t
  rw [held_length len lo hi,held_length len lo hi,ledger,update,
    ite_eq_right (show j ≠ 0 by omega)]
  split
  next install =>
    have past : (if r = j then t+1 else (ledger y c t (j-1)).time r) ≤ t+1 := by
      split
      · exact le_rfl
      exact ((consistent y c t (j-1)).dates r lo (by omega)).2.trans (Nat.le_succ t)
    refine (Nat.sub_le ..).trans (install.2.le.trans ?_)
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right past _)) _
  exact le_rfl

theorem forward (len : ∀ n, (y n).length = n) (wins : ∀ n, 0 < n → Wins y c K n (w n)) :
    (edges y c K w).Forward := by
  intro m n pos le same
  let i := atWin K w m
  have low : 1 ≤ i.2.val := by
    have x := wins m pos
    simp only [i,atWin,index]
    have := x.index; have := x.bound; omega
  have high : i.2.val ≤ i.1.val := min_le_min (wins m pos).index.2 le_rfl
  rw [Edges.stem,Edges.stem,← same]
  change ((edges y c K w).archive (m-1) i).length ≤ ((edges y c K w).archive (n-1) i).length
  rw [aligned wins _ i low high,aligned wins _ i low high]
  exact held_mono len low high (Nat.sub_le_sub_right le 1)

end Tiers

namespace Unary.Edges

variable {I β Q : Type} [Alphabet I] (e : Edges I β)

def front : ℕ → I → ℕ
  | 0,_ => 0
  | t+1,i => if e.parent (t+1) = i then (e.stem (t+1)).length else front t i

def advanceBy (n : ℕ) :=
  (e.stem n).length - e.front (n-1) (e.parent n)

def wait (t : ℕ) (i : I) := t - e.front t i

def span (n : ℕ) := e.wait (n-1) (e.parent n) + 1

variable {e} (ok : e.Valid) (order : e.Forward)

private theorem recent (e : Edges I β) (t : ℕ) (i : I) :
    e.front t i = 0 ∨ ∃ m, 0 < m ∧ m ≤ t ∧ e.parent m = i ∧
      e.front t i = (e.stem m).length := by
  induction t with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [front]
    split
    next here => exact .inr ⟨_,Nat.succ_pos t,le_rfl,here,rfl⟩
    rcases ih with h|⟨m,pos,le,same,atM⟩
    · exact .inl h
    exact .inr ⟨m,pos,le.trans (Nat.le_succ t),same,atM⟩

include order in
theorem arrive (t : ℕ) :
    e.front t (e.parent (t+1)) + e.advanceBy (t+1) = (e.stem (t+1)).length := by
  rw [advanceBy,Nat.add_sub_cancel]
  apply Nat.add_sub_of_le
  rcases recent e t (e.parent (t+1)) with z|⟨m,hm,le,same,h⟩
  · rw [z]; omega
  rw [h]
  exact order m _ hm (by omega) same

include ok in
private theorem before (t : ℕ) (i : I) : e.front t i ≤ t := by
  rcases recent e t i with z|⟨m,hm,le,_,h⟩
  · omega
  have x := ok.length m hm
  rw [answer,List.length_append] at x
  omega

include ok order in
theorem span_eq (t : ℕ) : e.span (t+1) = e.lengths (t+1) + e.advanceBy (t+1) := by
  have h := arrive order t
  have := before ok t (e.parent (t+1))
  have l := ok.length (t+1) (Nat.succ_pos t)
  rw [answer,List.length_append] at l
  simp only [span,wait,lengths,Nat.add_sub_cancel]
  omega

include order in
theorem progress (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), e.advanceBy n = ∑ i, e.front N i := by
  induction N with
  | zero => simp [advanceBy,front,stem,archive]
  | succ N ih =>
    have update (i : I) : e.front (N+1) i =
        e.front N i + if e.parent (N+1) = i then e.advanceBy (N+1) else 0 := by
      rw [front]
      split
      next same => rw [← same,arrive order]
      simp
    simp only [Finset.sum_range_succ _ (N+1),ih,update,Finset.sum_add_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]

include ok order in
theorem advances (N : ℕ) : ∑ n ∈ Finset.range (N+1), e.advanceBy n ≤ Fintype.card I * N := by
  rw [progress order]
  apply le_trans (b := ∑ _i : I, N) (Finset.sum_le_sum fun i _ => before ok N i)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

include ok in
private theorem wait_succ (t : ℕ) (i : I) :
    e.wait (t+1) i =
      if e.parent (t+1) = i then e.lengths (t+1) else e.wait t i + 1 := by
  have len := ok.length (t+1) (Nat.succ_pos t)
  rw [answer,List.length_append] at len
  have := before ok t i
  rw [wait,wait,front,lengths]
  split <;> omega

structure Front (e : Edges I β) (v : ℕ → ℕ → Q) : Prop extends Clock v where
  lane : Local v (fun t _ => e.parent (t+1))
  size : Local v (fun t => Unary.segment (e.lengths (t+1)))
  reach : Local v (fun t => Unary.segment (e.span (t+1)))

include ok in
theorem Agenda.fronts [Alphabet Q] {v : ℕ → ℕ → Q} (a : Agenda e v) :
    ∃ (S : Type) (_ : Alphabet S) (u : ℕ → ℕ → S), Front e u := by
  let row (t p : ℕ) := (v t p,fun i => Unary.segment (e.wait t i) p)
  have input := From.input (fun _ => 0) row
  have left : Local row v := input.map Prod.fst
  have lane : Local row (fun t _ => e.parent (t+1)) :=
    (Local.trans left a.header).map Prod.fst
  have size : Local row (fun t => Unary.segment (e.lengths (t+1))) :=
    (Local.trans left a.counters).map Prod.fst
  have up (i) : Local row (fun t => Unary.segment (e.wait t i+1)) :=
    From.increase (n := fun t => e.wait t i) (input.map fun z => z.2 i) 1
  refine ⟨_,inferInstance,row,⟨⟨a.start.pair (From.pi fun _ => Built.fixed 0),
    (Local.trans left a.tick).pair (From.pi fun i => ?_)⟩,lane,size,?_⟩⟩
  · refine (lane.combine (size.pair (up i)) fun j z => if j = i then z.1 else z.2).congr ?_
    intro t p
    rw [wait_succ ok]; split <;> rfl
  exact From.select (f := fun i t => Unary.segment (e.wait t i+1)) up lane

end Unary.Edges
end CellularAutomata.Advice
