import CellularAutomata.proofs.advice_theory.chunks.frontier
import CellularAutomata.proofs.advice_theory.chunks.meters

/-!
# Printing the forward schedule

Each record gives a trunk, the number of blank columns to run on
that trunk since its last use, and the suffix length. There is no
absolute date in the records, even on a rarely selected trunk.
-/

namespace CellularAutomata.Advice.Unary

def series (b : ℕ) := List.range (4*b-1)

variable {I β Q : Type} [Alphabet Q] {v : ℕ → ℕ → Q}

namespace Clock

theorem items [Alphabet I] {u : ℕ → I} (clk : Clock v) (read : Local v (fun t _ => u t)) :
    Items series u := by
  have one : Local v (fun _ => segment 1) := by
    simpa [segment] using (From.increase (s := fun _ => 0) (v := v)
      (n := fun _ => 0) ((From.const false).congr fun _ _ => by simp [segment]) 1)
  have eq (k) : gather (fun _ => 1) (fun t _ => u t) k = (List.range k).map u := by
    induction k with
    | zero => rfl
    | succ k ih => simp [gather,ih,List.range_succ]
  exact (clk.dump (d := fun _ => 1) (letters := fun t _ => u t) one read
    1 (fun _ => by simp)).congr fun b => eq _

theorem meter {d : ℕ → ℕ} (clk : Clock v) (read : Local v (fun t => segment (d (t+1))))
    (C : ℕ) (bound : ∀ N, ∑ i ∈ Finset.range (N+1), d i ≤ C*N) :
    Meter series (fun t => d (t+1)) := by
  let data (t p) := if segment (d (t+1)) p then some () else none
  have entry (t) : (List.range (d (t+1)+1)).map (data t) =
      enclose (List.replicate (d (t+1)) ()) := by
    rw [List.range_succ,List.map_append]
    have eq := List.map_congr_left (l := List.range (d (t+1))) (f := data t)
      (g := fun _ => some ()) (fun p hp => by simp [data,segment,List.mem_range.mp hp])
    rw [eq]
    simp [List.map_const',enclose,data,segment]
  have eq (k) : gather (fun n => d n+1) data k =
      (List.range k).flatMap fun t => enclose (List.replicate (d (t+1)) ()) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [gather,ih,entry,List.range_succ,List.flatMap_append,List.flatMap_singleton]
  refine (clk.dump (d := fun n => d n+1) (letters := data)
    (read.increase 1) (read.map fun f => if f then some () else none) (C+1) ?_).congr
    fun b => eq _
  intro n
  have := bound n
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
    Nat.mul_one,Nat.succ_mul,Nat.mul_succ]
  omega

end Clock

namespace Edges

variable [Alphabet I] {e : Edges I β}

structure Ledger (e : Edges I β) : Prop where
  valid : e.Valid
  forward : e.Forward
  parent : Items series (fun t => e.parent (t+1))
  offsets : Meter series (fun t => e.advanceBy (t+1))
  sizes : Meter series (fun t => e.lengths (t+1))

theorem Agenda.ledger (a : Agenda e v) (ok : e.Valid) (order : e.Forward)
    (C : ℕ) (cost : ∀ N, ∑ n ∈ Finset.range (N+1), e.lengths n ≤ C*N) :
    e.Ledger := by
  obtain ⟨S,_,u,h⟩ := a.fronts ok
  have sizes := h.toClock.meter h.size C cost
  have total (N) : ∑ n ∈ Finset.range (N+1), (e.lengths n + e.advanceBy n) ≤
      (C+Fintype.card I)*N := by
    rw [Finset.sum_add_distrib,Nat.add_mul]
    exact Nat.add_le_add (cost N) (advances ok order N)
  have whole := h.toClock.meter (d := fun n => e.lengths n + e.advanceBy n)
    (h.reach.congr fun t _ => by rw [span_eq ok order]) _ total
  refine ⟨ok,order,h.toClock.items h.lane,?_,sizes⟩
  simpa using whole.sub sizes

end Edges

theorem for_ledger [Alphabet β] {A : Advice Unit β} (h : A.IsUniformlyLocallySimulatable) :
    ∃ (I : Type) (_ : Alphabet I) (e : Edges I β), e.Ledger ∧
      (∀ t, e.answer (t+1) = Tiers.answers A (t+1)) ∧ (A.IsChunked ↔ Flat A e.lengths) := by
  obtain ⟨c,K,w,d⟩ := Tiers.of_uniform h
  obtain ⟨_,_,_,a⟩ := d.agenda
  obtain ⟨ok,width,correct,total⟩ := d.plan
  let e := Tiers.edges (Tiers.answers A) c K w
  have empty : e.label 0 = [] := by simp [e,Tiers.edges,Tiers.answers]
  have cost (N : ℕ) : ∑ i ∈ Finset.range (N+1), e.lengths i ≤ Tiers.rate c K*(K*K)*N := by
    rw [Nat.mul_assoc,Nat.mul_comm (K*K)]
    exact total N
  refine ⟨_,inferInstance,e,a.ledger ok (Tiers.forward (by simp [Tiers.answers]) d.wins) _ cost,
    fun t => correct _ (by omega),?_⟩
  exact (a.criterion ok empty correct (by unfold Tiers.rate; positivity) width cost).2

end CellularAutomata.Advice.Unary
