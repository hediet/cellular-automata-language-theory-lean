import CellularAutomata.proofs.uniform_local.packing.layout
import CellularAutomata.proofs.uniform_local.packing.suffix

/-!
# A single suffix reader for all bands

The bound includes the short direct probes, upper address fans,
prefix stations and all the *actual* verification and repair columns.
No restriction on clustering of the holes within a band is needed.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Kit

open Rectangle

variable {β : Type} [Alphabet β] (P : Kit β)

def fixed (n d : ℕ) :=
  let r := shape P.a n d
  if P.cutoff ≤ d then (r.L+r.k)*(r.L+r.k) + 11*r.layout P.a else d*d

def checks (H n d : ℕ) (i : Fin 11) :=
  let r := shape P.a n d
  if P.cutoff ≤ d then
    ∑ z : Fin 12, (r.slice i).expense P.T P.D H (epoch r.L) z P.C
  else 0

def price (H n d : ℕ) := P.fixed n d + ∑ i, P.checks H n d i

def Linear (B : ℕ) :=
  ∀ H, 0 < H → ∀ (J : Finset ℕ) (d : ℕ → ℕ),
    (∀ n ∈ J, H ≤ n ∧ n ≤ 2*H ∧ d n ≤ n) →
    ∑ n ∈ J, P.price H n (d n) ≤ B*(2*H+∑ n ∈ J, d n)

variable {P} {K H : ℕ} {A : Advice Unit β} (h : P.Correct A)

include h in
private theorem fixed_le {n d : ℕ} (lo : H ≤ n) (hi : n ≤ 2*H) (le : d ≤ n) :
    P.fixed n d ≤ (P.cutoff+1+11*(24+3*P.a))*d := by
  rw [fixed]
  dsimp only
  split
  next large =>
    obtain ⟨tail,branches⟩ := layout_bound (h.sizes H n d lo hi large le)
    rw [Nat.add_mul (P.cutoff+1),Nat.succ_mul P.cutoff,Nat.mul_assoc 11]
    omega
  next small => exact Nat.mul_le_mul_right _ (by omega)

include h in
theorem linear (bill : Budget P.T P.D P.C K) :
    P.Linear (P.cutoff+1+11*(24+3*P.a)+11*K) := by
  intro H pos J d jobs
  let s := J.filter fun n => P.cutoff ≤ d n
  let cost := 2*H+∑ n ∈ J, d n
  have sub : 2*H+∑ n ∈ s, d n ≤ cost := Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset (Finset.filter_subset ..)) _
  have each (i : Fin 11) : ∑ n ∈ J, P.checks H n (d n) i ≤ K*cost := by
    let r (n : ℕ) := shape P.a n (d n)
    simp only [checks,← Finset.sum_filter]
    refine (bill H pos s (fun n => (r n).slice i) (fun n => epoch (r n).L) ?_).trans
      (Nat.mul_le_mul_left K sub)
    intro n hn
    obtain ⟨mem,big⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hi,le⟩ := jobs n mem
    exact ⟨rfl,(h.sizes H n (d n) lo hi big le).ready i⟩
  simp only [price,Finset.sum_add_distrib]
  rw [Nat.add_mul _ (11*K)]
  apply Nat.add_le_add
  · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨lo,hi,le⟩ := jobs n hn
    exact fixed_le h lo hi le
  rw [Finset.sum_comm,Nat.mul_assoc]
  exact (Finset.sum_le_sum (fun i _ => each i)).trans (by simp [cost])

theorem batch (h : A.IsUniformlyLocallySimulatable) :
    ∃ (P : Kit β) (B : ℕ), P.Linear B ∧
      ∀ H n d, H ≤ n → n ≤ 2*H → d ≤ n → P.suffix H n d = (answer A n).drop (n-d) := by
  obtain ⟨P,K,ok,cost⟩ := exists_correct A h
  exact ⟨P,_,linear ok cost,fun _ _ _ => ok.suffix⟩

end CellularAutomata.UniformLocal.Pace.Packing.Kit
