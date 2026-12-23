import CellularAutomata.proofs.uniform_local.packing.fan
import CellularAutomata.proofs.uniform_local.packing.outputs

/-!
# Sharing the unmarked trunk across deadlines

At attachment `j` the main track has processed exactly `j` letters.
Every job there takes a private copy, even if several jobs attach
at zero. Inside a job the depth bound is independent of its size.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Script

variable {α : Type}

def call (w : Word α) : Script α := seq (write w) probe

@[simp] theorem call_visit (w x : Word α) : (call w).visit x = (x ++ w,[x ++ w]) := by
  simp [call,visit]

@[simp] theorem call_size (w : Word α) : (call w).size = w.length+1 := rfl
@[simp] theorem call_depth (w : Word α) : (call w).depth = 0 := rfl

variable (a : α) (J : Finset ℕ) (p : ℕ → ℕ) (f : ℕ → Script α)

def jobs (j : ℕ) := (J.filter fun i => p i = j).sort (· ≥ ·)

def trunk : ℕ → Script α
  | 0 => each (jobs J p 0) f
  | n+1 => seq (seq (trunk n) (write [a])) (each (jobs J p (n+1)) f)

private theorem ordered (n : ℕ) :
    (trunk a J p f n).visit [] =
      (List.replicate n a,(List.range (n+1)).flatMap fun j =>
        (jobs J p j).flatMap fun i => ((f i).visit (List.replicate j a)).2) := by
  induction n with
  | zero => simp [trunk,visit_each]
  | succ n ih =>
    rw [trunk,List.range_succ]
    simp only [visit,ih,visit_each,List.flatMap_append,List.flatMap_singleton,
      List.replicate_add,List.replicate_one,List.append_nil]

variable {J p f} {n : ℕ}

theorem requests (le : ∀ i ∈ J, p i ≤ n) (w : Word α) :
    w ∈ ((trunk a J p f n).visit []).2 ↔
      ∃ i ∈ J, w ∈ ((f i).visit (List.replicate (p i) a)).2 := by
  rw [ordered]
  simp only [List.mem_flatMap,jobs,Finset.mem_sort,Finset.mem_filter,List.mem_range]
  constructor
  · rintro ⟨j,_,i,⟨mem,rfl⟩,found⟩
    exact ⟨i,mem,found⟩
  rintro ⟨i,mem,found⟩
  exact ⟨_,Nat.lt_succ_of_le (le _ mem),i,⟨mem,rfl⟩,found⟩

theorem tracks {m : ℕ} (fits : ∀ i ∈ J, (f i).depth ≤ m) (n : ℕ) :
    (trunk a J p f n).depth ≤ m+1 := by
  have step (j) : (each (jobs J p j) f).depth ≤ m+1 := by
    apply depth_each
    intro i hi
    simp only [jobs,Finset.mem_sort,Finset.mem_filter] at hi
    exact fits i hi.1
  induction n with
  | zero => exact step 0
  | succ n ih => exact max_le (max_le ih (Nat.zero_le _)) (step _)

theorem space (le : ∀ i ∈ J, p i ≤ n) :
    (trunk a J p f n).size = n + ∑ i ∈ J, ((f i).size+1) := by
  let load (j : ℕ) := ∑ i ∈ J with p i = j, ((f i).size+1)
  have step (j) : (each (jobs J p j) f).size = load j := by
    rw [size_each,jobs,← List.sum_toFinset _ (Finset.sort_nodup ..),Finset.sort_toFinset]
  have sum (m : ℕ) : (trunk a J p f m).size = m + ∑ j ∈ Finset.range (m+1), load j := by
    induction m with
    | zero => simp [trunk,step]
    | succ m ih =>
      rw [trunk,size,size,ih,size,List.length_singleton,step,Finset.sum_range_succ _ (m+1)]
      omega
  rw [sum]
  exact congrArg (n + ·) (Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (le i hi))) _)

end CellularAutomata.UniformLocal.Pace.Packing.Script
