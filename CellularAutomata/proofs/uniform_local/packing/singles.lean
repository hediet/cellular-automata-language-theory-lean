import CellularAutomata.proofs.uniform_local.packing.passes

/-!
# The direct run and the assembled batch

Small requests probe the entire suffix. For the other requests branch
only inside the short region reserved for the gates. A direct latch
which has not been set is distinguishable from every output letter.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Batch

open Script Rectangle

variable {β : Type} [Alphabet β] (b : Batch) (P : Kit β)

def tail (n : ℕ) :=
  let r := shape P.a n (b.d n)
  if P.cutoff ≤ b.d n then r.L+r.k else b.d n

def probes (n : ℕ) :=
  let h := b.tail P n
  seq (write (List.replicate (b.d n-h) false))
    (each (List.range h) fun i => call (List.replicate i false ++ List.replicate (h-i) true))

def singles := Script.trunk false b.jobs b.start (b.probes P) (2*b.H)

theorem singles_depth : (b.singles P).depth ≤ 2 := by
  refine Script.tracks _ (m := 1) (fun n _ => max_le (Nat.zero_le _) ?_) _
  exact depth_each (d := 0) fun _ _ => le_rfl

def direct (n p : ℕ) :=
  Script.reply P.spot (b.singles P) 2 (b.deadline (b.singles P))
    (List.replicate p false ++ List.replicate (n-p) true)

noncomputable def read (n p : ℕ) :=
  let r := shape P.a n (b.d n)
  let i := Kit.containing r p
  if P.cutoff ≤ b.d n ∧ p < r.stem then
    some (Kit.unpack (r.slice i) p fun z => Kit.pick (b.entries P i z n))
  else b.direct P n p

noncomputable def word (n : ℕ) := (List.range' (b.start n) (b.d n)).map (b.read P n)

variable {b P} {A : Advice Unit β} {n p : ℕ}
    (jobs : b.Fits) (correct : P.Correct A) (job : n ∈ b.jobs)

include jobs in
theorem starts : ∀ n ∈ b.jobs, b.start n ≤ 2*b.H :=
  fun n h => (Nat.sub_le ..).trans (jobs n h).2.1

include jobs correct job

theorem tail_le : b.tail P n ≤ b.d n := by
  rw [tail]
  dsimp only
  split
  next big =>
    have ok := valid 0 jobs correct (Finset.mem_filter.mpr ⟨job,big⟩)
    change (b.frame P 0 n).L+(b.frame P 0 n).k ≤ (b.frame P 0 n).d
    have := ok.tail
    omega
  exact le_rfl

theorem direct_eq (low : n-b.tail P n ≤ p) (high : p < n) :
    b.direct P n p = some (P.direct n p) := by
  obtain ⟨_,hi,le⟩ := jobs _ job
  have short := tail_le jobs correct job
  let h := b.tail P n
  let w := List.replicate p false ++ List.replicate (n-p) true
  have len : w.length = n := by simp [w];omega
  have mem : w ∈ ((b.singles P).visit []).2 := by
    rw [singles,Script.requests _ (starts jobs)]
    refine ⟨n,job,?_⟩
    simp only [probes,Script.visit,visit_each,List.nil_append]
    refine List.mem_flatMap.mpr ⟨p-(n-h),List.mem_range.mpr (by unfold h;omega),?_⟩
    rw [call_visit,List.mem_singleton]
    unfold start w h
    rw [← List.replicate_add,← List.append_assoc,← List.replicate_add,
      show n-b.d n+(b.d n-b.tail P n)+(p-(n-b.tail P n)) = p by omega,
      show b.tail P n-(p-(n-b.tail P n)) = n-p by omega]
  have read := reply_eq P.spot _ (singles_depth b P) mem (by omega)
    (t := b.deadline (b.singles P)) (by unfold deadline;omega)
  rw [len] at read
  exact read

theorem read_eq (low : b.start n ≤ p) (high : p < n) :
    b.read P n p = some (P.read b.H n (b.d n) p) := by
  simp only [read,Kit.read]
  split
  next use =>
    have big : n ∈ b.large P := Finset.mem_filter.mpr ⟨job,use.1⟩
    have saved (i : Fin 11) (z : Fin 12) := entries_eq i z jobs correct big
    simp only [saved,Kit.lookup,frame]
    rfl
  next skip =>
    refine direct_eq jobs correct job ?_ high
    rw [tail]
    dsimp only
    split
    next h => exact le_of_not_gt fun lt => skip ⟨h,lt⟩
    exact low

theorem word_eq :
    b.word P n = ((answer A n).drop (b.start n)).map some := by
  obtain ⟨lo,hi,le⟩ := jobs _ job
  rw [start,← correct.suffix lo hi le,word,Kit.suffix,List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hp
  refine read_eq jobs correct job ?_ ?_ <;> unfold start at * <;> omega

theorem probes_size :
    (b.probes P n).size ≤ 3*b.d n+b.tail P n*b.tail P n := by
  have short := tail_le jobs correct job
  let h := b.tail P n
  have bound := Script.bounded (l := List.range h)
    (f := fun i => call (List.replicate i false ++ List.replicate (h-i) true))
    (h+2) (by intro i hi; have := List.mem_range.mp hi;simp;omega)
  rw [List.length_range,Nat.mul_add] at bound
  rw [probes,Script.size,Script.size,List.length_replicate]
  unfold h at bound
  omega

end CellularAutomata.UniformLocal.Pace.Packing.Batch
