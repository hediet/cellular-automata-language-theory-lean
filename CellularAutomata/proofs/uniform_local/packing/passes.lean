import CellularAutomata.proofs.uniform_local.packing.roster
import CellularAutomata.proofs.uniform_local.packing.batch

/-!
# Three line runs for all the large jobs of a band

The verification layout is made from the rolling pages. The repair
layout is made from the holes left by the verification latches. Neither
layout takes the sought answer, a hit location or a discard set.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open Rectangle

structure Batch where
  H : ℕ
  jobs : Finset ℕ
  d : ℕ → ℕ

namespace Batch

variable {β : Type} [Alphabet β] (b : Batch) (P : Kit β) (i : Fin 11) (z : Fin 12)

def Fits := ∀ n ∈ b.jobs, b.H ≤ n ∧ n ≤ 2*b.H ∧ b.d n ≤ n

def large := b.jobs.filter fun n => P.cutoff ≤ b.d n

def start (n : ℕ) := n-b.d n

def frame (n : ℕ) := (shape P.a n (b.d n)).slice i

def extract :=
  Script.trunk (Station.bare (blank β)) (b.large P) b.start
    (fun n => Extract.script (b.frame P i n) β P.a) (2*b.H)

def trials (q : ℕ → List (Trial.Probe β)) :=
  Script.trunk (blank β) (b.large P) b.start
    (fun n => Trial.fan (b.frame P i n) (q n) P.a) (2*b.H)

def deadline {α : Type} (p : Script α) := p.size+2*b.H

noncomputable section

def seen (n : ℕ) :=
  let r := b.frame P i n
  let p := b.extract P i
  (Extract.roster r P.T P.D b.H).map
    (Extract.sample r p (2+P.a+2) (b.deadline p) P.T z P.D b.H)

def proposals (n : ℕ) := Trial.proposals (b.frame P i n) (b.seen P i z n)

def test (q : ℕ → List (Trial.Probe β)) (n : ℕ) (ds : Word Bool) (v : Word (Option β)) :=
  let r := b.frame P i n
  let p := b.trials P i q
  let C := P.C (r.lane z)
  Script.reply C.toCellAutomaton p (1+P.a+2) (b.deadline p) (r.query ds v)

def verified (n : ℕ) :=
  let r := b.frame P i n
  (b.seen P i z n).toFinset.filter fun e =>
    e.1.length = r.k ∧ e.2.length = r.L ∧
      b.test P i z (b.proposals P i z) n e.1 (e.2.map some) = some true

def miss (n : ℕ) := book (b.frame P i n).k \ (b.verified P i z n).image Prod.fst

def fixes (n : ℕ) := Trial.masks (β := β) (b.frame P i n) (b.miss P i z n)

def recover (n : ℕ) (ds : Word Bool) :=
  let r := b.frame P i n
  (List.range r.L).map fun j => PrefixStableProof.first_true_or_default fun v =>
    decide (b.test P i z (b.fixes P i z) n ds (r.mask j v) = some true)

def entries (n : ℕ) :=
  b.verified P i z n ∪ (b.miss P i z n).image fun ds => (ds,b.recover P i z n ds)

end

variable {b P} {A : Advice Unit β} {n : ℕ}
    (jobs : b.Fits) (correct : P.Correct A) (job : n ∈ b.large P)

include jobs in
theorem before : ∀ n ∈ b.large P, b.start n ≤ 2*b.H :=
  fun n h => (Nat.sub_le ..).trans (jobs n (Finset.mem_filter.mp h).1).2.1

theorem extract_depth : (b.extract P i).depth ≤ 2+P.a+2 :=
  Script.tracks _ (fun _ _ => Extract.depth ..) _

theorem trial_depth (q : ℕ → List (Trial.Probe β)) : (b.trials P i q).depth ≤ 1+P.a+2 :=
  Script.tracks _ (fun _ _ => Trial.depth ..) _

include jobs correct job

theorem sized : (shape P.a n (b.d n)).Sized P.T P.D b.H := by
  obtain ⟨mem,big⟩ := Finset.mem_filter.mp job
  obtain ⟨lo,hi,le⟩ := jobs _ mem
  exact correct.sizes _ _ _ lo hi big le

theorem valid : (b.frame P i n).Valid := ((sized jobs correct job).ready i).valid

theorem seen_set :
    (b.seen P i z n).toFinset =
      (b.frame P i n).pool P.T P.D b.H (epoch (b.frame P i n).L) z := by
  have ok := valid i jobs correct job
  rw [seen,List.toFinset_map,Extract.roster_set _ _ _ ok]
  refine Extract.reports (a := P.a) z ok (clocks_eq _ (l := level P.a (b.d n)) rfl)
    ?_ (extract_depth i) ?_ _ _
  · exact fun w h => (Script.requests _ (before jobs) w).mpr ⟨n,job,h⟩
  exact Nat.add_le_add_left (jobs _ (Finset.mem_filter.mp job).1).2.1 _

theorem tested {q : ℕ → List (Trial.Probe β)}
    (good : ∀ e ∈ q n, Trial.Good (b.frame P i n) e)
    {ds : Word Bool} {v : Word (Option β)} (mem : (ds,v) ∈ q n) :
    let r := b.frame P i n
    b.test P i z q n ds v = some ((P.C (r.lane z)).accepts (r.query ds v)) := by
  refine Trial.read P.C z (a := P.a) (valid i jobs correct job) good ?_
    (trial_depth i q) ?_ mem
  · exact fun w h => (Script.requests _ (before jobs) w).mpr ⟨n,job,h⟩
  exact Nat.add_le_add_left (jobs _ (Finset.mem_filter.mp job).1).2.1 _

theorem verified_eq :
    let r := b.frame P i n
    b.verified P i z n = r.checked P.T P.D b.H (epoch r.L) z P.C := by
  dsimp only
  rw [verified,checked,← seen_set i z jobs correct job]
  apply Finset.filter_congr
  intro e he
  refine and_congr_right fun bits => and_congr_right fun len => ?_
  have set := Trial.proposals_set (b.frame P i n) (b.seen P i z n)
  have hit : (e.1,e.2.map some) ∈ b.proposals P i z n := by
    rw [proposals,← List.mem_toFinset,set]
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,bits,len⟩,rfl⟩
  have read := tested i z jobs correct job (q := b.proposals P i z) (by
    intro u h
    rw [proposals,← List.mem_toFinset,set] at h
    exact Trial.checks_good _ _ h) hit
  dsimp only at read
  rw [read,Option.some.injEq]

theorem miss_eq :
    let r := b.frame P i n
    b.miss P i z n = r.holes P.T P.D b.H (epoch r.L) z P.C := by
  dsimp only
  rw [miss,holes,verified_eq i z jobs correct job]

omit jobs correct job in
theorem subset : b.miss P i z n ⊆ book (b.frame P i n).k := Finset.sdiff_subset

theorem recover_eq (ds : Word Bool) (mem : ds ∈ b.miss P i z n) :
    b.recover P i z n ds = (b.frame P i n).repair z ds P.C := by
  unfold recover repair
  apply List.map_congr_left
  intro j hj
  apply congrArg PrefixStableProof.first_true_or_default
  funext v
  have set := Trial.masks_set (β := β) _ (subset (b := b) (P := P) (n := n) i z)
  have hit : (ds,(b.frame P i n).mask j v) ∈ b.fixes P i z n := by
    rw [fixes,← List.mem_toFinset,set]
    exact Finset.mem_image.mpr ⟨(ds,j,v),Finset.mem_product.mpr ⟨mem,Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (List.mem_range.mp hj),Finset.mem_univ _⟩⟩,rfl⟩
  have read := tested i z jobs correct job (q := b.fixes P i z) (by
    intro u h
    rw [fixes,← List.mem_toFinset,set] at h
    exact Trial.repairs_good (subset i z) _ h) hit
  dsimp only at read
  simp [read]

theorem entries_eq :
    let r := b.frame P i n
    b.entries P i z n = r.collect P.T P.D b.H (epoch r.L) z P.C := by
  dsimp only
  rw [entries,collect,verified_eq i z jobs correct job,← miss_eq i z jobs correct job]
  congr 1
  apply Finset.image_congr
  exact fun ds mem => Prod.ext rfl (recover_eq i z jobs correct job ds mem)

theorem exact (ds : Word Bool) (v : Word β) :
    (ds,v) ∈ b.entries P i z n ↔
      ds.length = (b.frame P i n).k ∧ v = expected A (b.frame P i n) z ds := by
  rw [entries_eq i z jobs correct job]
  exact correct.packets _ (valid i jobs correct job) _ _ _ _ _

end Batch
end CellularAutomata.UniformLocal.Pace.Packing
