import CellularAutomata.proofs.advice_theory.chunks.tiers
import CellularAutomata.proofs.advice_theory.chunks.reservations

/-!
# Compiling the tier ledger to a finite register plan

Only the successful old slot, installation flags, suffixes and offsets
of new caps are used by the playback algorithm. The archived words
are a semantic invariant, not part of its input.
-/

namespace CellularAutomata.Advice.Tiers

open Unary

variable {β : Type} [DecidableEq β] (y : ℕ → Word β) (c K : ℕ) (w : ℕ → ℕ × ℕ)

abbrev Cell (K : ℕ) := Fin (K+1) × Fin (K+1)

def index (K : ℕ) (j : ℕ) : Fin (K+1) := ⟨min j K,by omega⟩

def atWin (n : ℕ) : Cell K := (index K (w n).1,index K (w n).2)

def offset (n j : ℕ) :=
  cap c (before y c n (j-1)).base n - (attachment y c w n).length

def record (n : ℕ) (i : Cell K) : Cell K ⊕ ℕ :=
  let j := i.1.val
  if 0 < n ∧ Install y c (before y c n) n j then
    if i.2.val = j then .inr (offset y c w n j)
    else .inl (index K (j-1),i.2)
  else .inl i

def edges : Edges (Cell K) β where
  parent := atWin K w
  label n := (y n).drop (attachment y c w n).length
  save := record y c K w

variable {y c K w} {n j : ℕ}

theorem label_size (len : ∀ t, (y t).length = t) (n : ℕ) :
    ((edges y c K w).label n).length = charge y c w n := by
  simp [edges,charge,len]

private theorem fresh_room (f : Fresh y c n j) :
    cap c (before y c n (j-1)).base n ≤ n := by
  have pos := f.1
  have hi := (base_order y c (n-1) (Nat.zero_le (j-1))).trans (zero y c (n-1)).le
  exact (Nat.sub_le ..).trans (hi.trans (by omega))

private theorem prefix_cap (win : Wins y c K n (w n)) (f : Fresh y c n j) :
    attachment y c w n ++ ((edges y c K w).label n).take (offset y c w n j) =
      (y n).take (cap c (before y c n (j-1)).base n) := by
  let u := attachment y c w n
  let d := cap c (before y c n (j-1)).base n
  have eq : u = (y n).take u.length := List.prefix_iff_eq_take.mp win.prefixOf
  have lt : u.length < d := new_edge win f
  change u ++ ((y n).drop u.length).take (d-u.length) = (y n).take d
  rw [List.take_drop,Nat.add_sub_of_le lt.le]
  conv => lhs; arg 1; rw [eq]
  conv => lhs; arg 1; rw [← min_eq_left lt.le,← List.take_take]
  exact List.take_append_drop ..

def Aligned (e : Edges (Cell K) β) (y : ℕ → Word β) (c t : ℕ) :=
  ∀ i : Cell K, 1 ≤ i.2.val → i.2.val ≤ i.1.val →
    e.archive t i = held y c (ledger y c t i.1.val) i.2.val

private theorem parent (ok : Aligned (edges y c K w) y c (n-1)) (win : Wins y c K n (w n)) :
    (edges y c K w).stem n = attachment y c w n := by
  have le := win.bound
  have ⟨lo,hi⟩ := win.index
  apply (ok (atWin K w n) (by simp [atWin,index]; omega) (by simp [atWin,index]; omega)).trans
  simp only [atWin,index,min_eq_left le,min_eq_left (hi.trans le),attachment,before]

theorem aligned (wins : ∀ n, 0 < n → Wins y c K n (w n)) (t : ℕ) :
    Aligned (edges y c K w) y c t := by
  induction t with
  | zero =>
    intro i lo hi
    simp [Edges.archive,held,ledger,cap,show i.1.val ≠ 0 by omega]
  | succ t ih =>
    intro i lo hi
    have par := parent (n := t+1) ih (wins _ (by omega))
    change (edges y c K w).archive t ((edges y c K w).parent (t+1)) = _ at par
    rw [Edges.archive,ledger,update,ite_eq_right (show i.1.val ≠ 0 by omega)]
    rw [show (edges y c K w).save = record y c K w by rfl,record]
    dsimp only
    by_cases install : Install y c (ledger y c t) (t+1) i.1.val
    · simp only [before,Nat.add_sub_cancel,Nat.zero_lt_succ,true_and,ite_eq_left install]
      by_cases same : i.2.val = i.1.val
      · rw [ite_eq_left same]
        simp only [par,held,ite_eq_left same]
        exact prefix_cap (wins _ (by omega)) ⟨by omega,install⟩
      have le : i.1.val-1 ≤ K := by omega
      have old := ih (index K (i.1.val-1),i.2) lo (by simp [index]; omega)
      simpa only [ite_eq_right same,held,index,min_eq_left le] using old
    simp only [before,Nat.add_sub_cancel,Nat.zero_lt_succ,true_and,ite_eq_right install]
    exact ih i lo hi

theorem correct (wins : ∀ n, 0 < n → Wins y c K n (w n)) (n : ℕ) (pos : 0 < n) :
    (edges y c K w).answer n = y n := by
  have win := wins n pos
  rw [Edges.answer,parent (aligned wins _) win]
  have eq : attachment y c w n = (y n).take (attachment y c w n).length :=
    List.prefix_iff_eq_take.mp win.prefixOf
  conv => lhs; arg 1; rw [eq]
  exact List.take_append_drop ..

theorem valid (len : ∀ t, (y t).length = t) (wins : ∀ n, 0 < n → Wins y c K n (w n)) :
    (edges y c K w).Valid := by
  refine ⟨fun n pos => by rw [correct wins n pos,len],
    fun n pos => by rw [label_size len]; exact (edge_size len (wins n pos)).1,?_⟩
  intro n pos i l eq
  rw [label_size len]
  change record y c K w n i = _ at eq
  rw [record] at eq
  dsimp only at eq
  split at eq
  next inst =>
    split at eq
    · obtain rfl := Sum.inr.inj eq
      have f : Fresh y c n i.1.val := inst
      have := new_edge (wins _ pos) f
      have := fresh_room f
      unfold offset charge
      omega
    contradiction
  contradiction

theorem lanes (len : ∀ t, (y t).length = t) (wins : ∀ n, 0 < n → Wins y c K n (w n)) :
    (edges y c K w).Width (rate c K) (K*K) := by
  intro p s live
  exact width len wins p s (fun n hn => by rw [← label_size (K := K) len]; exact live n hn)

/-- The timestamp walks used to prepare the edge records have a
linear budget even when they include *unsuccessful* attempts. -/
theorem walk_cost (y : ℕ → Word β) (c j N : ℕ) (s : Finset ℕ)
    (tried : ∀ n ∈ s, n ≤ N ∧ Attempt y c n j) :
    ∑ n ∈ s, age y c j n ≤ (c+1)^j*(N*j) := by
  let pay := fun n => if n ∈ s then age y c j n else 0
  have small (n) : pay n ≤ n := by unfold pay age; split <;> omega
  have cover (p) (v : Finset ℕ) (live : ∀ n ∈ v, p ≤ n ∧ (c+1)^j*(n-p) < pay n) :
      v.card ≤ j := by
    refine attempt_width (y := y) (c := c) (p := p) _ (fun n hn => ?_)
    obtain ⟨pn,lt⟩ := live n hn
    unfold pay at lt
    split at lt
    next yes => exact ⟨(tried _ yes).2,pn,lt⟩
    omega
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (c+1)^j ≠ 0)
  have eqS : (Finset.range (N+1)).filter (· ∈ s) = s := by
    ext n; simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hn => ⟨Nat.lt_succ_of_le (tried _ hn).1,hn⟩⟩
  rw [eq] at cover ⊢
  simpa only [pay,← Finset.sum_filter,eqS] using Suffixes.total_of_width pay small cover N

end CellularAutomata.Advice.Tiers
