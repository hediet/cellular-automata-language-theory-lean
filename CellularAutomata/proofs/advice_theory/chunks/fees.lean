import CellularAutomata.proofs.advice_theory.chunks.packets

/-!
# The repair budget over a whole ledger

Only the estimate splits into bands. The mesh of a job is already
fixed by its own deadline, so the printer runs all the jobs together.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Rectangle

variable {β : Type} [Alphabet β] {T : Reader (Label β) β} {D a C : ℕ}
    {A : Advice Unit β} {P : ℕ → Prop} [DecidablePred P] {r : ℕ → Rectangle}

private def deadlines (P : ℕ → Prop) [DecidablePred P] (b : ℕ) :=
  ((Finset.range (4*b-1)).filter P).image Nat.succ

private theorem fits_dates (f : ℕ → ℕ) :
    Fits (jobs P) (fun t => f (t.val+1)) ↔
      ∃ K, ∀ b, ∑ n ∈ deadlines P b, f n ≤ K*(b+1) := by
  rw [jobs,Fits.rows]
  have eq (t) : ((pick P t).map fun u => f (u.val+1)).sum = if P t then f (t+1) else 0 := by
    unfold pick
    split <;> simp_all
  simp only [Fits,eq,series,deadlines,Finset.sum_image Nat.succ_injective.injOn,
    Finset.sum_filter,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

private theorem fees (bill : DiscardBudget T (lifted A) D C)
    (N : ℕ) (s : Finset ℕ)
    (valid : ∀ n ∈ s, 0 < n ∧ n ≤ N ∧ (r n).n = n ∧
      (r n).Valid ∧ threshold T D (2^(r n).G) ≤ (r n).d) :
    ∑ n ∈ s, charge T A (r n) ≤ C*(2*N+∑ n ∈ s, (r n).d) := by
  induction N using Nat.strong_induction_on generalizing s with
  | ind N ih =>
    cases N with
    | zero =>
      have empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn => by
        have := valid n hn; omega
      simp [empty]
    | succ N =>
      let H := N/2+1
      let prev := s.filter (· < H)
      let here := s.filter (fun n => ¬ n < H)
      have first := ih (N/2) (by omega) prev (by
        intro n hn
        obtain ⟨hs,lt⟩ := Finset.mem_filter.mp hn
        exact ⟨(valid n hs).1,by unfold H at lt; omega,(valid n hs).2.2⟩)
      have last : ∑ n ∈ here, charge T A (r n) ≤ C*(2*H+∑ n ∈ here, (r n).d) := by
        refine bill H (Nat.succ_pos _) here (trunk β H) name (fun n => (r n).ask β) ?_
        intro n hn
        obtain ⟨hs,ge⟩ := Finset.mem_filter.mp hn
        obtain ⟨_,le,date,ok,big⟩ := valid n hs
        have good := Rectangle.fits (H := H) ok (by unfold H at *; omega) big
        rwa [date] at good
      have joined := Nat.add_le_add first last
      rw [← Nat.mul_add,add_add_add_comm] at joined
      simp only [prev,here,Finset.sum_filter_add_sum_filter_not] at joined
      exact joined.trans (Nat.mul_le_mul_left _ (by unfold H; omega))

theorem Sheet.charges (h : Sheet (jobs P) (fun t => r (t.val+1)) T D a)
    (date : ∀ n, (r n).n = n) (cost : UniformLocal.Pace.Bounds T D) (A : Advice Unit β) :
    Fits (jobs P) fun t => charge T A (r (t.val+1)) := by
  obtain ⟨K,bound⟩ := (fits_dates (P := P) fun n => (r n).d).mp h.d.fits
  apply (fits_dates (P := P) fun n => charge T A (r n)).mpr
  obtain ⟨C,bill⟩ : ∃ C, DiscardBudget T (lifted A) D C := ⟨_,discards cost _⟩
  refine ⟨C*(8+K),fun b => ?_⟩
  refine (fees (r := r) bill (4*b) (deadlines P b) ?_).trans ?_
  · intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨mem,yes⟩ := Finset.mem_filter.mp ht
    have := Finset.mem_range.mp mem
    have ok := h.ready ⟨t,yes⟩
    exact ⟨Nat.succ_pos _,by omega,date _,ok.valid,ok.large⟩
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (bound b))

end CellularAutomata.Advice.Unary
