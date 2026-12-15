import CellularAutomata.proofs.conditional.tracks

/-!
# A fixed instruction macro per generation of an arbitrary finite CA

Represent q at p by a block of width |Q| starting at p |Q|. The anchor
is set at offset 0 and the one data bit at the number of q. A table row
fires only at the offset for its output and only for the matching input
triple. This works on a finite cone: we never assume periodic anchors
outside the loaded region, or a quiescent state of the simulated CA.
-/

namespace CellularAutomata.Separation.Packed

open Logic
noncomputable section

variable {α : Type} (C : CA_rt α)

def width := Fintype.card C.Q
def number (q : C.Q) := (Fintype.equivFin C.Q q).val

theorem width_pos : 0 < width C := Fintype.card_pos

theorem number_lt (q : C.Q) : number C q < width C := (Fintype.equivFin C.Q q).isLt

private theorem number_inj (q r : C.Q) : number C q = number C r ↔ q = r :=
  ⟨fun h => (Fintype.equivFin C.Q).injective (Fin.val_injective h), congrArg _⟩

def Block (s : Row) (p : ℤ) (q : C.Q) : Prop :=
  ∀ i : ℕ, i < width C →
    (s (p*width C + i)).anchor = decide (i = 0) ∧
    (s (p*width C + i)).data = decide (i = number C q)

private theorem indicator {s : Row} {p : ℤ} {q : C.Q} (block : Block C s p q) (r : C.Q) :
    (s (p*width C + number C r)).data = true ↔ r = q := by
  rw [(block _ (number_lt C r)).2, decide_eq_true_iff, number_inj]

private theorem aligned {s : Row} {p : ℤ} {l c : C.Q}
    (left : Block C s (p-1) l) (center : Block C s p c)
    {i j : ℕ} (hi : i < width C) (hj : j < width C) :
    (s (p*width C + i + -(j : ℤ))).anchor = true ↔ i = j := by
  by_cases le : j ≤ i
  · show (s _).anchor = true ↔ i = j
    rw [show p*width C + i + -(j : ℤ) = p*width C + ↑(i-j) by omega,
      (center (i-j) (by omega)).1, decide_eq_true_iff]
    omega
  · -- The probe has crossed into the preceding block, but not onto its anchor.
    let offset := width C + i - j
    have addr : p*width C + i + -(j : ℤ) = (p-1)*width C + ↑offset := by
      rw [Int.sub_mul, one_mul]
      unfold offset; omega
    rw [addr, (left offset (by unfold offset; omega)).1, decide_eq_true_iff]
    unfold offset; omega

private def tests (a b c : C.Q) : List Probe :=
  let j : ℤ := number C (C.δ a b c)
  [.anchor (-j),
   .data (number C a - (width C : ℤ) - j),
   .data ((number C b : ℤ) - j),
   .data ((number C c : ℤ) + width C - j)]

private theorem fires {s : Row} {p : ℤ} {l c r : C.Q}
    (left : Block C s (p-1) l) (center : Block C s p c) (right : Block C s (p+1) r)
    {i : ℕ} (hi : i < width C) (a b d : C.Q) :
    (tests C a b d).all (value s (p*width C+i)) = true ↔
      i = number C (C.δ a b d) ∧ a = l ∧ b = c ∧ d = r := by
  simp only [tests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    value, aligned C left center hi (number_lt C _)]
  apply and_congr_right
  intro hit
  have addrL : p*width C+i+((number C a : ℤ)-width C-number C (C.δ a b d)) =
      (p-1)*width C+number C a := by rw [Int.sub_mul, one_mul]; omega
  have addrR : p*width C+i+((number C d : ℤ)+width C-number C (C.δ a b d)) =
      (p+1)*width C+number C d := by rw [Int.add_mul, one_mul]; omega
  rw [addrL, addrR, show p*width C+i+((number C b : ℤ)-number C (C.δ a b d)) =
    p*width C+number C b by omega, indicator C left, indicator C center, indicator C right]

private def transitions : Table :=
  (Finset.univ : Finset (C.Q × C.Q × C.Q)).toList.map fun (a,b,c) => tests C a b c

private theorem transition {s : Row} {p : ℤ} {l c r : C.Q}
    (left : Block C s (p-1) l) (center : Block C s p c) (right : Block C s (p+1) r)
    {i : ℕ} (hi : i < width C) :
    lookup (transitions C) s (p*width C+i) = decide (i = number C (C.δ l c r)) := by
  apply Bool.eq_iff_iff.mpr
  rw [lookup, transitions, List.any_map, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨a,b,d⟩,_,active⟩
    obtain ⟨pos,rfl,rfl,rfl⟩ := (fires C left center right hi a b d).mp active
    exact pos
  · intro pos
    exact ⟨(l,c,r), by simp, (fires C left center right hi l c r).mpr ⟨pos,rfl,rfl,rfl⟩⟩

private def commit := localOp fun c => { c with data := c.fresh }
private def report := localOp fun c => { c with answer := c.answer || c.fresh }

def updates : Code := commit :: report :: gates

def step : Code := compute (transitions C) ++ [commit]

theorem step_subset : step C ⊆ updates := by
  refine List.append_subset.mpr ⟨?_, ?_⟩
  · exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (compute_subset _))
  · exact List.cons_subset.mpr ⟨List.mem_cons_self, List.nil_subset _⟩

theorem step_block {s : Row} {p : ℤ} {l c r : C.Q}
    (left : Block C s (p-1) l) (center : Block C s p c) (right : Block C s (p+1) r) :
    Block C (run (step C) s) p (C.δ l c r) := by
  intro i hi
  obtain ⟨same, result⟩ := run_compute (transitions C) s
  rw [step, commit, run_append, run_cons, run_nil, local_tick]
  exact ⟨(same.anchor _).trans (center i hi).1,
    (result _).trans (transition C left center right hi)⟩

theorem step_frame (s : Row) (p : ℤ) :
    (run (step C) s p).origin = (s p).origin ∧ (run (step C) s p).answer = (s p).answer := by
  rw [step, commit, run_append, run_cons, run_nil, local_tick]
  have same := (run_compute (transitions C) s).1
  exact ⟨same.origin p, same.answer p⟩

theorem step_answer (s : Row) : (run (step C) s 0).answer = (s 0).answer :=
  (step_frame C s 0).2

def accepting : Table :=
  ((Finset.univ : Finset C.Q).toList.filter C.project).map fun a => [.data (number C a)]

theorem reads {s : Row} {q : C.Q} (block : Block C s 0 q) :
    lookup (accepting C) s 0 = C.project q := by
  apply Bool.eq_iff_iff.mpr
  have bit (a : C.Q) : (s (number C a)).data = true ↔ a = q := by
    simpa only [zero_mul, zero_add] using indicator C block a
  simp [lookup, accepting, List.any_map, List.any_eq_true, value, bit]

/-- Observe without advancing: even the very last generation is usable. -/
def watch : Code := compute (accepting C) ++ [report]

theorem watch_subset : watch C ⊆ updates := by
  refine List.append_subset.mpr ⟨?_, ?_⟩
  · exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (compute_subset _))
  · exact List.cons_subset.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.nil_subset _⟩

theorem watch_block {s : Row} {p : ℤ} {q : C.Q} (block : Block C s p q) :
    Block C (run (watch C) s) p q := by
  intro i hi
  have same := (run_compute (accepting C) s).1
  rw [watch, report, run_append, run_cons, run_nil, local_tick]
  exact ⟨(same.anchor _).trans (block i hi).1, (same.data _).trans (block i hi).2⟩

theorem watch_answer {s : Row} {q : C.Q} (block : Block C s 0 q) :
    (run (watch C) s 0).answer = ((s 0).answer || C.project q) := by
  obtain ⟨same, result⟩ := run_compute (accepting C) s
  simp only [watch, report, run_append, run_cons, run_nil, local_tick, same.answer, result,
    reads C block]

end
end CellularAutomata.Separation.Packed
