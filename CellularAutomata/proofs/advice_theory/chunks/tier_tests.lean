import CellularAutomata.proofs.advice_theory.chunks.tier_dates
import CellularAutomata.proofs.advice_theory.chunks.tier_plan
import CellularAutomata.proofs.advice_theory.chunks.indexed.commands

/-!
# A public trace of the tier decisions

Installations at tier `j` need the comparisons only at *lower* tiers.
Once those installations are visible, the two witness dates and hence
all comparisons at `j` are visible. No menu is supplied to the tests.
-/

namespace CellularAutomata.Advice.Tiers

open MenuTests Indexed

variable {β : Type} [Alphabet β] {A : Advice Unit β} (cl : A.rt_closed) (c : ℕ)

private theorem positive : Light (0 < ·) :=
  (Test.marked (fun _ : Unit => true)).congr fun w => by cases w <;> simp

private theorem tried (j : ℕ)
    (below : ∀ i < j, Light fun n => Hit (answers A) c (before (answers A) c n i) n i) :
    Light fun n => Attempt (answers A) c n j := by
  have earlier := Test.all (I := ↥(Finset.Ico 1 j)) (fun i =>
    (below i.val (Finset.mem_Ico.mp i.property).2).neg)
  exact (positive.conj ((Test.fixed (0 < j)).conj earlier)).congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => Subtype.forall

private theorem visible_flags (j : ℕ)
    (seen : ∀ i ≤ j, Light fun n => Fresh (answers A) c n i) :
    Seen (flags (answers A) c j) :=
  Seen.pi fun i => (seen _ (Nat.le_of_lt_succ i.isLt)).seen

include cl in
theorem visible (j : ℕ) :
    Light (fun n => Fresh (answers A) c n j) ∧
    Light (fun n => Hit (answers A) c (before (answers A) c n j) n j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have fresh : Light fun n => Fresh (answers A) c n j := by
      by_cases pos : 0 < j
      · exact Clock.visible _ _ pos (tried c j fun i lt => (ih i lt).2) fun i lt => (ih i lt).1
      exact (Test.fixed False).congr fun _ => by simp [Fresh,Install,Tries,pos]
    have ready := visible_flags (A := A) c j fun i le =>
      (le.eq_or_lt).elim (fun e => e.symm ▸ fresh) (fun lt => (ih i lt).1)
    refine ⟨fresh,?_⟩
    have checks := Test.any (I := ↥(Finset.Icc 1 j)) fun r =>
      comparison c j cl ready r.val (Finset.mem_Icc.mp r.property).1
        (Finset.mem_Icc.mp r.property).2
    exact checks.congr fun _ =>
      ⟨fun ⟨r,h⟩ => ⟨r.val,r.property,h⟩,fun ⟨r,mem,h⟩ => ⟨⟨r,mem⟩,h⟩⟩

include cl in
theorem installations (K : ℕ) : Seen (flags (answers A) c K) :=
  visible_flags c K fun i _ => (visible cl c i).1

def coords {K : ℕ} (i : Cell K) := (i.1.val,i.2.val)

include cl in
private theorem eligible (K : ℕ) (i : Cell K) :
    Light fun n => Wins (answers A) c K n (coords i) := by
  by_cases valid : 1 ≤ i.2.val ∧ i.2.val ≤ i.1.val
  · have start := tried (A := A) c i.1.val fun r lt => (visible cl c r).2
    have ok := comparison c i.1.val cl (installations cl c _) i.2.val valid.1 valid.2
    exact (start.conj ok).congr fun _ =>
      ⟨fun ⟨h,p⟩ => ⟨h,Nat.le_of_lt_succ i.1.isLt,valid,p⟩,
       fun h => ⟨h.tried,h.prefixOf⟩⟩
  exact (Test.fixed False).congr fun _ => ⟨False.elim,fun h => valid h.index⟩

variable {c K : ℕ}

structure Decisions (A : Advice Unit β) (c K : ℕ) (w : ℕ → ℕ × ℕ) : Prop where
  wins : ∀ n, 0 < n → Wins (answers A) c K n (w n)
  parent : Seen (atWin K w)
  writes : Seen (flags (answers A) c K)

include cl in
theorem decisions (m : Menus (answers A) K c) :
    ∃ w, Decisions A c K w := by
  have pos : 0 < K := by
    obtain ⟨M,size,h⟩ := m 0
    obtain ⟨v,mem,_⟩ := h 0 le_rfl
    exact (Finset.card_pos.mpr ⟨v,mem⟩).trans_le size
  let can (n : ℕ) (i : Cell K) := Wins (answers A) c K n (coords i)
  let pick (n : ℕ) := Classical.epsilon (can n)
  have seen : Seen pick := Letter.select (P := fun v i => can v.length i) (eligible cl c K)
  refine ⟨fun n => coords (pick n),?_,?_,installations cl c K⟩
  · intro n hn
    apply Classical.epsilon_spec (p := can n)
    obtain ⟨⟨j,r⟩,ok⟩ := winner m pos hn
    exact ⟨(⟨j,Nat.lt_succ_of_le ok.bound⟩,⟨r,Nat.lt_succ_of_le (ok.index.2.trans ok.bound)⟩),ok⟩
  exact seen.map fun i => (index K i.1.val,index K i.2.val)

namespace Decisions

variable {w : ℕ → ℕ × ℕ} (h : Decisions A c K w)
include h

theorem trace :
    ∃ C : CArtTransducer Unit (Cell K × Clock.Bits K), ∀ v,
      C.trace_rt v = ticks (fun n => (atWin K w n,flags (answers A) c K n)) v.length :=
  (h.parent.pair h.writes).trace

theorem plan :
    let e := edges (answers A) c K w
    e.Valid ∧ e.Width (rate c K) (K*K) ∧
    (∀ n, 0 < n → e.answer n = answers A n) ∧
    ∀ N, ∑ n ∈ Finset.range (N+1), (e.label n).length ≤ rate c K*(N*(K*K)) := by
  have len : ∀ n, (answers A n).length = n := by simp [answers]
  refine ⟨valid len h.wins,lanes len h.wins,correct h.wins,fun N => ?_⟩
  simpa only [label_size len] using total len h.wins N

end Decisions

theorem of_uniform (h : A.IsUniformlyLocallySimulatable) :
    ∃ c K w, Decisions A c K w := by
  obtain ⟨K,c,m⟩ := h.closed_and_menu.2
  exact ⟨c,K,decisions h.toRtClosed (menus m)⟩

end CellularAutomata.Advice.Tiers
