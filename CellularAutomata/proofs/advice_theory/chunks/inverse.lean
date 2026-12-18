import CellularAutomata.proofs.advice_theory.chunks.expanded
import CellularAutomata.proofs.advice_theory.chunks.projection
import CellularAutomata.proofs.advice_theory.packet_restarts.skew

/-!
# Testing an unchecked word expansion

Round the expanded length up to the *next* packet boundary. Pad with
exterior letters and put a sentinel just beyond it. The residue selects
both a fixed right quotient and the saved generation to read. In particular
the empty expansion gets one packet and is tested at generation zero.
-/

namespace CellularAutomata.MenuTests

open CellAutomaton PacketRestarts

variable {X Y : Type} [Alphabet X] [Alphabet Y]

omit [Alphabet Y] in
private theorem residue (f : X → Word Y) (q : ℕ) [NeZero q] (r : Fin q) :
    Test fun w => (w.flatMap f).length % q = r.val := by
  let step := fun (i : Fin q) a =>
    (⟨(i.val + (f a).length) % q,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin q)
  have count (w : Word X) : (w.foldl step 0).val = (w.flatMap f).length % q := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.flatMap_append,
        List.flatMap_singleton,List.length_append,step] at *
      rw [ih,Nat.mod_add_mod]
  exact (Test.fold step 0 (fun i => i.val = r.val)).congr fun w => by rw [count]

/-- Inverse homomorphisms preserve real time, including erasing maps. -/
theorem Test.flatMap {P : Word Y → Prop} (h : Test P) (f : X → Word Y) :
    Test fun w => P (w.flatMap f) := by
  obtain ⟨C,spec⟩ := h
  let F := fun a : Option X => a.elim [none] fun x => (f x).map some
  let q := 2 + Finset.univ.sup (fun x => 2*(f x).length)
  let _ : NeZero q := ⟨by unfold q;omega⟩
  have width (a) : 2*(F a).length ≤ q := by
    cases a with
    | none => exact Nat.le_add_right ..
    | some x =>
      simp only [F,Option.elim_some,List.length_map]
      exact (Finset.le_sup (f := fun y => 2*(f y).length) (Finset.mem_univ x)).trans
        (Nat.le_add_left ..)
  obtain ⟨T,run⟩ := Chunks.expanded_table F width
  let D := padLCA C.toCellAutomaton
  have branch (r : Fin q) : ∃ R : Word X → Prop, Test R ∧
      ∀ w, (w.flatMap f).length % q = r.val → (R w ↔ P (w.flatMap f)) := by
    let d := q-r.val
    let j : Fin (q+1) := ⟨r.val,by omega⟩
    let H := (history q D).map_project fun s => D.project (s j)
    let B := toRtCa (T.compile H)
    let tail : Word (Option X) := List.replicate d none ++ [none]
    refine ⟨fun w => w.map some ++ tail ∈ B.L,
      ⟨(B.rightQuotientWord tail).map_embed some,fun w => by rw [map_embed_L,
        CA_rt.rightQuotientWord_spec]⟩,?_⟩
    intro w rem
    let m := (w.flatMap f).length
    let v := w.map some ++ List.replicate d none
    have pad : v.flatMap F = (w.flatMap f).map some ++ List.replicate d none := by
      have blanks (k : ℕ) : (List.replicate k none).flatMap F = List.replicate k none := by
        induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ,List.flatMap_cons,ih,List.replicate_succ];rfl
      rw [List.flatMap_append,blanks,List.flatMap_map,List.map_flatMap]
      rfl
    have size : q*(m/q+1) = m+d := by
      rw [Nat.mul_add_one]
      have := Nat.div_add_mod m q
      change m % q = r.val at rem
      unfold d
      omega
    have aligned : (v.flatMap F).length = q*(m/q+1) := by
      rw [pad,List.length_append,List.length_map,List.length_replicate,size]
    dsimp only [tail]
    rw [← spec,← trace_L,← trace_L,← List.append_assoc,List.length_append,
      List.length_singleton,Nat.add_sub_cancel]
    refine iff_of_eq (congrArg (· = true) ?_)
    refine (run Bool H v none _ (Nat.succ_pos _) aligned rfl).trans ?_
    rw [pad,size]
    simp only [H,trace_eq_comp,comp_of_map_project,history_at]
    rw [← comp_apply,show m+d-1+j.val-q = m-1 by unfold d j;dsimp;omega]
    exact padLCA_comp_eq C.toCellAutomaton _ d _ 0
  choose R test ok using branch
  refine (Test.any fun r => (residue f q r).conj (test r)).congr fun w => ?_
  exact ⟨fun ⟨r,rem,yes⟩ => (ok r w rem).mp yes,fun yes =>
    ⟨⟨_,Nat.mod_lt _ (NeZero.pos q)⟩,rfl,(ok _ w rfl).mpr yes⟩⟩

end CellularAutomata.MenuTests
