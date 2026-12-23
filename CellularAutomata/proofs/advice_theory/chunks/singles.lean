import CellularAutomata.proofs.advice_theory.chunks.groups
import CellularAutomata.proofs.uniform_local.packing.suffix
import CellularAutomata.proofs.uniform_local.packing.trunk

/-!
# Simultaneous direct reads

After advancing the trunk, skip to the short tail. All forks in
that job start at this later point. Only the length of the part
read directly is squared, not the full request or the deadline.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {X : Type} {J : ℕ → List X} {d : X → ℕ}

def indices (d : X → ℕ) (x : X) := (List.range (d x)).map (x,·)

theorem Meter.indices (h : Meter J d) (cost : Fits J fun x => d x*d x) :
    Meter (rows J (Unary.indices d)) (fun i => i.2) := by
  let w (n) := enclose (List.replicate n ())
  let give (u : Word Unit) (_ : Unit) := enclose u
  let step (u : Word Unit) (_ : Unit) := () :: u
  have eq (m n) :
      (Press.run step give (List.replicate m ()) (List.replicate n ())).2 =
        (List.range' m n).flatMap w := by
    induction n generalizing m with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,Press.run,List.range'_succ,List.flatMap_cons]
      exact congrArg (_ ++ ·) (ih (m+1))
  have len (n) : ((List.range n).flatMap w).length ≤ n*n+n := by
    rw [List.length_flatMap]
    calc
      _ ≤ ((List.range n).map (fun _ => n+1)).sum := List.sum_le_sum fun i hi => by
        simp [w,(List.mem_range.mp hi).le]
      _ = _ := by simp [List.map_const',Nat.mul_succ]
  refine Frames.split (h.units.expand (v := tape) [] step give .empty
    (fun _ => (From.input _ _).push (.const ())) (fun _ => (From.input _ _).enclose)
    ((cost.add h.fits).mono ?_) ?_)
  · intro x
    simpa [Unary.indices,List.flatMap_map,Function.comp_def,w] using len (d x)
  intro x
  simpa [Unary.indices,List.flatMap_map,Function.comp_def,w,List.range_eq_range'] using eq 0 (d x)

open Script

private def rowCall (n i : ℕ) := call (List.replicate i false ++ List.replicate (n-i) true)

private def direct (d h : ℕ) :=
  seq (write (List.replicate (d-h) false)) (each (List.range h) (rowCall h))

private theorem direct_depth (d h : ℕ) : (direct d h).depth ≤ 1 :=
  max_le (Nat.zero_le _) (depth_each (d := 0) fun _ _ => le_rfl)

private theorem printed {u : X → ℕ} (m : Meter J d) (n : Meter J u)
    (cost : Fits J fun x => u x*u x) : Printed J fun x => direct (d x) (u x) := by
  have size : Meter J fun x => (indices u x).length := by simpa [indices] using n
  have col : Meter (rows J (indices u)) (fun i => u i.1) :=
    n.scatter n cost (by simp [indices]) fun _ _ hi => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl
  have ix := n.indices cost
  let f (i : X × ℕ) := rowCall (u i.1) i.2
  have sub : Printed (rows J (indices u)) f := by
    have word := (ix.fill false).append ((col.sub ix).fill true)
    exact (Printed.write word).seq (Printed.probe word)
  have body : Printed J fun x => each (List.range (u x)) (rowCall (u x)) := by
    have same (x : X) : each (indices u x) f = each (List.range (u x)) (rowCall (u x)) := by
      simp [each,indices,List.foldr_map,f]
    simpa only [same] using sub.each size
  exact (Printed.write ((m.sub n).fill false)).seq body

variable {β I : Type} [Alphabet β] [Alphabet I] {A : Advice Unit β} {e : Edges I β}
    {h : ℕ → ℕ}

omit [Alphabet I] in
private theorem result {C : CArtTransducer Bool β}
    (ok : ∀ n p, p < n → C.trace (List.replicate p false ++ List.replicate (n-p) true) (n-1) =
      (Rectangle.answer A n)[p]?.getD default) (valid : e.Valid)
    (t : ℕ) (le : h (t+1) ≤ e.lengths (t+1)) :
    (e.queries false (fun t => direct (e.lengths (t+1)) (h (t+1))) t).map
      (Endpoints.answer C) = (Tiers.answers A (t+1)).drop (t+1-h (t+1)) := by
  have len := valid.length (t+1) (Nat.succ_pos _)
  rw [Edges.answer,List.length_append] at len
  unfold Edges.lengths at *
  simp only [Edges.queries,direct,Script.visit,visit_each,List.nil_append]
  rw [show (List.range (h (t+1))).flatMap (fun i =>
      ((rowCall (h (t+1)) i).visit _).2) = (List.range (h (t+1))).map
        (fun i => List.replicate (e.stem (t+1)).length false ++
          List.replicate ((e.label (t+1)).length-h (t+1)) false ++
          (List.replicate i false ++ List.replicate (h (t+1)-i) true)) by
        simp only [rowCall,call_visit,← List.map_eq_flatMap]]
  have size : (Tiers.answers A (t+1)).length = t+1 := by simp [Tiers.answers]
  apply List.ext_getElem (by simp [size];omega)
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  let j := t+1-h (t+1)+i
  have lt : j < t+1 := by unfold j;omega
  let w := List.replicate j false ++ List.replicate (t+1-j) true
  have total : w.length = t+1 := by simp [w];omega
  have live : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getElem_map,List.getElem_map,List.getElem_range,← List.replicate_add,
    ← List.append_assoc,← List.replicate_add,
    show (e.stem (t+1)).length+((e.label (t+1)).length-h (t+1))+i = j by unfold j; omega,
    show h (t+1)-i = t+1-j by unfold j;omega,List.getElem_drop]
  rw [Endpoints.answer,ite_eq_right live,total]
  have correct := ok _ _ lt
  rw [List.getElem?_eq_getElem (by simp [lt])] at correct
  exact correct

theorem Edges.Ledger.singles (plan : e.Ledger) (closed : A.rt_closed)
    (meter : Meter series (fun t => h (t+1)))
    (le : ∀ t, h (t+1) ≤ e.lengths (t+1))
    (cost : Fits series fun t => h (t+1)*h (t+1)) :
    Frames series fun t => (Tiers.answers A (t+1)).drop (t+1-h (t+1)) := by
  obtain ⟨C,ok⟩ := Kit.spot_exists A closed
  have pr := plan.probe false 1 (printed plan.sizes meter cost) (fun _ => direct_depth ..) C
  refine meter.units.fill ?_ (pr.congr fun b => List.flatMap_congr ?_)
  · intro t
    have := plan.valid.length (t+1) (Nat.succ_pos _)
    have lt := le t
    rw [Edges.answer,List.length_append] at this
    unfold Edges.lengths at lt
    simp [Tiers.answers]; omega
  exact fun t _ => result ok plan.valid t (le t)

theorem flat_of_frames (le : ∀ t, h (t+1) ≤ t+1)
    (data : Frames series fun t => (Tiers.answers A (t+1)).drop (t+1-h (t+1))) :
    Flat A h := by
  have eq (N : ℕ) : (List.range N).flatMap
      (fun t => ((Tiers.answers A (t+1)).drop (t+1-h (t+1))).reverse) = suffixes A h N := by
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,suffix_record _ _ (le n)]
  exact data.rev.flat.congr fun b => eq _

end CellularAutomata.Advice.Unary
