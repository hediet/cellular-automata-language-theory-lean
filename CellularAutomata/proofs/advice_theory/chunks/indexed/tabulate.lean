import CellularAutomata.proofs.advice_theory.chunks.indexed.rows

/-!
# Fixed-depth quantification over positions under binary collapse

Lookups first give a spatial row. Packetizing its output lets indices
range over any linear bound. Counting the resulting bits gives another
index; in particular this construction can be nested.
-/

namespace CellularAutomata.Indexed

open MenuTests

variable {X Y α : Type} [Alphabet X] [Alphabet Y]
    {n m : Word X → ℕ} {v : Word X → Word α}

private theorem get_range (f : ℕ → α) (i k : ℕ) :
    ((List.range k).map f)[i]? = if i < k then some (f i) else none := by
  by_cases h : i < k
  · rw [List.getElem?_map,List.getElem?_range h,ite_eq_left h];rfl
  rw [ite_eq_right h,List.getElem?_eq_none (by simp;omega)]

-- The hypothesis is deliberately local: no global instance of the collapse is known.
set_option linter.concreteInstances false
variable [Collapsed]

theorem tabulate [Alphabet α] (f : Word X → ℕ → α)
    (h : Letter fun w : Word (X × Bool) => f (w.map Prod.fst) (w.countP Prod.snd)) :
    Row fun w => (List.range w.length).map (f w) := by
  let A : Advice X α := ⟨fun w => (List.range w.length).map (f w),by simp⟩
  have look : A.HasRtLookups := by
    intro b
    refine Test.iff_rt.mp ((((Qty.marks Prod.snd).lt Qty.len).conj (h b)).congr fun w => ?_)
    dsimp only [A]
    rw [get_range,List.length_map]
    split <;> simp_all only [true_and,false_and,Option.some.injEq,reduceCtorEq]
  exact Row.of_closed ((Chunks.Spatial.linear (look.spatial Fact.out).some).closed_of_collapse
    Fact.out).some

theorem Qty.const (k : ℕ) : Qty (fun _ : Word X => k) := by
  have no : Test fun w : Word (X × Bool) => w.countP Prod.snd = 0 :=
    (Test.marked Prod.snd).neg.congr fun _ => by simp [List.countP_eq_zero]
  have first := tabulate (fun (_ : Word X) i => decide (i = 0)) (Letter.bit no)
  refine (first.flatMap (fun b => if b then List.replicate k () else [])).congr fun w ne => ?_
  have size := List.length_pos_of_ne_nil ne
  rw [show w.length = 1+(w.length-1) by omega,List.range_add]
  simp [List.flatMap_map,Nat.add_comm 1]

theorem Qty.succ (h : Qty n) : Qty fun w => n w + 1 := h.add (Qty.const 1)

omit [Collapsed] in
private theorem blocks (v : Word α) (k n : ℕ) :
    ((List.range n).map (fun i (j : Fin k) => v[k*i+j.val]?)).flatMap
      (fun f => (List.ofFn f).flatMap Option.toList) =
      (List.range (k*n)).filterMap fun i => v[i]? := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.flatMap_append,ih,List.map_singleton,
      List.flatMap_singleton,Nat.mul_succ,List.range_add,List.filterMap_append,
      List.filterMap_map,List.filterMap_eq_flatMap_toList (l := List.range k)]
    apply congrArg (_ ++ ·)
    simp only [Function.comp_def]
    rw [← List.flatMap_map (fun i => v[k*n+i]?) Option.toList]
    congr 1
    apply List.ext_getElem (by simp)
    intro i _ _
    simp

omit [Collapsed] in
private theorem unpad (v : Word α) {k : ℕ} (le : v.length ≤ k) :
    ((List.range k).filterMap fun i => v[i]?) = v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [List.range_add,List.filterMap_append,List.filterMap_range_getElem?]
  simp

theorem Row.build [Alphabet α] (h : Qty n) (le : ∀ w, (v w).length ≤ n w)
    (letter : ∀ {Y} [Alphabet Y] {i : Word Y → ℕ} (π : Y → X), Qty i →
      Letter fun w => (v (w.map π))[i w]?) : Row v := by
  obtain ⟨k,bound⟩ := h.bound
  let f := fun w j (r : Fin k) => (v w)[k*j+r.val]?
  have all := tabulate f (Letter.pi fun r =>
    letter Prod.fst (((Qty.marks Prod.snd).mul k).add (Qty.const r.val)))
  refine (all.flatMap fun e => (List.ofFn e).flatMap Option.toList).congr fun w ne => ?_
  unfold f
  rw [blocks,unpad (v w) ((le w).trans (bound w ne))]

theorem Row.range [Alphabet α] (h : Qty n) (f : Word X → ℕ → α)
    (letter : ∀ {Y} [Alphabet Y] {i : Word Y → ℕ} (π : Y → X), Qty i →
      Letter fun w => f (w.map π) (i w)) :
    Row fun w => (List.range (n w)).map (f w) := by
  refine Row.build h (by simp) fun π i => ?_
  exact (Letter.branch (i.lt (h.lift π)) ((letter π i).map some)
    (Letter.const none)).congr fun _ => (get_range ..).symm

def Queries (P : Word X → ℕ → Prop) :=
  ∀ {Y} [Alphabet Y] {i : Word Y → ℕ} (π : Y → X), Qty i →
    Test fun w => P (w.map π) (i w)

namespace Qty

theorem of_lt (h : Qty m) (le : ∀ w, n w ≤ m w) (test : Queries fun w i => i < n w) :
    Qty n := by
  refine Row.build h (by simpa) fun π i => ?_
  refine Letter.option fun a => (test π i).congr ?_
  intro w
  simp [List.getElem?_eq_some_iff]

theorem sub (h : Qty n) (g : Qty m) : Qty fun w => n w - m w := by
  refine of_lt h (fun _ => Nat.sub_le ..) fun π i => ?_
  exact ((i.add (g.lift π)).lt (h.lift π)).congr fun _ => by dsimp;omega

theorem min (h : Qty n) (g : Qty m) : Qty fun w => Min.min (n w) (m w) :=
  of_lt h (fun _ => min_le_left ..) fun π i =>
    ((i.lt (h.lift π)).conj (i.lt (g.lift π))).congr fun _ => lt_min_iff.symm

theorem branch {P : Word X → Prop} [DecidablePred P] (t : Test P)
    (h : Qty n) (g : Qty m) : Qty fun w => if P w then n w else m w := by
  refine of_lt (h.add g) (fun _ => by split <;> omega) fun π i => ?_
  exact (((t.pull π).conj (i.lt (h.lift π))).disj
    ((t.pull π).neg.conj (i.lt (g.lift π)))).congr fun w => by
      by_cases e : P (w.map π) <;> simp [e]

theorem div (h : Qty n) (k : ℕ) : Qty fun w => n w / k := by
  by_cases pos : 0 < k
  · refine of_lt h (fun _ => Nat.div_le_self ..) fun π i => ?_
    exact ((i.succ.mul k).le (h.lift π)).congr fun w => by
      dsimp only
      rw [Nat.mul_comm,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le pos]
  simpa [show k = 0 by omega] using (zero (X := X))

theorem count (h : Qty n) {P : Word X → ℕ → Prop} [∀ w, DecidablePred (P w)]
    (t : Queries P) : Qty fun w => ((Finset.range (n w)).filter (P w)).card := by
  have row := Row.range h (fun w i => decide (P w i)) fun π i => Letter.bit (t π i)
  refine (row.count id).congr fun w _ => ?_
  rw [List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,
    List.toFinset_range]
  simp

theorem ex (h : Qty n) {P : Word X → ℕ → Prop}
    (t : Queries P) : Test fun w => ∃ i < n w, P w i := by
  classical
  exact (zero.lt (h.count t)).congr fun w => by simp [Finset.card_pos,Finset.Nonempty]

theorem all (h : Qty n) {P : Word X → ℕ → Prop}
    (t : Queries P) : Test fun w => ∀ i < n w, P w i :=
  (h.ex (P := fun w i => ¬P w i) fun π i => (t π i).neg).neg.congr fun _ => by simp

theorem ex_le (h : Qty n) {P : Word X → ℕ → Prop}
    (t : Queries P) : Test fun w => ∃ i ≤ n w, P w i :=
  (h.succ.ex t).congr fun _ => by simp

theorem all_le (h : Qty n) {P : Word X → ℕ → Prop}
    (t : Queries P) : Test fun w => ∀ i ≤ n w, P w i :=
  (h.succ.all t).congr fun _ => by simp

end Qty
end CellularAutomata.Indexed
