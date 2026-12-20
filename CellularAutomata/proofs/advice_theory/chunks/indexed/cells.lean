import CellularAutomata.proofs.advice_theory.chunks.indexed.words
import CellularAutomata.proofs.constructions.basic_fold

/-!
# Addressing a cell of a two-way CA

Center a folded cone on the requested cell. A point at time `t` is
the real-time answer on `t+1` pairs, including any exterior symbols.
The initial row can itself be queried by another indexed computation.
-/

namespace CellularAutomata.Indexed

open CellAutomaton MenuTests

set_option linter.concreteInstances false

variable {X Y α β : Type} {n : Word X → ℕ} {p q : Word X → ℤ}

def Coord [Alphabet X] (p : Word X → ℤ) :=
  ∃ a b : Word X → ℕ, Qty a ∧ Qty b ∧ ∀ w, p w = (a w : ℤ) - b w

def Plane (u : Word X → Config α) :=
  ∀ {Y} [Alphabet Y] {p : Word Y → ℤ} (π : Y → X), Coord p →
    Letter fun w => u (w.map π) (p w)

variable [Alphabet X] [Alphabet Y]

theorem Qty.coord (h : Qty n) : Coord fun w => (n w : ℤ) :=
  ⟨n,fun _ => 0,h,Qty.zero,fun _ => by simp⟩

namespace Coord

theorem lift (h : Coord p) (π : Y → X) : Coord fun w => p (w.map π) := by
  obtain ⟨_,_,a,b,e⟩ := h
  exact ⟨_,_,a.lift π,b.lift π,fun _ => e _⟩

theorem neg (h : Coord p) : Coord fun w => -p w := by
  obtain ⟨_,_,a,b,e⟩ := h
  exact ⟨_,_,b,a,fun w => by dsimp only;rw [e];omega⟩

theorem add (h : Coord p) (g : Coord q) : Coord fun w => p w + q w := by
  obtain ⟨_,_,a,b,e⟩ := h
  obtain ⟨_,_,c,d,f⟩ := g
  exact ⟨_,_,a.add c,b.add d,fun w => by dsimp only;rw [e,f];omega⟩

theorem sub (h : Coord p) (g : Coord q) : Coord fun w => p w - q w := by
  simpa only [sub_eq_add_neg] using h.add g.neg

variable [Collapsed]

theorem const (k : ℤ) : Coord (fun _ : Word X => k) :=
  ⟨_,_,Qty.const k.toNat,Qty.const (-k).toNat,fun _ => by dsimp only;omega⟩

theorem toNat (h : Coord p) : Qty fun w => (p w).toNat := by
  obtain ⟨_,_,a,b,e⟩ := h
  exact (a.sub b).congr fun w _ => by rw [e];omega

omit [Collapsed] in
theorem nonneg (h : Coord p) : Test fun w => 0 ≤ p w := by
  obtain ⟨_,_,a,b,e⟩ := h
  exact (b.le a).congr fun w => by rw [e];omega

omit [Collapsed] in
theorem eq (h : Coord p) (k : Coord q) : Test fun w => p w = q w :=
  ((h.sub k).nonneg.conj (k.sub h).nonneg).congr fun _ => by omega

end Coord

variable [Alphabet α] [Alphabet β] [Collapsed] {v : Word X → Word α}
    {u : Word X → Config α}

theorem Row.config (h : Row v) (z : Coord p) :
    Letter fun w => word_to_config (v w) (p w) := by
  refine (Letter.branch z.nonneg (h.get z.toNat) (Letter.const none)).congr fun w => ?_
  rw [word_to_config_apply]
  split_ifs
  · exact List.getElem?_eq_getElem _
  · exact List.getElem?_eq_none (by omega)
  · omega
  · rfl

theorem Row.plane (h : Row v) : Plane fun w => word_to_config (v w) :=
  fun π z => (h.lift π).config z

omit [Collapsed] in
theorem Row.trace (h : Row v) (C : CArtTransducer α β) :
    Letter fun w => C.trace (v w) ((v w).length-1) := by
  intro b
  refine h.read (P := fun w => C.trace w (w.length-1) = b)
    ⟨toRtCa (C.map_project fun y => decide (y = b)),fun w => ?_⟩
  rw [← trace_L]
  change (C.map_project _).trace w _ = true ↔ _
  rw [trace_of_map_project,Function.comp_apply,decide_eq_true_eq]

private def cone (c : Config α) (t : ℕ) (z : ℤ) :=
  (List.range (t+1)).map fun i : ℕ => (c (↑i+z),c (-↑i-1+z))

omit [Alphabet X] [Collapsed] in
private theorem fold (C : CellAutomaton α β) (c : Config α) (t : ℕ) (z : ℤ) :
    (foldCA C).trace (cone c t z) ((cone c t z).length-1) = C.comp c t z := by
  let shifted : Config α := fun i => c (i+z)
  have len : (cone c t z).length = t+1 := by simp [cone]
  have agree (i : ℤ) (hi : 0-(t:ℤ) ≤ i ∧ i ≤ 0+t) :
      word_to_config (cone c t z) i = FoldConfig shifted i := by
    rw [word_to_config_apply]
    by_cases pos : 0 ≤ i
    · rw [dite_eq_left (by omega),FoldConfig_nonneg _ _ pos]
      simp [cone,shifted,Int.toNat_of_nonneg pos]
    rw [dite_eq_right (by omega),FoldConfig_neg _ _ (by omega)]
  have atZero : C.comp shifted t 0 = C.comp c t z := by
    rw [comp_apply,comp_apply]
    have eq := nextt_shift C (⦋c⦌) t 0 z
    rw [zero_add] at eq
    exact congrArg C.project eq.symm
  rw [len,Nat.add_sub_cancel,trace_eq_comp,← atZero,← fold_spec C shifted t 0 le_rfl,
    comp_apply,comp_apply,show FoldConfig (⦋shifted⦌ : Config C.Q) =
      (⦋FoldConfig shifted⦌ : Config (foldCA C).Q) from (embed_FoldConfig C shifted).symm]
  exact congrArg _ (nextt_congr _ _ _ _ _ fun i hi => congrArg (foldCA C).embed (agree i hi))

theorem Plane.cell (h : Plane u) (C : CellAutomaton α β) (t : Qty n) (z : Coord p) :
    Letter fun w => C.comp (u w) (n w) (p w) := by
  have input : Row fun w => cone (u w) (n w) (p w) := by
    refine Row.range t.succ (fun w i => (u w (↑i+p w),u w (-↑i-1+p w))) fun π i => ?_
    exact (h π (i.coord.add (z.lift π))).pair
      (h π ((i.coord.neg.sub (Coord.const 1)).add (z.lift π)))
  exact (input.trace (foldCA C)).congr fun _ => fold ..

theorem Row.cell (h : Row v) (C : CArtTransducer α β) (t : Qty n) (z : Coord p) :
    Letter fun w => C.comp (v w) (n w) (p w) :=
  Plane.cell h.plane C t z

/-- A finite local evolution may start on a non-word configuration. -/
theorem Plane.evolve {g : Word X → ℕ → Config α} (δ : α → α → α → α)
    (first : Plane fun w => g w 0)
    (step : ∀ w t i, g w (t+1) i = δ (g w t (i-1)) (g w t i) (g w t (i+1)))
    (t : Qty n) (z : Coord p) : Letter fun w => g w (n w) (p w) := by
  let C : CellAutomaton α α := ⟨α,δ,id,id⟩
  have run (w : Word X) (k : ℕ) (i : ℤ) : C.nextt (g w 0) k i = g w k i := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [nextt_succ,next_apply,ih,ih,ih,step]
  exact (first.cell C t z).congr fun _ => run ..

end CellularAutomata.Indexed
