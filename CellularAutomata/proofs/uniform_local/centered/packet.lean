import CellularAutomata.proofs.uniform_local.centered.gates
import CellularAutomata.proofs.uniform_local.packets

/-!
# The asynchronous packet compiler is centered

Following a middle argument in the unrolled target step never changes
the lane. Stalling or selecting an old generation also leaves that lane
in the same physical packet. Initialization uses literals only.
-/

namespace CellularAutomata.UniformLocal.Packet

open CellAutomaton LocalHorizon

variable {α Γ β R : Type} {q κ n : ℕ} [NeZero q]

omit [NeZero q] in
private theorem history_center (patch : Config (Fin (q+1) → Term (α ⊕ R)))
    (P : R → Prop) (p : ℤ) (ok : ∀ i, (patch p i).follows P) (t) :
    ∀ i, (history patch t p i).follows P := by
  induction t with
  | zero => exact ok
  | succ t ih =>
    intro i
    simp only [history]
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last];exact ih _
    | cast j => rw [Fin.snoc_castSucc];exact ih j.succ

private theorem transition_center (l m r : Block q (Term (α ⊕ R)))
    (P : R → Prop) (ok : ∀ i j, (m i j).follows P) (i j) :
    (transition l m r i j).follows P := by
  apply history_center
  intro k
  simp only [ite_eq_right (show ¬(i.val : ℤ) ≤ -(q : ℤ) by omega),
    ite_eq_right (show ¬(i.val : ℤ) < 0 by omega),
    ite_eq_left (show (i.val : ℤ) < q by omega)]
  exact ok _ _

variable [Alphabet α] (number : Slot q ≃ Fin n)
    (source : CellAutomaton (Option α) (Option (Fin q → Option Γ)))

omit [Alphabet α] in
private theorem advanced {X : Type} (env : Fin 3 → source.Q × X × Option (Fin 3)) (s : Slot q) :
    (store (.leaf (.inl none)) (advance number source env) s).follows
      (fun j => j.1 = 1 ∧ True) := by
  unfold advance
  dsimp only
  cases h : (env 1).2.2 with
  | none =>
    simp only [load,Option.map_none,AsyncFullLine.step]
    cases source.project _ with
    | none => trivial
    | some =>
      simp only [Option.map_some,store,ite_self]
      trivial
  | some k =>
    simp only [load,Option.map_some,AsyncFullLine.step]
    split
    · rw [store]
      split
      · apply transition_center
        exact fun _ _ => ⟨rfl,trivial⟩
      · exact ⟨rfl,trivial⟩
    · rw [store]
      split <;> exact ⟨rfl,trivial⟩

variable [NeZero n] (κ N : ℕ) (A : Advice α Γ)

noncomputable def table : Table (Option α) (Option Γ) where
  Control := Control κ N source
  Slot := Fin n
  start a := (boot κ N source a, fun i =>
    store (.leaf (.inl none)) (start source a) (number.symm i))
  step d := (update κ N number source d, fun i =>
    store (.leaf (.inl none)) (advance number source d) (number.symm i))
  read d := result N number A ((clock α q κ N).project d.2.1)

omit [NeZero n] in
private theorem literal (t : Term (Option Γ)) :
    (t.literal (ι := Fin n)).follows (fun _ => True) := by
  induction t with
  | leaf => trivial
  | node _ _ _ _ ih _ => exact ih

theorem centered : (table number source κ N A).Centered := by
  refine ⟨fun _ => True,?_,fun d i _ => advanced number source d (number.symm i)⟩
  intro d
  change (result N number A _).follows _
  unfold result
  split
  · exact literal _
  · trivial

private theorem hom (C : CellAutomaton (Option Γ) β) :
    Nonempty (((table number source κ N A).compile C).Hom (sim κ N number source A C)) := by
  refine ⟨⟨id,?_,?_,?_⟩⟩
  · intro l m r
    refine Prod.ext rfl ?_
    funext i
    simp only [id,sim,rule,LocalRule.compile,write,Term.eval_table]
    rfl
  · intro a
    refine Prod.ext rfl ?_
    funext i
    simp only [id,sim,rule,LocalRule.compile,write,Term.eval_table]
    rfl
  · intro s
    simp only [id,sim,rule,LocalRule.compile,ValueExpr.eval,Term.eval_table]
    rfl

theorem table_endpoint [Alphabet Γ] [Alphabet β] {domain : Word α → Prop}
    (P : PacketProducer q κ domain A) :
    PreservesRtEndpointOn A domain
      (((table number (Fusion.Initialization.C P) κ 4 A).speed (κ+q)).compile (β := β)) := by
  intro C w valid ne
  rw [Table.speed_trace _ _ _ _ _ (by omega),← (hom number _ κ 4 A C).some.trace_eq]
  by_cases small : w.length < 4
  · exact short 4 number A C w _ ne small
  · exact long 4 number A C w P valid (by omega) (by omega)

end CellularAutomata.UniformLocal.Packet
