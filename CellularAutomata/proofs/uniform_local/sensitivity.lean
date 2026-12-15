import CellularAutomata.proofs.uniform_local.program
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A fixed local program can test only boundedly many perturbations per operation

Compare one target with a family of variants. On fixed arguments, all but `k`
variants still perform the same operation, up to a relation on their states.
This property survives compilation, including branching on projected outputs
and static nesting. The bound does not depend on the target's state space.
-/

namespace CellularAutomata.UniformLocal

variable {ι input output source registers context : Type} {k l : ℕ}

/-- The exceptions may depend on the unperturbed arguments, not on the
variant's choice of related arguments. -/
def ExceptAtMost (k : ℕ) (P : ι → Prop) : Prop :=
  ∃ bad : Finset ι, bad.card ≤ k ∧ ∀ i ∉ bad, P i

namespace ExceptAtMost

variable {P Q : ι → Prop}

theorem all (h : ∀ i, P i) : ExceptAtMost k P :=
  ⟨∅, by simp, fun i _ => h i⟩

theorem mono (h : ExceptAtMost k P) (imp : ∀ i, P i → Q i) : ExceptAtMost k Q := by
  obtain ⟨bad, bound, good⟩ := h
  exact ⟨bad, bound, fun i hi => imp i (good i hi)⟩

theorem weaken (h : ExceptAtMost k P) (le : k ≤ l) : ExceptAtMost l P := by
  obtain ⟨bad, bound, good⟩ := h
  exact ⟨bad, bound.trans le, good⟩

theorem and (hp : ExceptAtMost k P) (hq : ExceptAtMost l Q) :
    ExceptAtMost (k+l) (fun i => P i ∧ Q i) := by
  classical
  obtain ⟨a, ha, pa⟩ := hp
  obtain ⟨b, hb, pb⟩ := hq
  refine ⟨a ∪ b, (Finset.card_union_le a b).trans (Nat.add_le_add ha hb), ?_⟩
  intro i hi
  rw [Finset.mem_union, not_or] at hi
  exact ⟨pa i hi.1, pb i hi.2⟩

theorem collect {α : Type} (s : Finset α) {cost : α → ℕ} {test : α → ι → Prop}
    (h : ∀ a, ExceptAtMost (cost a) (test a)) :
    ExceptAtMost (∑ a ∈ s, cost a) (fun i => ∀ a ∈ s, test a i) := by
  classical
  choose bad bound good using h
  refine ⟨s.biUnion bad, Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun a _ => bound a), ?_⟩
  intro i hi a ha
  exact good a i fun hin => hi (Finset.mem_biUnion.mpr ⟨a, ha, hin⟩)

theorem finite {α : Type} [Fintype α] {cost : α → ℕ} {test : α → ι → Prop}
    (h : ∀ a, ExceptAtMost (cost a) (test a)) :
    ExceptAtMost (∑ a, cost a) (fun i => ∀ a, test a i) :=
  (collect Finset.univ h).mono fun _ good a => good a (Finset.mem_univ a)

end ExceptAtMost

/-- A local bound on the number of detectable target changes. The relation
lets a wrapper use control and registers without identifying their types with
the original target states. -/
structure Sensitivity (C : CellAutomaton input output)
    (D : ι → CellAutomaton input output) (k : ℕ) where
  rel : ∀ i, C.Q → (D i).Q → Prop
  initial : ∀ a, ExceptAtMost k fun i => rel i (C.embed a) ((D i).embed a)
  step : ∀ a b c, ExceptAtMost k fun i => ∀ x y z,
    rel i a x → rel i b y → rel i c z → rel i (C.δ a b c) ((D i).δ x y z)
  readout : ∀ a, ExceptAtMost k fun i => ∀ x, rel i a x → C.project a = (D i).project x

mutual
  def StateExpr.cost (k : ℕ) : StateExpr input output registers context → ℕ
    | .register _ => 0
    | .embed v => v.cost k + k
    | .transition a b c => a.cost k + b.cost k + c.cost k + k
    | .branch test yes no => test.cost k + yes.cost k + no.cost k

  def ValueExpr.cost (k : ℕ) {α : Type} : ValueExpr input output registers context α → ℕ
    | .read _ => 0
    | .map _ v => v.cost k
    | .pair a b => a.cost k + b.cost k
    | .project s => s.cost k + k
end

namespace Sensitivity

variable {C : CellAutomaton input output} {D : ι → CellAutomaton input output}
    (h : Sensitivity C D k) (values : registers → C.Q) (env : context)

mutual
  theorem state (e : StateExpr input output registers context) :
      ExceptAtMost (e.cost k) fun i => ∀ other : registers → (D i).Q,
        (∀ r, h.rel i (values r) (other r)) →
        h.rel i (e.eval C values env) (e.eval (D i) other env) := by
    cases e with
    | register r =>
      show ExceptAtMost 0 _
      exact .all fun _ _ related => related r
    | embed v =>
      show ExceptAtMost (v.cost k + k) _
      apply ((value v).and (h.initial (v.eval C values env))).mono
      intro i good other related
      rw [StateExpr.eval, StateExpr.eval, ← good.1 other related]
      exact good.2
    | transition a b c =>
      show ExceptAtMost (a.cost k + b.cost k + c.cost k + k) _
      have args := ((state a).and (state b)).and (state c)
      apply (args.and (h.step (a.eval C values env) (b.eval C values env)
        (c.eval C values env))).mono
      rintro i ⟨⟨⟨ha, hb⟩, hc⟩, step⟩ other related
      exact step _ _ _ (ha other related) (hb other related) (hc other related)
    | branch test yes no =>
      show ExceptAtMost (test.cost k + yes.cost k + no.cost k) _
      apply (((value test).and (state yes)).and (state no)).mono
      rintro i ⟨⟨ht, hy⟩, hn⟩ other related
      rw [StateExpr.eval, StateExpr.eval, ht other related]
      split
      · exact hy other related
      · exact hn other related

  theorem value {α : Type} (e : ValueExpr input output registers context α) :
      ExceptAtMost (e.cost k) fun i => ∀ other : registers → (D i).Q,
        (∀ r, h.rel i (values r) (other r)) →
        e.eval C values env = e.eval (D i) other env := by
    cases e with
    | read _ =>
      show ExceptAtMost 0 _
      exact .all fun _ _ _ => rfl
    | map f v =>
      show ExceptAtMost (v.cost k) _
      exact (value v).mono fun _ hv other hr => congrArg f (hv other hr)
    | pair a b =>
      show ExceptAtMost (a.cost k + b.cost k) _
      exact ((value a).and (value b)).mono
        fun _ good other hr => Prod.ext (good.1 other hr) (good.2 other hr)
    | project s =>
      show ExceptAtMost (s.cost k + k) _
      exact ((state s).and (h.readout (s.eval C values env))).mono
        fun _ good other hr => good.2 _ (good.1 other hr)
end

end Sensitivity

def LocalRule.cost (rule : LocalRule source input output) (k : ℕ) : ℕ :=
  (∑ j, (rule.initialState j).cost k) +
    (rule.nextControl.cost k + ∑ j, (rule.nextState j).cost k) + rule.project.cost k

private def neighbors {α : Type} (a b c : α) (i : Fin 3) :=
  if i.val = 0 then a else if i.val = 1 then b else c

variable {C : CellAutomaton input output} {D : ι → CellAutomaton input output}

/-- Charge each register expression once. Equal control and pointwise related
registers are the invariant passed to the next wrapper. -/
def Sensitivity.wrap (h : Sensitivity C D k) (rule : LocalRule source input output) :
    Sensitivity (rule.compile C) (fun i => rule.compile (D i)) (rule.cost k) where
  rel i a x := a.1 = x.1 ∧ ∀ r, h.rel i (a.2 r) (x.2 r)
  initial a := by
    have good := ExceptAtMost.finite fun j => h.state Empty.elim a (rule.initialState j)
    apply (good.weaken (l := rule.cost k) (by unfold LocalRule.cost; omega)).mono
    intro i states
    exact ⟨rfl, fun j => states j Empty.elim (fun r => r.elim)⟩
  step a b c := by
    let controls := fun i => (neighbors a b c i).1
    let regs := fun j : Fin 3 × Fin rule.registers => (neighbors a b c j.1).2 j.2
    have good := (h.value regs controls rule.nextControl).and
      (ExceptAtMost.finite fun r => h.state regs controls (rule.nextState r))
    apply (good.weaken (l := rule.cost k) (by unfold LocalRule.cost; omega)).mono
    rintro i ⟨control, states⟩ x y z hx hy hz
    let others := fun j : Fin 3 × Fin rule.registers => (neighbors x y z j.1).2 j.2
    have eq : (fun j => (neighbors x y z j).1) = controls := by
      funext j
      unfold controls neighbors
      split_ifs
      · exact hx.1.symm
      · exact hy.1.symm
      · exact hz.1.symm
    have related : ∀ j, h.rel i (regs j) (others j) := by
      intro j
      unfold regs others neighbors
      split_ifs
      · exact hx.2 _
      · exact hy.2 _
      · exact hz.2 _
    change rule.nextControl.eval C regs controls =
        rule.nextControl.eval (D i) others (fun j => (neighbors x y z j).1) ∧
      ∀ r, h.rel i ((rule.nextState r).eval C regs controls)
        ((rule.nextState r).eval (D i) others (fun j => (neighbors x y z j).1))
    rw [eq]
    exact ⟨control others related, fun r => states r others related⟩
  readout a := by
    have good := h.value a.2 a.1 rule.project
    apply (good.weaken (l := rule.cost k) (by unfold LocalRule.cost; omega)).mono
    intro i project x related
    change rule.project.eval C a.2 a.1 = rule.project.eval (D i) x.2 x.1
    rw [← related.1]
    exact project x.2 related.2

def Program.cost {source input output : Type} : Program source input output → ℕ → ℕ
  | .target, k => k
  | .localRule rule, k => rule.cost k
  | .compose outer inner, k => outer.cost (inner.cost k)

noncomputable def Program.sensitivity {source input output : Type} {k : ℕ}
    {C : CellAutomaton input output} {D : ι → CellAutomaton input output}
    (program : Program source input output) (h : Sensitivity C D k) :
    Sensitivity (program.compile C) (fun i => program.compile (D i)) (program.cost k) := by
  induction program generalizing k with
  | target => exact h
  | localRule rule => exact h.wrap rule
  | compose outer inner outerIH innerIH =>
    show Sensitivity _ _ (outer.cost (inner.cost k))
    exact outerIH (innerIH h)

end CellularAutomata.UniformLocal
