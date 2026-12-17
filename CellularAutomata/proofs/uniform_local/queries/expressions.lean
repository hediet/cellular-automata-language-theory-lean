import CellularAutomata.proofs.uniform_local.centered.table

/-!
# Running a Boolean wrapper with every answer set to false

Keep the actual requests, including those in embedded symbols and in
branch tests. A branch only contributes the requests in the chosen arm.
The resulting terms still have holes for the incoming registers.
-/

namespace CellularAutomata.UniformLocal.Queries

variable {α R X : Type}

abbrev Open (α R : Type) := Term (α ⊕ R)

structure Log (α R Y : Type) where
  result : Y
  tests : List (Open α R)

mutual
  def state (x : X) : StateExpr α Bool R X → Log α R (Open α R)
    | .register i => ⟨.leaf (.inr i),[]⟩
    | .embed v =>
      let a := value x v
      ⟨.leaf (.inl a.result),a.tests⟩
    | .transition l m r =>
      let a := state x l
      let b := state x m
      let c := state x r
      ⟨.node a.result b.result c.result,a.tests ++ b.tests ++ c.tests⟩
    | .branch v y n =>
      let a := value x v
      let b := if a.result then state x y else state x n
      ⟨b.result,a.tests ++ b.tests⟩

  def value (x : X) {Y : Type} : ValueExpr α Bool R X Y → Log α R Y
    | .read f => ⟨f x,[]⟩
    | .map f e =>
      let a := value x e
      ⟨f a.result,a.tests⟩
    | .pair l r =>
      let a := value x l
      let b := value x r
      ⟨(a.result,b.result),a.tests ++ b.tests⟩
    | .project e =>
      let a := state x e
      ⟨false,a.result :: a.tests⟩
end

variable (C : CellAutomaton α Bool) (v : R → C.Q) (x : X)

def Quiet (ts : List (Open α R)) := ∀ t ∈ ts, C.project (t.plug C v) = false

theorem quiet_append (a b : List (Open α R)) :
    Quiet C v (a ++ b) ↔ Quiet C v a ∧ Quiet C v b := by
  simp only [Quiet,List.forall_mem_append]

mutual
  theorem state_eq (e : StateExpr α Bool R X) (h : Quiet C v (state x e).tests) :
      e.eval C v x = (state x e).result.plug C v := by
    cases e with
    | register i => rfl
    | embed a =>
      rw [StateExpr.eval,value_eq a h];rfl
    | transition l m r =>
      simp only [state,quiet_append] at h
      rw [StateExpr.eval,state_eq l h.1.1,state_eq m h.1.2,state_eq r h.2]
      rfl
    | branch a y n =>
      simp only [state,quiet_append] at h
      rw [StateExpr.eval,value_eq a h.1,state]
      dsimp only
      split
      next eq => exact state_eq y (by simpa only [eq,ite_true] using h.2)
      next eq => exact state_eq n (by simpa only [ite_eq_right eq] using h.2)

  theorem value_eq {Y : Type} (e : ValueExpr α Bool R X Y) (h : Quiet C v (value x e).tests) :
      e.eval C v x = (value x e).result := by
    cases e with
    | read f => rfl
    | map f a => exact congrArg f (value_eq a h)
    | pair a b =>
      simp only [value,quiet_append] at h
      exact Prod.ext (value_eq a h.1) (value_eq b h.2)
    | project a =>
      simp only [value,Quiet,List.forall_mem_cons] at h
      rw [ValueExpr.eval,state_eq a h.2]
      exact h.1
end

end CellularAutomata.UniformLocal.Queries
