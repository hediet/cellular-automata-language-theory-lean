import CellularAutomata.proofs.uniform_local.centered.composition
import CellularAutomata.proofs.uniform_local.speedup

/-!
# Center chains for speedup and speculation

Speedup needs the center copy only; its two auxiliary copies may move.
In a backward scan, *every* speculative register is a possible center.
-/

namespace CellularAutomata.UniformLocal

open CellAutomaton

namespace Table

variable {α β Γ : Type}

private def save (α : Type) : Table (Option α) (Option α) where
  Control := Unit
  Slot := Fin 3
  start a := ((),fun i => .leaf (.inl (if i.val = 0 then a else none)))
  step _ :=
    let reg := fun i j => Term.leaf (.inr (i,j))
    ((),fun i =>
      if i.val = 0 then .node (reg 0 0) (reg 1 0) (reg 2 0)
      else if i.val = 1 then .node (reg 0 1) (reg 1 1) (reg 1 0)
      else .node (reg 1 0) (reg 2 0) (reg 2 2))
  read _ := .node (.leaf (.inr 1)) (.leaf (.inr 0)) (.leaf (.inr 2))

private theorem save_centered : (save α).Centered := by
  refine ⟨fun i : Fin 3 => i = 0,fun _ => rfl,?_⟩
  rintro _ _ rfl
  exact ⟨rfl,rfl⟩

private theorem save_hom (C : CellAutomaton (Option α) β) :
    Nonempty (((save α).compile C).Hom ((saveOne α β).compile C)) := by
  refine ⟨⟨id,?_,fun _ => rfl,fun _ => rfl⟩⟩
  intro l m r
  refine Prod.ext rfl ?_
  funext i
  change Fin 3 at i
  fin_cases i <;> rfl

def speed (T : Table (Option α) (Option Γ)) : ℕ → Table (Option α) (Option Γ)
  | 0 => T
  | k+1 => (save α).comp (speed T k)

theorem Centered.speed {T : Table (Option α) (Option Γ)} (h : T.Centered) (k : ℕ) :
    (T.speed k).Centered := by
  induction k with
  | zero => exact h
  | succ _ ih => exact save_centered.comp ih

theorem speed_trace (T : Table (Option α) (Option Γ)) (C : CellAutomaton (Option Γ) β)
    (w : Word α) (k t : ℕ) (ready : w.length ≤ t+1) :
    ((T.speed k).compile C).trace w t = (T.compile C).trace w (t+k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [speed,← (comp_hom (T.speed k) C (save α)).some.trace_eq,
      ← (save_hom _).some.trace_eq,saveOne_trace _ _ _ ready,ih _ (by omega),
      show t+1+k = t+(k+1) by omega]

end Table

namespace Scan

variable {α Γ β : Type} [Alphabet α] {n : ℕ} [NeZero n]
  (M : FiniteStateTransducer α Γ) (number : M.Q ≃ Fin n)

def table : Table (Option α) (Option Γ) where
  Control := Option α
  Slot := Fin n
  start a := (a,fun i => .leaf (.inl (a.map (fun _ => M.f (number.symm i)))))
  step d := (d 2,fun i =>
    let center := M.δ? (number.symm i) (d 1)
    let left := M.δ? center (d 0)
    .node (.leaf (.inr (0,number left))) (.leaf (.inr (1,number center))) (.leaf (.inr (2,i))))
  read a := .leaf (.inr (number (M.δ? M.q0 a)))

theorem centered : (table M number).Centered :=
  ⟨fun _ => True,fun _ => trivial,fun _ _ _ => ⟨rfl,trivial⟩⟩

private theorem hom (C : CellAutomaton (Option Γ) β) :
    Nonempty (((table M number).compile C).Hom ((rule M number β).compile C)) := by
  refine ⟨⟨id,?_,fun _ => rfl,?_⟩⟩
  · intro l m r
    refine Prod.ext rfl ?_
    funext i
    simp only [id,rule,LocalRule.compile,StateExpr.eval,StateExpr.eval_select]
    rfl
  · intro s
    simp only [id,rule,LocalRule.compile,ValueExpr.eval,StateExpr.eval_select,StateExpr.eval]
    rfl

theorem table_endpoint [Alphabet Γ] [Alphabet β] :
    PreservesRtEndpointOn M.advice (fun _ => True) ((table M number).compile (β := β)) := by
  intro C w valid ne
  rw [← (hom M number C).some.trace_eq]
  exact endpoint M number β C w valid ne

end Scan
end CellularAutomata.UniformLocal
