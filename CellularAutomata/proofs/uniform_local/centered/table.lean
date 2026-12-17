import CellularAutomata.proofs.uniform_local.flatten.inline
import CellularAutomata.proofs.uniform_local.packing
import CellularAutomata.proofs.hom

/-!
# A stationary center chain in a local compiler

The finite control selects ternary terms without consulting the target's
projection. A term can do several target steps or none. Only the chain
obtained by following the middle argument of each step is constrained:
from the result it must always return to a designated register of the
same physical cell, or end in an embedding. Neither side tree is restricted.
-/

namespace CellularAutomata.UniformLocal

namespace Term

variable {α β R S : Type}

def follows (P : R → Prop) : Term (α ⊕ R) → Prop
  | .leaf (.inl _) => True
  | .leaf (.inr i) => P i
  | .node _ m _ => follows P m

def fill (f : R → Term (α ⊕ S)) : Term (α ⊕ R) → Term (α ⊕ S)
  | .leaf (.inl a) => .leaf (.inl a)
  | .leaf (.inr i) => f i
  | .node l m r => .node (fill f l) (fill f m) (fill f r)

theorem plug_fill (C : CellAutomaton α β) (v : S → C.Q) (f : R → Term (α ⊕ S))
    (t : Term (α ⊕ R)) :
    plug C v (t.fill f) = plug C (fun i => plug C v (f i)) t := by
  induction t with
  | leaf x => cases x <;> rfl
  | node l m r hl hm hr => rw [fill,plug,hl,hm,hr,plug]

theorem follows_fill {P : R → Prop} {Q : S → Prop} {t : Term (α ⊕ R)}
    (h : t.follows P) {f : R → Term (α ⊕ S)} (ok : ∀ i, P i → (f i).follows Q) :
    (t.fill f).follows Q := by
  induction t with
  | leaf x => cases x with
    | inl => trivial
    | inr i => exact ok i h
  | node _ _ _ _ ih _ => exact ih h

theorem closed {P : R → Prop} (t : Term (α ⊕ Empty)) :
    (t.fill (S := R) Empty.elim).follows P := by
  induction t with
  | leaf x => cases x with
    | inl => trivial
    | inr i => exact i.elim
  | node _ _ _ _ ih _ => exact ih

end Term

structure Table (source input : Type) where
  Control : Type
  [control : Alphabet Control]
  Slot : Type
  [slots : Alphabet Slot]
  start : source → Control × (Slot → Term (input ⊕ Empty))
  step : (Fin 3 → Control) → Control × (Slot → Term (input ⊕ (Fin 3 × Slot)))
  read : Control → Term (input ⊕ Slot)

attribute [instance] Table.control Table.slots

namespace Table

open Flat (near)

variable {σ α β X Y : Type} (T : Table σ α)

structure Tracks (P : T.Slot → Prop) : Prop where
  read : ∀ d, (T.read d).follows P
  step : ∀ d i, P i → ((T.step d).2 i).follows (fun j => j.1 = 1 ∧ P j.2)

def Centered := ∃ P, T.Tracks P

abbrev Cell (X : Type) := T.Control × (T.Slot → X)

def map (f : X → Y) (s : T.Cell X) : T.Cell Y := (s.1,f ∘ s.2)

theorem near_map (f : X → Y) (l m r : X) :
    near (f l) (f m) (f r) = fun i => f (near l m r i) := by
  funext i
  unfold near
  split_ifs <;> rfl

def update (C : CellAutomaton α β) (row : Fin 3 → T.Cell C.Q) : T.Cell C.Q :=
  T.map (Term.plug C (fun j => (row j.1).2 j.2)) (T.step (fun i => (row i).1))

def compile (C : CellAutomaton α β) : CellAutomaton σ β where
  Q := T.Cell C.Q
  embed a := T.map (Term.plug C Empty.elim) (T.start a)
  δ l m r := T.update C (near l m r)
  project s := C.project ((T.read s.1).plug C s.2)

noncomputable def rule [Alphabet σ] (β : Type) : LocalRule σ α β :=
  let code := Fintype.equivFin T.Slot
  { Control := T.Control
    registers := Fintype.card T.Slot
    initialControl := fun a => (T.start a).1
    initialState := fun i => Term.table (fun a => (T.start a).2 (code.symm i))
    nextControl := .read (fun d => (T.step d).1)
    nextState := fun i => Term.table fun d =>
      ((T.step d).2 (code.symm i)).fill fun j => .leaf (.inr (j.1,code j.2))
    project := .project (Term.table fun d =>
      (T.read d).fill fun i => .leaf (.inr (code i))) }

/-- These are literal opaque-register rules, with the same radius and clock. -/
theorem rule_hom [Alphabet σ] (C : CellAutomaton α β) :
    Nonempty (((T.rule β).compile C).Hom (T.compile C)) := by
  let code := Fintype.equivFin T.Slot
  let decode := fun s : ((T.rule β).compile C).Q => (s.1,s.2 ∘ code)
  refine ⟨⟨decode,?_,?_,?_⟩⟩
  · intro l m r
    change _ = T.update C (near (decode l) (decode m) (decode r))
    rw [near_map]
    refine Prod.ext rfl ?_
    funext i
    simp only [decode,rule,LocalRule.compile,Function.comp_apply,Term.eval_table,Term.plug_fill,
      code,Equiv.symm_apply_apply,Term.plug]
    rfl
  · intro a
    refine Prod.ext rfl ?_
    funext i
    simp only [decode,rule,LocalRule.compile,Function.comp_apply,Term.eval_table,code,Equiv.symm_apply_apply]
    rfl
  · intro s
    simp only [rule,LocalRule.compile,ValueExpr.eval,Term.eval_table,Term.plug_fill,Term.plug]
    rfl

end Table
end CellularAutomata.UniformLocal
