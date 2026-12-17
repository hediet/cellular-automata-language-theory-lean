import CellularAutomata.proofs.uniform_local.prefixes

/-!
# Charging paths through opaque registers

Forbid the same target root in many experiments. In each experiment
the invariant also excludes one path to that root. Provided the bottom
nodes are distinct, a transition can break at most one invariant: all
other nodes on a path have a child already on it.

At an intermediate cut we may extend a path downwards unless some
register on the cut actually holds one of the newly forbidden terms.
-/

namespace CellularAutomata.UniformLocal

namespace Program

def slots {source input output : Type} : Program source input output → ℕ
  | .target => 1
  | .localRule r => r.registers
  | .compose outer inner => outer.slots * inner.slots

noncomputable def stored {source input output : Type} (p : Program source input output)
    (C : CellAutomaton input output) :
    (p.compile C).Q → Finset C.Q := by
  induction p with
  | target => exact fun a => {a}
  | localRule _ => exact fun a => Finset.univ.image a.2
  | compose outer inner ho hi => exact fun a => (ho (inner.compile C) a).biUnion (hi C)

theorem stored_size {source input output : Type} (p : Program source input output)
    (C : CellAutomaton input output)
    (s : (p.compile C).Q) : (p.stored C s).card ≤ p.slots := by
  induction p with
  | target => exact Finset.card_singleton _ |>.le
  | localRule rule =>
    change (Finset.univ.image s.2).card ≤ rule.registers
    exact Finset.card_image_le.trans (by simp)
  | compose outer inner ho hi =>
    change ((outer.stored (inner.compile C) s).biUnion (inner.stored C)).card ≤
      outer.slots * inner.slots
    apply (Finset.card_biUnion_le_card_mul _ _ inner.slots (fun x _ => hi C x)).trans
    exact Nat.mul_le_mul_right _ (ho _ _)

def Related {source input output : Type} (p : Program source input output)
    (C D : CellAutomaton input output)
    (r : C.Q → D.Q → Prop) : (p.compile C).Q → (p.compile D).Q → Prop := by
  induction p with
  | target => exact r
  | localRule _ => exact fun a b => a.1 = b.1 ∧ ∀ j, r (a.2 j) (b.2 j)
  | compose outer inner ho hi => exact ho (inner.compile C) (inner.compile D) (hi C D r)

variable {source input output : Type}

theorem related_iff {ι : Type} {C : CellAutomaton input output}
    {D : ι → CellAutomaton input output} {k : ℕ} (p : Program source input output)
    (h : Sensitivity C D k) (i : ι) :
    (p.sensitivity h).rel i = p.Related C (D i) (h.rel i) := by
  induction p generalizing k with
  | target | localRule => rfl
  | compose outer inner ho hi =>
    change (outer.sensitivity (inner.sensitivity h)).rel i = _
    rw [ho,hi]
    rfl

theorem Related.extend {p : Program source input output} {C D : CellAutomaton input output}
    {r s : C.Q → D.Q → Prop} {a : (p.compile C).Q} {b : (p.compile D).Q}
    (h : p.Related C D r a b)
    (extend : ∀ x ∈ p.stored C a, ∀ y, r x y → s x y) :
    p.Related C D s a b := by
  induction p with
  | target => exact extend _ (Finset.mem_singleton_self _) _ h
  | localRule rule =>
    exact ⟨h.1,fun j => extend _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) _ (h.2 j)⟩
  | compose outer inner ho hi =>
    apply ho h
    intro x hx y same
    exact hi same fun u hu => extend u (Finset.mem_biUnion.mpr ⟨x,hx,hu⟩)

end Program

namespace Probe

variable {α ι : Type} [DecidableEq α]

structure Paths (α ι : Type) where
  top : ι → Term α
  base : ι → Term α
  inj : Function.Injective base
  onPath : ι → Term α → Prop
  starts : ∀ i, onPath i (top i)
  leaf : ∀ i a, onPath i (.leaf a) → .leaf a = base i
  node : ∀ i l c r, onPath i (.node l c r) →
    .node l c r = base i ∨ onPath i l ∨ onPath i c ∨ onPath i r

variable (pool : Finset (Term α))

def avoids (P : Term α → Prop) (a b : Option ↥pool) : Prop :=
  a = b ∧ ∀ t : ↥pool, a = some t → ¬ P t.val

private theorem avoid_intern (F : Paths α ι) (i : ι) (t : Term α)
    (off : ¬ F.onPath i t) :
    avoids pool (F.onPath i) (intern pool none t) (intern pool (some (F.top i)) t) := by
  have ne : F.top i ≠ t := fun h => off (h ▸ F.starts i)
  by_cases ht : t ∈ pool
  · simp [avoids,intern,ht,ne]
    exact off
  · simp [avoids,intern,ht]

omit [DecidableEq α] in
private theorem at_most (F : Paths α ι) (t : Term α) :
    ExceptAtMost 1 (fun i => t ≠ F.base i) := by
  by_cases h : ∃ j, t = F.base j
  · obtain ⟨j,rfl⟩ := h
    exact ⟨{j},by simp,fun i hi eq => hi (Finset.mem_singleton.mpr (F.inj eq.symm))⟩
  exact ⟨∅,by simp,fun i _ he => h ⟨i,he⟩⟩

def paths (F : Paths α ι) :
    Sensitivity (ca pool none) (fun i => ca pool (some (F.top i))) 1 where
  rel i := avoids pool (F.onPath i)
  initial a := (at_most F (.leaf a)).mono fun i ne =>
    avoid_intern pool F i _ (fun hit => ne (F.leaf i a hit))
  step l c r := by
    change Option ↥pool at l c r
    cases l <;> cases c <;> cases r
    all_goals try
      exact .all (by
        rintro i x y z ⟨rfl,_⟩ ⟨rfl,_⟩ ⟨rfl,_⟩
        exact ⟨rfl,fun _ h => by contradiction⟩)
    rename_i l c r
    apply (at_most F (.node l.val c.val r.val)).mono
    rintro i ne x y z ⟨rfl,hl⟩ ⟨rfl,hc⟩ ⟨rfl,hr⟩
    apply avoid_intern pool F i (.node l.val c.val r.val)
    intro hit
    rcases F.node i _ _ _ hit with eq|left|center|right
    · exact ne eq
    · exact hl l rfl left
    · exact hc c rfl center
    · exact hr r rfl right
  readout _ := .all fun _ _ h => congrArg Option.isNone h.1

end Probe
end CellularAutomata.UniformLocal
