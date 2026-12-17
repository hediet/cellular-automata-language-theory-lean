import CellularAutomata.proofs.uniform_local.flatten.inline
import CellularAutomata.proofs.hom

/-!
# Normalizing a local implementation to a single rule

The control part of a nested initial state may already depend on projected
target values. A primitive initial control can only see the source letter.
Store that letter and defer decoding its control until first use (which
can be the readout itself). After one transition the control is explicit.
-/

namespace CellularAutomata.UniformLocal.Flat

variable {α β σ R X : Type} {B : Family α β σ β} (F : Layout B)

namespace Layout

abbrev Control := σ × Option F.Data
abbrev Ix := Fin (Fintype.card F.Slot)

noncomputable def code := Fintype.equivFin F.Slot

noncomputable def decode (C : CellAutomaton α β) (d : F.Control) (r : F.Ix → C.Q) :
    (B C).Q :=
  (F.coords C).symm (d.2.getD (F.coords C ((B C).embed d.1)).1,r ∘ F.code)

theorem decoded (h : Closed F) (env : X → F.Control) (reg : F.Ix → R) :
    Enc F (fun a : Args α β R X =>
      F.decode a.C (env a.env) (a.registers ∘ reg)) := by
  simp only [Enc,decode,Equiv.apply_symm_apply]
  have init := h.embed (R := R) (Value.read (fun x => (env x).1))
  exact ⟨((Value.read (fun x => (env x).2)).pair init.1).map (fun y => y.1.getD y.2),
    fun i => ⟨.register (reg (F.code i)),fun _ => rfl⟩⟩

end Layout

theorem rule [Alphabet σ] (h : Closed F) :
    ∃ r : LocalRule σ α β, ∀ C, Nonempty ((r.compile C).Hom (B C)) := by
  let controls := Fin 3 → F.Control
  let regs := Fin 3 × F.Ix
  let cell (i : Fin 3) (a : Args α β regs controls) :=
    F.decode a.C (a.env i) (fun j => a.registers (i,j))
  have present (i : Fin 3) : Enc F (cell i) :=
    F.decoded h (fun f : controls => f i) (fun j => (i,j))
  have init := h.embed (R := Empty) (Value.read (id : σ → σ))
  have step := h.step (present 0) (present 1) (present 2)
  have read := h.project (F.decoded h id id)
  choose start hstart using init.2
  obtain ⟨next,hnext⟩ := step.1
  choose update hupdate using step.2
  obtain ⟨out,hout⟩ := read
  let r : LocalRule σ α β :=
    { Control := F.Control
      registers := Fintype.card F.Slot
      initialControl := fun x => (x,none)
      initialState := fun i => start (F.code.symm i)
      nextControl := .map (fun x => (default,some x)) next
      nextState := fun i => update (F.code.symm i)
      project := out }
  refine ⟨r,fun C => ⟨⟨fun x => F.decode C x.1 x.2,?_,?_,?_⟩⟩⟩
  · intro l m u
    let a : Args α β regs controls :=
      ⟨C,fun j => (near l m u j.1).2 j.2,fun i => (near l m u i).1⟩
    apply (F.coords C).injective
    rw [Layout.decode,Equiv.apply_symm_apply]
    refine Prod.ext (hnext a) ?_
    funext i
    change (update (F.code.symm (F.code i))).eval C a.registers a.env = _
    rw [Equiv.symm_apply_apply]
    exact hupdate i a
  · intro x
    apply (F.coords C).injective
    rw [Layout.decode,Equiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    funext i
    change (start (F.code.symm (F.code i))).eval C Empty.elim x = _
    rw [Equiv.symm_apply_apply]
    exact hstart i ⟨C,Empty.elim,x⟩
  · intro x
    exact (hout ⟨C,x.2,x.1⟩).symm

end Flat

open Flat

theorem Program.flatten {σ α β : Type} [Alphabet σ] (p : Program σ α β) :
    ∃ r : LocalRule σ α β, ∀ C, Nonempty ((r.compile C).Hom (p.compile C)) := by
  obtain ⟨F,h⟩ := Local.wrap p (projected (id : β → β) (α := α))
  exact rule F h

end CellularAutomata.UniformLocal
