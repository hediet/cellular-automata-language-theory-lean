import CellularAutomata.proofs.uniform_local.program
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# Expressions over a single opaque state space

A nested state is a finite control value and a finite array of opaque
states. To inline a wrapper, represent each coordinate by an expression
over the *original* target. The context and the intermediate input types
need not be finite.
-/

namespace CellularAutomata.UniformLocal.Flat

variable {α β R X σ τ γ δ : Type}

structure Args (α β R X : Type) where
  C : CellAutomaton α β
  registers : R → C.Q
  env : X

def Value (f : Args α β R X → γ) : Prop :=
  ∃ e : ValueExpr α β R X γ, ∀ a, e.eval a.C a.registers a.env = f a

def State (f : (a : Args α β R X) → a.C.Q) : Prop :=
  ∃ e : StateExpr α β R X, ∀ a, e.eval a.C a.registers a.env = f a

namespace Value

variable {f : Args α β R X → γ} {g : Args α β R X → δ}

theorem read (p : X → γ) : Value (fun a : Args α β R X => p a.env) :=
  ⟨.read p,fun _ => rfl⟩

theorem map (h : Value f) (p : γ → δ) : Value (fun a => p (f a)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨.map p e,fun a => congrArg p (he a)⟩

theorem pair (h : Value f) (k : Value g) : Value (fun a => (f a,g a)) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := k
  exact ⟨.pair e d,fun a => Prod.ext (he a) (hd a)⟩

theorem tuple {ι : Type} [Fintype ι] {D : ι → Type}
    (p : Args α β R X → (i : ι) → D i)
    (h : ∀ i, Value (fun a => p a i)) : Value p := by
  classical
  have restrict (s : Finset ι) : Value (fun a => fun i : ↥s => p a i.val) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨.read (fun _ i => False.elim (Finset.notMem_empty i.val i.property)),?_⟩
      intro a
      funext i
      exact False.elim (Finset.notMem_empty i.val i.property)
    | @insert i s _ ih =>
      let extend := fun (x : D i × ((j : ↥s) → D j.val)) (j : ↥(insert i s)) =>
        if h : j.val = i then h.symm ▸ x.1
        else x.2 ⟨j.val,(Finset.mem_insert.mp j.property).resolve_left h⟩
      have eq : (fun a => extend (p a i,fun j => p a j.val)) =
          (fun a => fun j : ↥(insert i s) => p a j.val) := by
        funext a j
        obtain ⟨j,hj⟩ := j
        dsimp only [extend]
        split
        next eq => cases eq;rfl
        · rfl
      exact eq ▸ ((h i).pair ih).map extend
  exact (restrict Finset.univ).map (fun v i => v ⟨i,Finset.mem_univ _⟩)

theorem test {t : Args α β R X → Bool} {g : Args α β R X → γ}
    (c : Value t) (yes : Value f) (no : Value g) :
    Value (fun a => if t a then f a else g a) :=
  (c.pair (yes.pair no)).map (fun z => if z.1 then z.2.1 else z.2.2)

end Value

theorem State.test {t : Args α β R X → Bool} {f g : (a : Args α β R X) → a.C.Q}
    (c : Value t) (yes : State f) (no : State g) :
    State (fun a => if t a then f a else g a) := by
  obtain ⟨x,hx⟩ := c
  obtain ⟨y,hy⟩ := yes
  obtain ⟨z,hz⟩ := no
  exact ⟨.branch x y z,fun a => by rw [StateExpr.eval,hx,hy,hz]⟩

abbrev Family (α β σ τ : Type) := CellAutomaton α β → CellAutomaton σ τ

structure Layout (B : Family α β σ τ) where
  Data : Type
  [alphabet : Alphabet Data]
  Slot : Type
  [finite : Fintype Slot]
  coords : ∀ C, (B C).Q ≃ Data × (Slot → C.Q)

attribute [instance] Layout.alphabet Layout.finite

variable {B : Family α β σ τ} {F : Layout B}

abbrev Cell (B : Family α β σ τ) (R X : Type) :=
  (a : Args α β R X) → (B a.C).Q

def Enc (F : Layout B) (f : Cell B R X) :=
  Value (fun a => (F.coords a.C (f a)).1) ∧
    ∀ i, State (fun a => (F.coords a.C (f a)).2 i)

theorem Enc.test {t : Args α β R X → Bool} {f g : Cell B R X}
    (c : Value t) (yes : Enc F f) (no : Enc F g) :
    Enc F (fun a => if t a then f a else g a) := by
  constructor
  · convert Value.test c yes.1 no.1 using 1
    funext a
    dsimp only
    split <;> rfl
  · intro i
    convert State.test c (yes.2 i) (no.2 i) using 1
    funext a
    dsimp only
    split <;> rfl

structure Closed (F : Layout B) : Prop where
  embed : ∀ {R X : Type} {v : Args α β R X → σ}, Value v →
    Enc F (fun a => (B a.C).embed (v a))
  step : ∀ {R X : Type} {l c r : Cell B R X}, Enc F l → Enc F c → Enc F r →
    Enc F (fun a => (B a.C).δ (l a) (c a) (r a))
  project : ∀ {R X : Type} {s : Cell B R X}, Enc F s →
    Value (fun a => (B a.C).project (s a))

def Local (B : Family α β σ τ) : Prop := ∃ F : Layout B, Closed F

theorem projected (p : β → τ) :
    Local (fun C : CellAutomaton α β => C.map_project p) := by
  let F : Layout (fun C : CellAutomaton α β => C.map_project p) :=
    { Data := Unit, Slot := Unit
      coords C := ⟨fun q => ((),fun _ => q),fun x => x.2 (),fun _ => rfl,fun _ => rfl⟩ }
  refine ⟨F,⟨?_,?_,?_⟩⟩
  · rintro R X v ⟨e,he⟩
    exact ⟨Value.read (fun _ => ()),fun _ => ⟨.embed e,fun a => congrArg a.C.embed (he a)⟩⟩
  · intro R X l c r hl hc hr
    obtain ⟨el,le⟩ := hl.2 ()
    obtain ⟨ec,ce⟩ := hc.2 ()
    obtain ⟨er,re⟩ := hr.2 ()
    refine ⟨Value.read (fun _ => ()),fun _ => ⟨.transition el ec er,?_⟩⟩
    intro a
    rw [StateExpr.eval,le,ce,re]
    rfl
  · intro R X s hs
    obtain ⟨e,he⟩ := hs.2 ()
    exact ⟨.map p (.project e),fun a => congrArg (p ∘ a.C.project) (he a)⟩

end CellularAutomata.UniformLocal.Flat
