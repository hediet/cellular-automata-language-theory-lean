import CellularAutomata.proofs.uniform_local.centered.table

/-!
# Inlining centered compilers

Each outer register holds one complete inner cell. Its control moves to
finite control and the two register indices pair up. Following a center
chain in the resulting table follows both original chains.
-/

namespace CellularAutomata.UniformLocal.Table

open Flat (near)

variable {σ α β γ R S X : Type} (U : Table β γ)

abbrev Symbolic (S : Type) := U.Cell (Term (γ ⊕ S))

def beginCell (a : β) : U.Symbolic S :=
  U.map (Term.fill Empty.elim) (U.start a)

def advance (row : Fin 3 → U.Symbolic S) : U.Symbolic S :=
  U.map (Term.fill fun j => (row j.1).2 j.2) (U.step (fun i => (row i).1))

def finish (s : U.Symbolic S) := (U.read s.1).fill s.2

def expand (reg : R → U.Symbolic S) : Term (β ⊕ R) → U.Symbolic S
  | .leaf (.inl a) => U.beginCell a
  | .leaf (.inr i) => reg i
  | .node l m r => U.advance (near (expand reg l) (expand reg m) (expand reg r))

def interpret (C : CellAutomaton γ X) (v : S → C.Q) : U.Symbolic S → (U.compile C).Q :=
  U.map (Term.plug C v)

variable (C : CellAutomaton γ X) (v : S → C.Q)

theorem interpret_begin (a : β) :
    U.interpret C v (U.beginCell a) = (U.compile C).embed a := by
  refine Prod.ext rfl ?_
  funext i
  simp only [interpret,beginCell,map,compile,Function.comp_apply,Term.plug_fill]
  exact congrArg (fun f => Term.plug C f ((U.start a).2 i)) (funext fun i => i.elim)

theorem interpret_advance (row : Fin 3 → U.Symbolic S) :
    U.interpret C v (U.advance row) = U.update C (U.interpret C v ∘ row) := by
  refine Prod.ext rfl ?_
  funext i
  exact Term.plug_fill C v _ _

theorem interpret_finish (s : U.Symbolic S) :
    (U.finish s).plug C v = (U.read s.1).plug C (U.interpret C v s).2 :=
  Term.plug_fill C v _ _

theorem interpret_expand (reg : R → U.Symbolic S) (t : Term (β ⊕ R)) :
    U.interpret C v (U.expand reg t) =
      t.plug (U.compile C) (U.interpret C v ∘ reg) := by
  induction t with
  | leaf x => cases x with
    | inl a => exact U.interpret_begin C v a
    | inr => rfl
  | node l m r hl hm hr =>
    rw [expand,interpret_advance,Term.plug,← hl,← hm,← hr]
    change _ = U.update C (near _ _ _)
    rw [near_map (U.interpret C v)];rfl

variable (T : Table σ β)

private abbrev Stack (X : Type) :=
  (T.Control × (T.Slot → U.Control)) × ((T.Slot × U.Slot) → X)

private def inline (reg : R → U.Symbolic S) (s : T.Cell (Term (β ⊕ R))) :
    Stack U T (Term (γ ⊕ S)) :=
  let slots := fun i => U.expand reg (s.2 i)
  ((s.1,fun i => (slots i).1),fun j => (slots j.1).2 j.2)

def comp (T : Table σ β) (U : Table β γ) : Table σ γ where
  Control := T.Control × (T.Slot → U.Control)
  Slot := T.Slot × U.Slot
  start a := inline U T Empty.elim (T.start a)
  step d := inline U T (fun i => ((d i.1).2 i.2,fun j => .leaf (.inr (i.1,i.2,j))))
    (T.step (fun i => (d i).1))
  read d := U.finish (U.expand (fun i => (d.2 i,fun j => .leaf (.inr (i,j)))) (T.read d.1))

def unstack (s : (T.comp U).Cell C.Q) : (T.compile (U.compile C)).Q :=
  (s.1.1,fun i => (s.1.2 i,fun j => s.2 (i,j)))

private theorem interpret_inline (reg : R → U.Symbolic S) (s : T.Cell (Term (β ⊕ R))) :
    unstack U C T ((T.comp U).map (Term.plug C v) (inline U T reg s)) =
      T.map (Term.plug (U.compile C) (U.interpret C v ∘ reg)) s := by
  refine Prod.ext rfl ?_
  funext i
  exact U.interpret_expand C v reg (s.2 i)

theorem comp_hom : Nonempty (((T.comp U).compile C).Hom (T.compile (U.compile C))) := by
  refine ⟨⟨unstack U C T,?_,?_,?_⟩⟩
  · intro l m r
    change _ = T.update (U.compile C)
      (near (unstack U C T l) (unstack U C T m) (unstack U C T r))
    rw [near_map]
    exact interpret_inline U C _ T _ _
  · intro a
    refine (interpret_inline U C Empty.elim T Empty.elim (T.start a)).trans ?_
    have empty : U.interpret C (S := Empty) Empty.elim ∘ (Empty.elim : Empty → _) = Empty.elim :=
      funext fun i => i.elim
    rw [empty];rfl
  · intro s
    let reg (i : T.Slot) : U.Symbolic (T.Slot × U.Slot) :=
      (s.1.2 i,fun j => .leaf (.inr (i,j)))
    let t := T.read s.1.1
    change (U.compile C).project (t.plug (U.compile C) (unstack U C T s).2) =
      C.project ((U.finish (U.expand reg t)).plug C s.2)
    rw [interpret_finish]
    change _ = (U.compile C).project (U.interpret C s.2 (U.expand reg t))
    rw [interpret_expand];rfl

variable {U T} {P : U.Slot → Prop} {Q : T.Slot → Prop}

theorem Tracks.advance {F : S → Prop} (h : U.Tracks P) (row : Fin 3 → U.Symbolic S)
    (ok : ∀ j, P j → ((row 1).2 j).follows F) (i) (hi : P i) :
    ((U.advance row).2 i).follows F := by
  apply Term.follows_fill (h.step (fun i => (row i).1) i hi)
  rintro ⟨d,j⟩ ⟨eq,hj⟩
  change d = 1 at eq
  subst d
  exact ok j hj

theorem Tracks.expand {D : R → Prop} {F : S → Prop} (h : U.Tracks P)
    (reg : R → U.Symbolic S) (ok : ∀ j, D j → ∀ i, P i → ((reg j).2 i).follows F)
    {t : Term (β ⊕ R)} (ht : t.follows D) (i) (hi : P i) :
    ((U.expand reg t).2 i).follows F := by
  induction t generalizing i with
  | leaf x => cases x with
    | inl a => exact Term.closed ((U.start a).2 i)
    | inr j => exact ok j ht i hi
  | node _ _ _ _ ih _ =>
    rw [Table.expand]
    exact h.advance _ (fun j hj => ih ht j hj) i hi

theorem Centered.comp (outer : T.Centered) (inner : U.Centered) :
    (T.comp U).Centered := by
  obtain ⟨Q,h⟩ := outer
  obtain ⟨P,g⟩ := inner
  refine ⟨fun i => Q i.1 ∧ P i.2,?_,?_⟩
  · intro d
    apply Term.follows_fill (g.read _)
    refine g.expand _ ?_ (h.read d.1)
    exact fun _ hi _ hj => ⟨hi,hj⟩
  · intro d i hi
    refine g.expand _ ?_ (h.step (fun j => (d j).1) _ hi.1) _ hi.2
    exact fun _ hk _ hj => ⟨hk.1,hk.2,hj⟩

end CellularAutomata.UniformLocal.Table
