import CellularAutomata.proofs.uniform_local.correctness
import CellularAutomata.proofs.advice_theory.natural_weak_rt_closed

/-!
# Opaque programs induce the older state-space naturality witnesses

The program determines the state-space recipe. A target homomorphism
acts pointwise on its registers and leaves finite control unchanged.
Projected outputs agree, so even adaptive branches follow the same path.
-/

namespace CellularAutomata

open CellAutomaton

namespace UniformLocal

variable {source input output registers context : Type}

section Rule

variable {C D : CellAutomaton input output} (f : C.Hom D)
  (values : registers → C.Q) (env : context)

mutual
  theorem StateExpr.map_eval (e : StateExpr input output registers context) :
      f.onStates (e.eval C values env) = e.eval D (f.onStates ∘ values) env := by
    cases e with
    | register => rfl
    | embed v => rw [StateExpr.eval, StateExpr.eval, f.map_embed, v.map_eval]
    | transition l c r =>
      rw [StateExpr.eval, StateExpr.eval, f.map_δ, l.map_eval, c.map_eval, r.map_eval]
    | branch test yes no =>
      rw [StateExpr.eval, StateExpr.eval, test.map_eval]
      split
      · exact yes.map_eval
      · exact no.map_eval

  theorem ValueExpr.map_eval {α : Type} (e : ValueExpr input output registers context α) :
      e.eval C values env = e.eval D (f.onStates ∘ values) env := by
    cases e with
    | read => rfl
    | map _ v => rw [ValueExpr.eval, ValueExpr.eval, v.map_eval]
    | pair a b => rw [ValueExpr.eval, ValueExpr.eval, a.map_eval, b.map_eval]
    | project s => rw [ValueExpr.eval, ValueExpr.eval, ← s.map_eval, f.map_project]
end

def LocalRule.mapHom (r : LocalRule source input output) :
    (r.compile C).Hom (r.compile D) where
  onStates q := (q.1, f.onStates ∘ q.2)
  map_embed a := by
    refine Prod.ext rfl ?_
    funext i
    have empty : f.onStates ∘ (Empty.elim : Empty → C.Q) = Empty.elim := by
      funext i
      exact i.elim
    simpa only [empty] using! (r.initialState i).map_eval f Empty.elim a
  map_project q := (r.project.map_eval f q.2 q.1).symm
  map_δ l c right := by
    let lift := fun q : (r.compile C).Q => (q.1, f.onStates ∘ q.2)
    have neighbors (i : Fin 3) :
        (if i.val = 0 then lift l else if i.val = 1 then lift c else lift right) =
        lift (if i.val = 0 then l else if i.val = 1 then c else right) := by
      split_ifs <;> rfl
    change lift ((r.compile C).δ l c right) =
      (r.compile D).δ (lift l) (lift c) (lift right)
    simp only [LocalRule.compile, neighbors]
    refine Prod.ext (r.nextControl.map_eval f _ _) ?_
    funext i
    exact (r.nextState i).map_eval f _ _

end Rule

namespace Program

def shape {source input output : Type} : Program source input output → StateFunctor
  | .target => ⟨id, fun f => f⟩
  | .localRule r => ⟨fun X => r.Control × (Fin r.registers → X),
      fun f q => (q.1, f ∘ q.2)⟩
  | .compose outer wrapped => ⟨outer.shape.obj ∘ wrapped.shape.obj,
      fun f => outer.shape.map (wrapped.shape.map f)⟩

/-- Allow an arbitrary naming of target states so the outer wrapper can
use the inner one's coordinates without transporting a dependent equality. -/
def coordinates {source input output X : Type} (p : Program source input output) :
    (C : CellAutomaton input output) → (C.Q ≃ X) → ((p.compile C).Q ≃ p.shape.obj X) :=
  match p with
  | .target => fun _ name => name
  | .localRule r => fun _ name =>
    Equiv.prodCongr (Equiv.refl r.Control) (Equiv.arrowCongr (Equiv.refl (Fin r.registers)) name)
  | .compose outer wrapped => fun C name =>
    outer.coordinates (wrapped.compile C) (wrapped.coordinates C name)

theorem natural {X Y : Type} {C D : CellAutomaton input output} (f : C.Hom D)
    (p : Program source input output)
    (first : C.Q ≃ X) (second : D.Q ≃ Y) (g : X → Y)
    (square : ∀ x, second (f.onStates x) = g (first x)) :
    ∃ h : (p.compile C).Hom (p.compile D), ∀ x,
      p.coordinates D second (h.onStates x) = p.shape.map g (p.coordinates C first x) := by
  induction p generalizing X Y with
  | target => exact ⟨f, square⟩
  | localRule r =>
    refine ⟨r.mapHom f, fun q => Prod.ext rfl ?_⟩
    funext i
    exact square (q.2 i)
  | compose outer inner outerIH innerIH =>
    obtain ⟨h, commutes⟩ := innerIH f first second g square
    exact outerIH h (inner.coordinates C first) (inner.coordinates D second)
      (inner.shape.map g) commutes

end Program

variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

private def unpack (C : CA_rt α) (b : Bool) : (fix_empty b C).Q ≃ (C.Q × Bool) :=
  piFinTwoEquiv _

private def fixHom {C D : CA_rt α} {b d : Bool}
    (h : tCellAutomaton.Hom C D) (eq : d = b) :
    tCellAutomaton.Hom (fix_empty b C) (fix_empty d D) where
  onStates s := (unpack D d).symm (h.onStates (s 0), s 1)
  map_δ l c r := by
    funext i
    fin_cases i
    · exact h.map_δ (l 0) (c 0) (r 0)
    · rfl
  map_embed a := by
    funext i
    fin_cases i
    · exact h.map_embed a
    · rfl
  map_project s := by
    change (if s 1 = true then d else D.project (h.onStates (s 0))) =
      (if s 1 = true then b else C.project (s 0))
    rw [h.map_project, eq]

/-- The only extra state for the empty word is a fixed border bit. The
empty-word answer itself is preserved by every target homomorphism. -/
def Program.toNatural {A : Advice α Γ} (p : Program (Option α) (Option (α × Γ)) Bool)
    (correct : PreservesRtEndpointOn A.retainInput (fun _ => True) p.compile) :
    A.NaturalWeakRtClosed where
  map C := fix_empty (C.accepts []) (toRtCa (p.compile C.toCellAutomaton))
  spec C := by
    ext w
    rw [fix_empty_spec, Set.mem_setOf_eq]
    by_cases empty : w = []
    · simp [empty, Advice.annotate]
    · simp only [beq_iff_eq, empty, if_false, decide_eq_true_eq, CA_rt_L_iff]
      change (p.compile C.toCellAutomaton).trace w (w.length-1) = true ↔
        C.trace (A.retainInput w) ((A.retainInput w).length-1) = true
      rw [correct _ _ trivial empty, advice_len]
  F := ⟨fun X => p.shape.obj X × Bool, fun f => Prod.map (p.shape.map f) id⟩
  states C := (unpack _ _).trans
    (Equiv.prodCongr (p.coordinates C.toCellAutomaton (Equiv.refl _)) (Equiv.refl _))
  natural := by
    intro C D h
    obtain ⟨lift, commutes⟩ := p.natural h (Equiv.refl _) (Equiv.refl _) h.onStates
      (fun _ => rfl)
    exact ⟨fixHom lift (h.accepts_eq []), fun q => Prod.ext (commutes (q 0)) rfl⟩

end UniformLocal

noncomputable def Advice.IsUniformlyLocallySimulatable.toNatural
    {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}
    (h : A.IsUniformlyLocallySimulatable) : A.NaturalWeakRtClosed := by
  have simulation := h α id Bool
  rw [show A.lift id = A by apply advice_eq_iff; simp [Advice.lift]] at simulation
  exact simulation.choose.toNatural simulation.choose_spec

end CellularAutomata
