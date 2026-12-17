import CellularAutomata.proofs.uniform_local.flatten.expressible

/-! # Inlining one wrapper, including adaptive projection tests -/

namespace CellularAutomata.UniformLocal.Flat

variable {α β R X σ τ γ ι Y : Type} {B : Family α β σ τ} {F : Layout B}

namespace Closed

variable (h : Closed F) {slots : ι → Cell B R X} {ctx : Args α β R X → Y}

include h in
mutual
  theorem state (regs : ∀ i, Enc F (slots i)) (env : Value ctx) (e : StateExpr σ τ ι Y) :
      Enc F (fun a => e.eval (B a.C) (fun i => slots i a) (ctx a)) := by
    cases e with
    | register i => exact regs i
    | embed v => exact h.embed (value regs env v)
    | transition l c r => exact h.step (state regs env l) (state regs env c) (state regs env r)
    | branch t l r => exact Enc.test (value regs env t) (state regs env l) (state regs env r)

  theorem value {δ : Type} (regs : ∀ i, Enc F (slots i)) (env : Value ctx)
      (e : ValueExpr σ τ ι Y δ) :
      Value (fun a => e.eval (B a.C) (fun i => slots i a) (ctx a)) := by
    cases e with
    | read f => exact env.map f
    | map f x => exact (value regs env x).map f
    | pair x y => exact (value regs env x).pair (value regs env y)
    | project s => exact h.project (state regs env s)
end

end Closed

variable (F) (rule : LocalRule γ σ τ)

def layer : Layout (fun C => rule.compile (B C)) where
  Data := rule.Control × (Fin rule.registers → F.Data)
  Slot := Fin rule.registers × F.Slot
  coords C := {
    toFun x := ((x.1,fun i => (F.coords C (x.2 i)).1),fun i => (F.coords C (x.2 i.1)).2 i.2)
    invFun x := (x.1.1,fun i => (F.coords C).symm (x.1.2 i,fun j => x.2 (i,j)))
    left_inv x := by simp
    right_inv x := by simp
  }

private theorem layer_enc {f : Cell (fun C => rule.compile (B C)) R X} :
    Enc (layer F rule) f ↔
      Value (fun a => (f a).1) ∧ ∀ i, Enc F (fun a => (f a).2 i) := by
  constructor
  · rintro ⟨v,s⟩
    exact ⟨v.map Prod.fst,fun i => ⟨v.map (fun y => y.2 i),fun j => s (i,j)⟩⟩
  · rintro ⟨v,s⟩
    exact ⟨v.pair (Value.tuple (fun a i => (F.coords a.C ((f a).2 i)).1)
      (fun i => (s i).1)),fun j => (s j.1).2 j.2⟩

def near {D : Type} (l c r : D) (i : Fin 3) :=
  if i.val = 0 then l else if i.val = 1 then c else r

theorem layer_closed (h : Closed F) : Closed (layer F rule) := by
  constructor
  · intro R X v hv
    apply (layer_enc F rule).mpr
    refine ⟨hv.map rule.initialControl,fun i => ?_⟩
    let states : Empty → Cell B R X := fun i _ => Empty.elim i
    exact h.state (slots := states) (fun i => i.elim) hv (rule.initialState i)
  · intro R X l c r hl hc hr
    let cells := fun i a => near (l a) (c a) (r a) i
    have enc (i : Fin 3) : Enc (layer F rule) (cells i) := by
      unfold cells near
      split_ifs <;> assumption
    let control := fun a i => (cells i a).1
    let slots := fun (j : Fin 3 × Fin rule.registers) a => (cells j.1 a).2 j.2
    have env : Value control :=
      Value.tuple _ fun i => ((layer_enc F rule).mp (enc i)).1
    have regs (j) : Enc F (slots j) :=
      ((layer_enc F rule).mp (enc j.1)).2 j.2
    exact (layer_enc F rule).mpr ⟨h.value regs env rule.nextControl,
      fun i => h.state regs env (rule.nextState i)⟩
  · intro R X s hs
    obtain ⟨env,regs⟩ := (layer_enc F rule).mp hs
    exact h.value regs env rule.project

theorem Local.wrap (p : Program γ σ τ) (h : Local B) :
    Local (fun C => p.compile (B C)) := by
  induction p with
  | target => exact h
  | localRule rule =>
    obtain ⟨G,g⟩ := h
    exact ⟨_,layer_closed G rule g⟩
  | compose _ _ outer inner => exact outer (inner h)

end CellularAutomata.UniformLocal.Flat
