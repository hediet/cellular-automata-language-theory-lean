import CellularAutomata.proofs.uniform_local.queries.record
import CellularAutomata.proofs.uniform_local.flatten.boolean

/-!
# Every uniform compiler generates the exact target term

The table is fixed, independently of both word and consumer. If it
missed one required term, the target accepting exactly that term and
the constant-false target would have the very same compiled answer.
This argument does not assume a final, nonadaptive projection.
-/

namespace CellularAutomata
namespace UniformLocal

open CellAutomaton

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}

def Table.Covers (T : Table (Option α) (Option Γ)) (A : Advice α Γ) : Prop :=
  ∀ w, w ≠ [] → ∃ t p, t + Int.natAbs p < w.length ∧
    ∃ i, ((T.run w t p).2 i).close = root (A w)

namespace Queries

theorem hit (r : LocalRule (Option α) (Option Γ) Bool)
    {domain : Word α → Prop} (ok : PreservesRtEndpointOn A domain r.compile)
    (w : Word α) (hw : domain w) (ne : w ≠ []) :
    ∃ t p, t + Int.natAbs p < w.length ∧
      ∃ j : Index r, (((table r).run w t p).2 (.inr j)).close = root (A w) := by
  have pos := List.length_pos_of_ne_nil ne
  have live : A w ≠ [] := List.ne_nil_of_length_pos (by rwa [advice_len])
  let answer := (value (((table r).run w (w.length-1) 0).1) r.project).result
  have same (C : CellAutomaton (Option Γ) Bool)
      (miss : ∀ t p, t + Int.natAbs p < w.length → ∀ j : Index r,
        C.project ((((table r).run w t p).2 (.inr j)).close.eval C) = false) :
      C.project ((root (A w)).eval C) = answer := by
    rw [eval_root C _ live,advice_len,← ok C w hw ne]
    apply fallback
    intro t p inside j
    rw [← Table.interpret_run]
    have m := miss t p (by omega) j
    rw [Term.eval_close] at m
    exact m
  obtain ⟨C,accept⟩ := Probe.singleton (root (A w))
  have zero := same (C.map_project fun _ => false) (fun _ _ _ _ => rfl)
  by_contra! missing
  have one := same C fun t p inside j =>
    Bool.eq_false_iff.mpr fun h => missing _ _ inside j ((accept _).mp h)
  exact Bool.false_ne_true (zero.trans (one.symm.trans ((accept _).mpr rfl)))

theorem covers (r : LocalRule (Option α) (Option Γ) Bool)
    (ok : PreservesRtEndpointOn A (fun _ => True) r.compile) : (table r).Covers A := by
  intro w ne
  obtain ⟨t,p,inside,j,eq⟩ := hit r ok w trivial ne
  exact ⟨t,p,inside,.inr j,eq⟩

end Queries

theorem Program.cover (p : Program (Option α) (Option Γ) Bool)
    (ok : PreservesRtEndpointOn A (fun _ => True) p.compile) :
    ∃ T : Table (Option α) (Option Γ), T.Covers A := by
  obtain ⟨r,hom⟩ := p.flatten
  refine ⟨_,Queries.covers r ?_⟩
  intro C w h ne
  rw [← (hom C).some.trace_eq]
  exact ok C w h ne

end UniformLocal

open UniformLocal

theorem Advice.IsUniformlyLocallySimulatable.cover
    {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}
    (h : A.IsUniformlyLocallySimulatable) :
    ∃ T : Table (Option α) (Option Γ), T.Covers A := by
  obtain ⟨p,ok⟩ := h α id Bool
  let drop := relabel Bool (Option.map (Prod.snd : α × Γ → Γ))
  apply (p.compose drop).cover
  intro C w _ ne
  rw [Program.compile_compose,Function.comp_apply,ok _ w trivial ne,CellAutomaton.trace_eq_comp,
    relabel_word,Advice.retainInput_snd]
  simp [Advice.lift,CellAutomaton.trace_eq_comp]

end CellularAutomata
