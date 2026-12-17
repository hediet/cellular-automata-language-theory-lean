import CellularAutomata.proofs.uniform_local.unlifted.graph
import CellularAutomata.proofs.uniform_local.mirror

/-!
# Opaque simulation without alphabet lifts is strictly weaker as a test

Already on a unary alphabet, a single projection-independent table for
all targets, an RT graph and stable expansion together do not suffice.
The obstruction appears with the very first independent binary label.
-/

namespace CellularAutomata

open UniformLocal CellAutomaton

variable {α Γ σ : Type} [Alphabet α] [Alphabet Γ] [Alphabet σ]

/-- A Boolean endpoint program retaining the input but not required to
handle any independent labels. -/
def Advice.HasPlainProgram (A : Advice α Γ) : Prop :=
  ∃ p : Program (Option α) (Option (α × Γ)) Bool,
    PreservesRtEndpointOn A.retainInput (fun _ => True) p.compile

namespace Advice

theorem IsUniformlyLocallySimulatable.plain {A : Advice α Γ}
    (h : A.IsUniformlyLocallySimulatable) : A.HasPlainProgram := by
  have same : A.lift id = A := advice_eq_iff (by simp [lift])
  simpa only [same,HasPlainProgram] using h α id Bool

omit [Alphabet α] [Alphabet Γ] in
theorem HasPlainProgram.restrict {A : Advice α Γ} (h : A.HasPlainProgram)
    (f : σ → α) (injective : Function.Injective f) : (A.lift f).HasPlainProgram := by
  obtain ⟨p,ok⟩ := h
  let g := fun x : α × Γ => (Function.invFun f x.1,x.2)
  refine ⟨(relabel Bool (Option.map f)).compose (p.compose (relabel Bool (Option.map g))),?_⟩
  intro C w _ ne
  have eq : (A.retainInput (w.map f)).map g = (A.lift f).retainInput w := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [g,lift,Function.leftInverse_invFun injective _]
  have step := ok ((relabel Bool (Option.map g)).compile C) (w.map f) trivial
    (by simpa using ne)
  rw [List.length_map] at step
  rw [Program.compile_compose,Program.compile_compose,Function.comp_apply,Function.comp_apply,
    trace_eq_comp,relabel_word,← trace_eq_comp,step,trace_eq_comp,relabel_word,eq]
  rfl

theorem HasPlainProgram.natural {A : Advice α Γ} (h : A.HasPlainProgram) :
    Nonempty A.NaturalWeakRtClosed := by
  obtain ⟨p,ok⟩ := h
  exact ⟨p.toNatural ok⟩

end Advice

namespace UniformLocal.Unlifted

theorem stable : StableExpansion marker := by
  apply stable_of_mirrors Unit (f := position) (shift := 1) (by decide : 1 < 3)
  intro n p hp
  unfold position at hp
  split at hp
  next yes =>
    obtain ⟨t,h⟩ := yes.choose_spec
    obtain ⟨e,i,lt,left,_,size⟩ := h.shape
    have := Option.some.inj hp
    exact ⟨e,i+1,size,Nat.pow_lt_pow_right (by decide) lt,by omega⟩
  contradiction

theorem no_menu : ¬SlopeMenu marker := by
  apply no_menu_of_mirrors (by decide : 1 < 3) (le_refl 1)
  rintro e (_|i) pos lt
  · omega
  rw [marked (r := 3^e-3^(i+1)) (t := 3^e-3^i)
    (by rw [List.length_replicate];exact window lt),List.length_replicate]

theorem plain : marker.HasPlainProgram := by
  obtain ⟨T,ok⟩ := compiler
  refine ⟨.localRule (T.rule Bool),?_⟩
  intro C w _ ne
  change ((T.rule Bool).compile C).trace w (w.length-1) = _
  rw [← (T.rule_hom C).some.trace_eq]
  exact ok Bool C w trivial ne

theorem not_uniform : ¬marker.IsUniformlyLocallySimulatable :=
  fun h => no_menu (.of_uniform h)

/-- Exact classification of the alphabet lifts on which even the Boolean
endpoint contract holds. -/
theorem lift_iff (π : σ → Unit) :
    (marker.lift π).HasPlainProgram ↔ Subsingleton σ := by
  refine ⟨fun h => ⟨fun a b => ?_⟩,fun h => plain.restrict π (fun _ _ _ => h.elim ..)⟩
  by_contra ne
  let f := fun x : Unit × Bool => if x.2 then a else b
  have inj : Function.Injective f := by
    rintro ⟨_,_|_⟩ ⟨_,_|_⟩ <;> simp [f,ne,Ne.symm ne]
  have same : (marker.lift π).lift f = marker.lift (Prod.fst : Unit × Bool → Unit) := by
    have eq : π ∘ f = Prod.fst := funext fun _ => Subsingleton.elim ..
    exact advice_eq_iff (by simp [Advice.lift,eq])
  have bad := h.restrict f inj
  rw [same] at bad
  obtain ⟨p,ok⟩ := bad
  exact no_menu (Frontier.menu p ok)

end UniformLocal.Unlifted
end CellularAutomata
