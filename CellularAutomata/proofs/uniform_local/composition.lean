import CellularAutomata.proofs.uniform_local.naturality
import CellularAutomata.proofs.advice_theory.time_advice_combinators

namespace CellularAutomata.Advice

open CellAutomaton

variable {α β γ : Type} [Alphabet α] [Alphabet β] [Alphabet γ]

/-- Each lift has a Boolean compiler, with a single extra border bit for
the empty word. No choice of a language-equivalent machine is needed. -/
noncomputable def IsUniformlyLocallySimulatable.toRtClosed {A : Advice α β}
    (h : A.IsUniformlyLocallySimulatable) : A.rt_closed := by
  intro σ _ π
  let witness := h σ π Bool
  exact (witness.choose.toNatural witness.choose_spec).weak_rt_closed

omit [Alphabet α] [Alphabet β] [Alphabet γ] in
private theorem combine {δ output : Type}
    {A : Advice α β} {B : Advice β γ} {result : Advice α δ} {valid : Word β → Prop}
    {first : UniformLocal.Program (Option α) (Option β) output}
    {second : UniformLocal.Program (Option β) (Option γ) output}
    (hfirst : PreservesRtEndpointOn A (fun _ => True) first.compile)
    (hsecond : PreservesRtEndpointOn B valid second.compile)
    (prepared : ∀ w, valid (A w)) (pack : γ → δ)
    (spec : ∀ w, (B (A w)).map pack = result w) :
    ∃ program : UniformLocal.Program (Option α) (Option δ) output,
      PreservesRtEndpointOn result (fun _ => True) program.compile := by
  let projection : Advice γ δ := ⟨List.map pack, by simp⟩
  let relabel := UniformLocal.relabel output (Option.map pack)
  have correct : PreservesRtEndpointOn projection (fun _ => True) relabel.compile :=
    fun target w _ _ => UniformLocal.relabel_word pack target w _ 0
  have eq : (A.compose B).compose projection = result := advice_eq_iff (funext spec)
  rw [← eq]
  exact ⟨(first.compose second).compose relabel,
    (hfirst.comp hsecond (fun w _ => prepared w)).comp correct (fun _ _ => trivial)⟩

omit [Alphabet α] [Alphabet γ] in
theorem retainInput_comp_map {σ : Type} [Alphabet σ]
    (A : Advice α β) (B : Advice β γ) (π : σ → α) (w : Word σ) :
    ((B.lift (β := σ × β) Prod.snd).retainInput ((A.lift π).retainInput w)).map
      (fun pair => (pair.1.1, pair.2)) = ((A.compose B).lift π).retainInput w := by
  let prepared := (A.lift π).retainInput w
  have track : prepared.map Prod.snd = A (w.map π) := retainInput_snd _ _
  change (prepared ⨂ B (prepared.map Prod.snd)).map _ = w ⨂ B (A (w.map π))
  rw [track]
  apply List.ext_getElem (by simp [prepared])
  intro i _ _
  simp [prepared, lift]

omit [Alphabet α] [Alphabet γ] in
theorem retainInput_zip_map {σ : Type} [Alphabet σ]
    (A : Advice α β) (B : Advice α γ) (π : σ → α) (w : Word σ) :
    ((B.lift (fun x : σ × β => π x.1)).retainInput ((A.lift π).retainInput w)).map
      (fun pair => (pair.1.1, pair.1.2, pair.2)) = ((A.zip B).lift π).retainInput w := by
  let forget := fun x : σ × β => π x.1
  let prepared := (A.lift π).retainInput w
  have raw : prepared.map forget = w.map π := calc
    prepared.map forget = (prepared.map Prod.fst).map π := (List.map_map ..).symm
    _ = w.map π := by rw [retainInput_fst]
  change (prepared ⨂ B (prepared.map forget)).map _ = w ⨂ (A (w.map π) ⨂ B (w.map π))
  rw [raw]
  apply List.ext_getElem (by simp [prepared])
  intro i _ _
  simp [prepared, lift]

/-- The second compiler need only work on the image of the first advice. -/
theorem IsUniformlyLocallySimulatable.compOn {A : Advice α β} {B : Advice β γ}
    {domain : Word β → Prop} (hA : A.IsUniformlyLocallySimulatable)
    (hB : B.IsUniformlyLocallySimulatableOn domain) (valid : ∀ w, domain (A w)) :
    (A.compose B).IsUniformlyLocallySimulatable := by
  intro σ _ π output _
  obtain ⟨_, first⟩ := hA σ π output
  obtain ⟨_, second⟩ := hB (σ × β) Prod.snd output
  apply combine first second _ _ (retainInput_comp_map A B π)
  intro w
  rw [retainInput_snd]
  exact valid (w.map π)

theorem IsUniformlyLocallySimulatable.comp {A : Advice α β} {B : Advice β γ}
    (hA : A.IsUniformlyLocallySimulatable) (hB : B.IsUniformlyLocallySimulatable) :
    (A.compose B).IsUniformlyLocallySimulatable :=
  hA.compOn hB (fun _ => trivial)

/-- The second lift reads the original letters rather than the first output. -/
theorem IsUniformlyLocallySimulatable.zip {A : Advice α β} {B : Advice α γ}
    (hA : A.IsUniformlyLocallySimulatable) (hB : B.IsUniformlyLocallySimulatable) :
    (A.zip B).IsUniformlyLocallySimulatable := by
  intro σ _ π output _
  obtain ⟨_, first⟩ := hA σ π output
  obtain ⟨_, second⟩ := hB (σ × β) (fun x => π x.1) output
  exact combine first second (fun _ => trivial) _ (retainInput_zip_map A B π)

end CellularAutomata.Advice
