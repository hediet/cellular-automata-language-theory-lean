import CellularAutomata.proofs.uniform_local.flatten.rule
import CellularAutomata.proofs.uniform_local.correctness

/-!
# Boolean output suffices, with one local rule

Use the same Boolean compiler for each singleton test of a target output.
These copies can have different controls: every projection seen inside a
copy answers that copy's test. The wrapper is inlined before reading the
combined answer.
-/

namespace CellularAutomata.UniformLocal.Flat

variable {α β σ τ ι R X : Type} [Alphabet ι]
  (B : ι → Family α β σ τ) (decode : (ι → τ) → β)

def bundle : Family α β σ β := fun C => {
  Q := (i : ι) → (B i C).Q
  embed x i := (B i C).embed x
  δ l m r i := (B i C).δ (l i) (m i) (r i)
  project x := decode (fun i => (B i C).project (x i))
}

theorem bundle_trace (C : CellAutomaton α β) (w : Config σ) (t : ℕ) :
    (bundle B decode C).trace w t = decode (fun i => (B i C).trace w t) := by
  have run (i : ι) (s : ℕ) (p : ℤ) :
      (bundle B decode C).nextt w s p i = (B i C).nextt w s p := by
    induction s generalizing p with
    | zero => rfl
    | succ s ih =>
      rw [CellAutomaton.nextt_succ,CellAutomaton.next_apply,
          CellAutomaton.nextt_succ,CellAutomaton.next_apply]
      let row := (bundle B decode C).nextt w s
      change (B i C).δ (row (p-1) i) (row p i) (row (p+1) i) = _
      unfold row
      rw [ih,ih,ih]
  exact congrArg decode (funext fun i => congrArg (B i C).project (run i t 0))

def packed (F : ∀ i, Layout (B i)) : Layout (bundle B decode) where
  Data := ∀ i, (F i).Data
  Slot := Σ i, (F i).Slot
  coords C := {
    toFun x := (fun i => ((F i).coords C (x i)).1,
      fun j => ((F j.1).coords C (x j.1)).2 j.2)
    invFun x := fun i => ((F i).coords C).symm (x.1 i,fun j => x.2 ⟨i,j⟩)
    left_inv x := by simp
    right_inv x := by simp
  }

private theorem packed_enc (F : ∀ i, Layout (B i)) {f : Cell (bundle B decode) R X} :
    Enc (packed B decode F) f ↔ ∀ i, Enc (F i) (fun a => f a i) := by
  constructor
  · rintro ⟨v,s⟩ i
    exact ⟨v.map (fun x => x i),fun j => s ⟨i,j⟩⟩
  · intro enc
    exact ⟨Value.tuple (fun a i => ((F i).coords a.C (f a i)).1) (fun i => (enc i).1),
      fun j => (enc j.1).2 j.2⟩

theorem bundled (h : ∀ i, Local (B i)) : Local (bundle B decode) := by
  choose F done using h
  refine ⟨packed B decode F,?_,?_,?_⟩
  · intro R X x v
    exact (packed_enc B decode F).mpr fun i => (done i).embed v
  · intro R X l m r hl hm hr
    exact (packed_enc B decode F).mpr fun i =>
      (done i).step ((packed_enc B decode F).mp hl i)
        ((packed_enc B decode F).mp hm i) ((packed_enc B decode F).mp hr i)
  · intro R X x enc
    exact (Value.tuple (fun a i => (B i a.C).project (x a i))
      fun i => (done i).project ((packed_enc B decode F).mp enc i)).map decode

end Flat

open Flat

theorem Program.of_boolean {σ α : Type} {A : Advice σ α} {valid : Word σ → Prop}
    [Alphabet σ] {p : Program (Option σ) (Option α) Bool}
    (correct : CellAutomaton.PreservesRtEndpointOn A valid p.compile)
    (β : Type) [Alphabet β] :
    ∃ r : LocalRule (Option σ) (Option α) β,
      CellAutomaton.PreservesRtEndpointOn A valid r.compile := by
  let bits := fun y i : β => decide (y = i)
  have inj : Function.Injective bits := by
    intro x y e
    simpa only [bits,decide_eq_true_eq,decide_true] using congrFun e y
  let decode := Function.invFun bits
  let B : β → Family (Option α) β (Option σ) Bool :=
    fun i C => p.compile (C.map_project (fun y => bits y i))
  obtain ⟨F,h⟩ := bundled B decode (fun i => Local.wrap p (projected _))
  obtain ⟨r,hr⟩ := rule F h
  refine ⟨r,?_⟩
  intro C w hw ne
  rw [← (hr C).some.trace_eq,bundle_trace]
  simp only [B,correct _ w hw ne]
  exact Function.leftInverse_invFun inj (C.trace (A w) (w.length-1))

end UniformLocal

open UniformLocal

theorem Advice.uniform_iff_boolean_rule {α Γ : Type} [Alphabet α] [Alphabet Γ]
    (A : Advice α Γ) :
    A.IsUniformlyLocallySimulatable ↔
      ∀ (σ : Type) [Alphabet σ] (π : σ → α),
        ∃ r : LocalRule (Option σ) (Option (σ × Γ)) Bool,
          CellAutomaton.PreservesRtEndpointOn (A.lift π).retainInput
            (fun _ => True) r.compile := by
  constructor
  · intro h σ _ π
    obtain ⟨p,correct⟩ := h σ π Bool
    obtain ⟨r,hr⟩ := p.flatten
    exact ⟨r,fun C w hw ne => (congrFun ((hr C).some.trace_eq _) _).symm.trans
      (correct C w hw ne)⟩
  · intro h σ _ π β _
    obtain ⟨r,correct⟩ := h σ π
    obtain ⟨s,hs⟩ := Program.of_boolean (p := .localRule r) correct β
    exact ⟨.localRule s,hs⟩

end CellularAutomata
