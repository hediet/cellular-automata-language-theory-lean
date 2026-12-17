import CellularAutomata.proofs.advice_theory.chunks.guesses

/-!
# Prompt chunks need no packet stage

If the first `j` chunks supply at least `j-K` letters, the packet
starting at output `q*p` is marked no later than `q*p+K`. Thus a fixed
ray suffices to read every packet. The decoder is total, but need only
be correct on successful guesses.
-/

namespace CellularAutomata.Chunks

open CellAutomaton LocalHorizon Fractional

variable {α X Γ : Type} [Alphabet α] [Alphabet X] [Alphabet Γ]

theorem prompt_decoder (f : X → Word Γ) (K : ℕ) :
    ∃ D : Advice X Γ, Nonempty D.IsTwoStageAdvice ∧
      ∀ x, (x.flatMap f).length = x.length →
        (∀ j ≤ x.length, j ≤ start f x j + K) → D x = x.flatMap f := by
  let q := 2 + Finset.univ.sup (fun a => 2*(f a).length)
  have hq : 2 ≤ q := Nat.le_add_right ..
  let _ : NeZero q := ⟨by omega⟩
  have width (a) : 2*(f a).length ≤ q :=
    (Finset.le_sup (f := fun a => 2*(f a).length) (Finset.mem_univ a)).trans (Nat.le_add_left ..)
  let κ := q+K
  have hκ : q ≤ κ := Nat.le_add_right ..
  let C := (collect (Packet q Γ)).map_project fun x i => (x.bind (· i)).getD default
  obtain ⟨R,spec⟩ := (RTCut.on_ray hq hκ C).some
  refine ⟨_,⟨⟨compose_two_stage R (prepare f q),rfl⟩⟩,?_⟩
  intro x len early
  rw [compose_two_stage_spec,Function.comp_apply,spec]
  obtain ⟨s,loc⟩ := train f x width
  apply List.ext_getElem (by simp [len])
  intro i _ hi
  let p := i/q
  have pos : q*p < (x.flatMap f).length := (Nat.mul_div_le i q).trans_lt hi
  have mark := (loc p pos).1
  have inside := (s.inside p pos).2
  rw [advice_len] at inside
  have bound := early (s.pos p) inside.le
  have reached : s.pos p < p+(κ+(q-1)*p) := by
    rw [Nat.sub_one_mul]
    have := Nat.le_mul_of_pos_left p (by omega : 0 < q)
    unfold κ
    omega
  rw [readout_getElem _ _ _ _ i (by rw [advice_len,← len];exact hi)]
  change C.comp ((prepare f q).advice x) (κ+(q-1)*p) p _ = _
  rw [comp_of_map_project,s.collected p pos,ite_eq_left reached]
  change (x.flatMap f)[q*(i/q)+i%q]?.getD default = _
  rw [Nat.div_add_mod,List.getElem?_eq_getElem hi]
  rfl

theorem Log.twoStage {I β : Type} [Alphabet I] (step : I → X → I × Word β)
    (f : β → Γ) (z : Word Γ) {B : Advice α X} (two : Nonempty B.IsTwoStageAdvice)
    (tape : Word α → ℕ → X) (eq : ∀ w, B w = (List.range w.length).map (tape w))
    (s : I) (K : ℕ) :
    ∃ D : Advice α Γ, Nonempty D.IsTwoStageAdvice ∧ ∀ w, w ≠ [] →
      Prompt step (tape w) K w.length s →
      ∀ y : Word Γ, y.length = w.length →
        (play step (tape w) w.length s).map f ++ z = y → D w = y := by
  obtain ⟨U,out,h⟩ := presentation step f z two tape eq s
  obtain ⟨D,t,run⟩ := prompt_decoder out K
  refine ⟨U.advice.compose D, (Advice.hasPacketStages_zero_iff _).mp
    ((Advice.HasPacketStages.twoStage ⟨U,rfl⟩).post t.some),?_⟩
  intro w ne fast y len matchY
  have whole := (h w).1
  rw [ite_eq_left (List.length_pos_of_ne_nil ne).ne',matchY] at whole
  exact (run _ (by rw [whole,len,advice_len]) (by rw [advice_len];exact (h w).2 K fast)).trans whole

end CellularAutomata.Chunks
