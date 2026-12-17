import CellularAutomata.proofs.advice_theory.pair_coding.packed
import CellularAutomata.proofs.uniform_local.correctness

/-!
# Serializing a uniform advice without changing the endpoint

Simulate the given compiler on pairs. Its consumer is the packed
single-letter target, and its source is unpacked by the outer rule.
Both one-tick delays are removed by opaque wrappers, not by padding.
-/

namespace CellularAutomata.PairCoding

open CellAutomaton UniformLocal

variable {α β σ γ : Type}

/-- At odd times register 0 at `2*p` holds the paired simulation. The
next tick relays it in three directions, including to the same cell. -/
def unpacked (σ γ : Type) [Alphabet σ] :
    Program (Option σ) (Option (σ × Option σ)) γ :=
  .localRule {
    Control := Option (Option σ) × Bool
    registers := 4
    initialControl a := (some a,false)
    initialState _ := .embed (.read fun _ => none)
    nextControl := .read fun f => (none,!(f 1).2)
    nextState i :=
      if i.val = 0 then
        .branch (.read fun f => (f 1).1.isSome)
          (.embed (.read fun f => (f 1).1.join.map (·,(f 2).1.join)))
          (.transition (.register (0,1)) (.register (1,3)) (.register (2,2)))
      else if i.val = 1 then .register (0,0)
      else if i.val = 2 then .register (2,0)
      else .register (1,0)
    project := .project (.branch (.read Prod.snd) (.register 0) (.register 3))
  }

variable [Alphabet σ]

private theorem unpacked_run (C : CArtTransducer (σ × Option σ) γ) (w : Word σ)
    (t : ℕ) (p : ℤ) :
    let s := ((unpacked σ γ).compile C).nextt w (2*t+1) (2*p)
    s.1.2 = true ∧ s.2 0 = C.nextt (pairs w) t p := by
  induction t generalizing p with
  | zero =>
    refine ⟨rfl,?_⟩
    rw [nextt_succ,next_apply]
    exact congrArg C.embed (config_pairs w p).symm
  | succ t ih =>
    let row := ((unpacked σ γ).compile C).nextt w (2*t+1)
    rw [show 2*(t+1)+1 = 2*t+1+1+1 by omega,nextt_succ,next_apply,
      nextt_succ _ _ (2*t+1)]
    change (!(!(row (2*p)).1.2)) = true ∧
      C.δ ((row (2*p-1-1)).2 0) ((row (2*p)).2 0) ((row (2*p+1+1)).2 0) = _
    dsimp only [row]
    rw [show 2*p-1-1 = 2*(p-1) by omega,show 2*p+1+1 = 2*(p+1) by omega,
      (ih p).1,(ih (p-1)).2,(ih p).2,(ih (p+1)).2,nextt_succ C,next_apply]
    exact ⟨rfl,rfl⟩

theorem unpacked_trace (C : CArtTransducer (σ × Option σ) γ) (w : Word σ) (hne : w ≠ []) :
    ((unpacked σ γ).compile C).trace w w.length = C.trace (pairs w) ((pairs w).length-1) := by
  let t := (pairs w).length-1
  have pos := pairs_pos hne
  let cell := ((unpacked σ γ).compile C).nextt w (2*t+1) 0
  have phase : cell.1.2 = true ∧ cell.2 0 = C.nextt (pairs w) t 0 := by
    simpa only [mul_zero] using unpacked_run C w t 0
  rcases size w with even|odd
  · rw [show w.length = 2*t+1+1 by unfold t;omega]
    unfold CellAutomaton.trace
    rw [comp_apply,nextt_succ,next_apply]
    change C.project (if !cell.1.2 then _ else cell.2 0) = _
    rw [phase.1,phase.2];rfl
  · rw [show w.length = 2*t+1 by unfold t;omega]
    change C.project (if cell.1.2 then cell.2 0 else cell.2 3) = C.project _
    rw [phase.1,phase.2];rfl

def consume (σ β γ : Type) : Program (Option (Annotated σ β)) (Option (σ × β)) γ :=
  (saveOne _ _).compose (packed (some ∘ first) second (fun a => (a.bind second).isNone) γ)

omit [Alphabet σ] in
theorem consume_trace (C : CArtTransducer (σ × β) γ) (w : Word σ) (hne : w ≠ [])
    (y : Word β) (len : y.length = (pairs w).length) :
    ((consume σ β γ).compile C).trace (pairs w ⨂ y) ((pairs w).length-1) =
      C.trace (paint w y) (w.length-1) := by
  have pos := pairs_pos hne
  have aligned : Aligned (some ∘ first) second (pairs w ⨂ y) (paint w y) := by
    intro p
    obtain ⟨a,b⟩ := config_paint w y p
    refine ⟨?_,b⟩
    rw [← a]
    cases word_to_config (pairs w ⨂ y) p <;> rfl
  rw [consume,Program.compile_compose,Function.comp_apply,
    saveOne_trace _ _ _ (by simp only [List.length_zip,len];omega),packed_trace aligned]
  apply congrArg (C.trace (paint w y))
  rw [(config_paint w y _).2]
  have sizeY := painted_length w len
  rcases size w with even|odd
  · rw [word_to_config_apply,dite_eq_left (by omega)]
    simp;omega
  · rw [word_to_config_apply,dite_eq_right (by omega)]
    simp;omega

theorem serialize_uniform [Alphabet α] [Alphabet β] {A : Advice (α × α) β}
    (h : A.IsUniformlyLocallySimulatable) : (serialize A).IsUniformlyLocallySimulatable := by
  intro σ inst π γ out
  obtain ⟨middle,correct⟩ := h (σ × Option σ) (padded π) γ
  let run := middle.compose (consume σ β γ)
  refine ⟨(saveOne _ _).compose ((unpacked σ γ).compose run),?_⟩
  intro C w _ hne
  have pos := List.length_pos_of_ne_nil hne
  change ((saveOne _ _).compile ((unpacked σ γ).compile (run.compile C))).trace w _ = _
  rw [saveOne_trace _ _ _ (by omega),Nat.sub_add_cancel pos,unpacked_trace _ w hne]
  change (middle.compile ((consume σ β γ).compile C)).trace (pairs w) _ = _
  rw [correct _ _ trivial (List.ne_nil_of_length_pos (pairs_pos hne)),Advice.retainInput_apply,
    consume_trace _ _ hne _ (by simp)]
  change C.trace (paint w (A ((pairs w).map (padded π)))) _ =
    C.trace (w ⨂ (copies (A ((pairs (w.map π)).map (padded id)))).take (w.map π).length) _
  rw [padded_map,List.length_map]
  rfl

end CellularAutomata.PairCoding
