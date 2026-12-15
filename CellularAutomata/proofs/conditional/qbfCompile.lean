import CellularAutomata.proofs.conditional.qbfTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! Uniform code generation on the padded input. The unary answer count
bounds the strides, even for the intermediate accumulators of the fold. -/

namespace CellularAutomata.Separation.Prenex
open Packed Turing.MultiTapeTM
noncomputable section

abbrev bits := encList encBool
abbrev programEnc := wordEnc Op

theorem bits_length (w : List Bool) : (bits w).length ≤ w.length * 3 :=
  length_encList_le encBool w (b := 1) (by intros; simp)

private theorem choices_step :
    ComputableInPolyTime (fun ws : List (List Bool) =>
      ws.map (· ++ [false]) ++ ws.map (· ++ [true])) (encList bits) (encList bits) := by
  have append (q : Bool) : ComputableInPolyTime (fun w => w ++ [q]) bits bits :=
    ComputableInPolyTime.id'.listAppend' (.const [q])
  exact (append false).map.listAppend' (append true).map

theorem catalogue_poly {X : Type} {enc : X ↪ List Bool} {b : X → ℕ}
    (size : ComputableInPolyTime b enc encUnary)
    (pad : ComputableInPolyTime (fun x => 2^(b x)) enc encUnary) :
    ComputableInPolyTime (fun x => catalogue (b x)) enc (wordEnc (Option Bool)) := by
  let grow := fun ws : List (List Bool) => ws.map (· ++ [false]) ++ ws.map (· ++ [true])
  have eq (i : ℕ) : grow^[i] [[]] = choices i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl
  have rows : ComputableInPolyTime (fun x => choices (b x)) enc (encList bits) := by
    simp_rw [← eq]
    refine .iterateWith (step := fun _ : ℕ => grow) size size (.const [[]])
      (choices_step.comp (.snd _ _))
      (pad.polyBounded.mul (((PolyBounded.const 2).mul (size.polyBounded.mul (.const 3))).add
        (.const 1))) ?_
    intro x i hi
    rw [eq]
    refine (length_encList_le bits _ (b := b x * 3) ?_).trans
      (Nat.mul_le_mul_right _ (by rw [choices_length]; exact Nat.pow_le_pow_right (by decide) hi))
    intro y hy
    exact (bits_length y).trans (Nat.mul_le_mul_right _ ((choice_length hy).le.trans hi))
  have one : ComputableInPolyTime emit bits (wordEnc (Option Bool)) := by
    have letter : ComputableInPolyTime some encBool (encFinite (Option Bool)) := .of_finite _
    exact (letter.map.comp (.listReverse encBool)).listAppend' (.const [none])
  exact (Tape.flatMap one).comp ((ComputableInPolyTime.listReverse bits).comp rows)

private abbrev accEnc := encProd encUnary programEnc

private theorem extend_poly : ComputableInPolyTime (fun p : (ℕ × Code) × Bool => extend p.1 p.2)
    (encProd accEnc encBool) accEnc := by
  have acc := ComputableInPolyTime.fst accEnc encBool
  have last : ComputableInPolyTime
      (fun q : Bool => [localOp fun c => { c with answer := gate q c.answer c.scratch }])
      encBool programEnc := .of_finite _
  have shift := acc.fst'.replicate (ComputableInPolyTime.const (encOut := encFinite Op) (pull true))
  have copy : ComputableInPolyTime
      (fun _ : (ℕ × Code) × Bool => [localOp fun c => { c with scratch := c.answer }])
      (encProd accEnc encBool) programEnc := .const _
  exact (acc.fst'.unary_mul' (.const 2)).prod
    (acc.snd'.listAppend' ((copy.listAppend' shift).listAppend' (last.comp (.snd _ _))))

private theorem tree_poly :
    ComputableInPolyTime (fun p : ℕ × List Bool => tree (p.2.take (Nat.log 2 p.1)))
      (encProd encUnary bits) programEnc := by
  have count := ComputableInPolyTime.fst encUnary bits
  have depth := ComputableInPolyTime.unary_log_two.comp count
  have qs := (ComputableInPolyTime.snd encUnary bits).listTakeWithInput depth
  have pow := count.polyBounded.add (.const 1)
  refine (ComputableInPolyTime.snd encUnary programEnc).comp
    (.foldl' (step := extend) (encA := encBool) qs (.const (1, [])) extend_poly
      ((((PolyBounded.const 2).mul pow).add (.const 1)).add
        ((pow.add ((PolyBounded.const 2).mul depth.polyBounded)).mul
          (.const (2 * Nat.card Op + 1)))) ?_)
  intro p i hi
  let prefixBits := (p.2.take (Nat.log 2 p.1)).take i
  have le : prefixBits.length ≤ Nat.log 2 p.1 := by simp [prefixBits]
  have fit : 2^prefixBits.length ≤ p.1 + 1 := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans ?_
    by_cases hz : p.1 = 0
    · simp [hz]
    · exact (Nat.pow_log_le_self 2 hz).trans (Nat.le_succ _)
  rw [length_encProd, encUnary_apply, List.length_replicate, stride]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 fit) 1)
    (Tape.word_length_le _ ?_)
  change (tree prefixBits).length ≤ p.1 + 1 + 2 * Nat.log 2 p.1
  have := tree_length prefixBits
  omega

private theorem repeat_poly : ComputableInPolyTime (fun p : ℕ × Code => repeatCode p.1 p.2)
    accEnc programEnc := by
  have repeated := (ComputableInPolyTime.fst encUnary programEnc).replicate (.snd _ _)
  refine ((ComputableInPolyTime.flatten _).comp repeated).of_enc_eq ?_
  intro p
  simp [repeatCode, List.flatMap_def]

variable (C : CA_rt Token)

abbrev Settings := Params × ℕ
abbrev State := List Bool × Code
abbrev stateEnc := encProd bits programEnc

def compile (args : Settings) (s : State) : State :=
  let p := args.1
  (s.1.drop p.2.1, layer C p.1 p.2.1 args.2 p.2.2 (s.1.take (Nat.log 2 args.2)) s.2)

theorem compile_poly : ComputableInPolyTime
    (fun p : Settings × State => compile C p.1 p.2) (encProd tapeEnc stateEnc) stateEnc := by
  have args := ComputableInPolyTime.fst (tapeEnc (α := Settings)) stateEnc
  have state := ComputableInPolyTime.snd (tapeEnc (α := Settings)) stateEnc
  have settings := args.fst'
  have b := settings.snd'.fst'
  have layout := layout_pass.machine.comp (settings.prod state.snd')
  have init := (load_pass C).machine.comp (layout.fst'.listAppend' layout.snd')
  have skip := repeat_poly.comp
    ((((ComputableInPolyTime.length_list _).comp layout.fst').unary_sub' (.const 1)).prod
      (.const (step C)))
  have sample := (repeat_poly.comp ((b.unary_add' (.const 1)).prod
    (.const (step C)))).listAppend' (.const (capture C))
  have trace := (init.listAppend' skip).listAppend' (repeat_poly.comp (args.snd'.prod sample))
  exact (state.fst'.listDropWithInput b).prod
    (trace.listAppend' (tree_poly.comp (args.snd'.prod state.fst')))

end
end CellularAutomata.Separation.Prenex
