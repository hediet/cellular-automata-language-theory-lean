import CellularAutomata.proofs.conditional.qbf
import CellularAutomata.proofs.conditional.qbfCompile
import CellularAutomata.proofs.conditional.multitape

/-! `b` layers of `b` binders suffice. Each layer reads the child code
once. The remaining outer binders are vacuous when `b² > v`. -/

namespace CellularAutomata.Separation.Prenex
open Packed SAT.Frontier.Padding Turing.MultiTapeTM Cslib.Complexity
noncomputable section

abbrev depth := logPad numVars

def settings (φ : Formula) : Settings :=
  let b := depth φ
  ((numVars φ, b, catalogue b), 2^b)

def quantifiers (φ : Formula) :=
  φ.val.1 ++ List.replicate (depth φ * depth φ - numVars φ) false

theorem enough (φ : Formula) : numVars φ ≤ depth φ * depth φ :=
  (Nat.le_succ _).trans (Nat.lt_succ_sqrt (numVars φ + 1)).le

@[simp] theorem quantifiers_length (φ : Formula) :
    (quantifiers φ).length = depth φ * depth φ := by
  rw [quantifiers, List.length_append, List.length_replicate]
  exact Nat.add_sub_of_le (enough φ)

private theorem bind_agree (φ : Formula) (qs : List Bool) (h k : Word Bool)
    (agree : ∀ i, qs.length + i < numVars φ → values h i = values k i) :
    bind qs (check φ) h = bind qs (check φ) k := by
  induction qs using List.reverseRecOn generalizing h k with
  | nil =>
    show check φ h = check φ k
    exact Cslib.Logic.PL.CNF.eval_congr fun i hi =>
      agree i (by simpa [numVars] using φ.property i hi)
  | append_singleton qs q ih =>
    have next (bit : Bool) : bind qs (check φ) (bit :: h) = bind qs (check φ) (bit :: k) := by
      apply ih
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        show values h i = values k i
        apply agree
        simp only [List.length_append, List.length_singleton]
        omega
    rw [bind_snoc, bind_snoc, next false, next true]

private theorem padded_truth (φ : Formula) (extra : List Bool) (h : Word Bool) :
    bind (φ.val.1 ++ extra) (check φ) h = true ↔ φ ∈ language := by
  induction extra using List.reverseRecOn generalizing h with
  | nil => simpa using truth φ h
  | append_singleton qs q ih =>
    rw [← List.append_assoc, bind_snoc]
    cases q <;> simp [gate, ih]

variable (C : CA_rt Token)

def stage (φ : Formula) (i : ℕ) :=
  (compile C (settings φ))^[i] (quantifiers φ, matrix φ)

theorem remaining (φ : Formula) (i : ℕ) :
    (stage C φ i).1 = (quantifiers φ).drop (i * depth φ) := by
  induction i with
  | zero => simp [stage]
  | succ i ih =>
    rw [stage, Function.iterate_succ_apply']
    change (stage C φ i).1.drop (depth φ) = _
    rw [ih, List.drop_drop, Nat.succ_mul]

private theorem stage_step (φ : Formula) (i : ℕ) :
    let b := depth φ
    (stage C φ (i+1)).2 = layer C (numVars φ) b (2^b) (catalogue b)
      (((quantifiers φ).drop (i*b)).take b) (stage C φ i).2 := by
  rw [stage, Function.iterate_succ_apply']
  simp only [compile, settings, Nat.log_pow (by decide : 1 < 2)]
  rw [← remaining C φ i]
  rfl

private theorem chunk_length (φ : Formula) (i : ℕ) (hi : i+1 ≤ depth φ) :
    (((quantifiers φ).drop (i * depth φ)).take (depth φ)).length = depth φ := by
  rw [List.length_take, List.length_drop, quantifiers_length, min_eq_left]
  have fit := Nat.mul_le_mul_right (depth φ) hi
  rw [Nat.succ_mul] at fit
  omega

theorem stage_spec (ordered : Query.Ordered C) (φ : Formula) (i : ℕ) (hi : i ≤ depth φ) :
    eval (stage C φ i).2 = bind ((quantifiers φ).take (i * depth φ)) (check φ) := by
  induction i with
  | zero => simpa [stage, bind] using matrix_spec φ
  | succ i ih =>
    funext h
    rw [stage_step, layer_spec C ordered _ _ _ (chunk_length φ i hi), ih (by omega),
      Nat.succ_mul, List.take_add]
    have join (u v : List Bool) : bind v (bind u (check φ)) = bind (u ++ v) (check φ) := by
      rw [bind, bind, bind, List.foldl_append]
    rw [join]
    exact bind_agree _ _ _ _ fun j hj => buffer_bit (by omega) _

def solve (φ : Formula) := eval (stage C φ (depth φ)).2 []

theorem solve_spec (ordered : Query.Ordered C) (φ : Formula) :
    solve C φ = true ↔ φ ∈ language := by
  rw [solve, stage_spec C ordered _ _ le_rfl, List.take_of_length_le (by simp)]
  exact padded_truth _ _ _

/-! Bound the full accumulator, including all programs constructed before
the last iteration, by a polynomial in the machine-generated padding. -/

def overhead (v b : ℕ) := v + b + 2^b * (b+1) + 2

def scale := 3 * (2 * (width C + 1) + width C + (step C).length) + (capture C).length + 4

theorem layer_length (v b : ℕ) (qs : List Bool) (len : qs.length = b) (code : Code) :
    (layer C v b (2^b) (catalogue b) qs code).length + overhead v b ≤
      scale C * (code.length + overhead v b) := by
  let size := code.length + overhead v b
  let front := (template v b code).length
  let total := front + (catalogue b).length
  have fit : total ≤ 3 * size := by
    simp only [total, front, size, overhead, template_length, catalogue_length]
    omega
  have ticks : front - 1 + 2^b * (b+1) ≤ 3 * size := by
    rw [show 2^b * (b+1) = (catalogue b).length by simp]
    unfold total at fit
    omega
  have count : 2^b ≤ size := (Nat.le_mul_of_pos_right _ (show 0 < b+1 by omega)).trans
    (by unfold size overhead; omega)
  have reduction : (tree qs).length ≤ 3 * size := by
    have exactLen := tree_length qs
    rw [len] at exactLen
    unfold size overhead at *
    omega
  have loadBound := Nat.mul_le_mul_right (2 * (width C + 1) + width C) fit
  have stepBound := Nat.mul_le_mul_right (step C).length ticks
  have sampleBound := Nat.mul_le_mul_right (capture C).length count
  rw [layer, List.length_append, traceCode, List.length_append, List.length_append,
    load_length, List.length_append, candidates_length, repeat_length, repeat_length,
    sampleCode, List.length_append, repeat_length]
  change (total + total)*(width C+1) + total*width C + (front-1)*(step C).length +
    2^b*((b+1)*(step C).length + (capture C).length) + (tree qs).length + overhead v b ≤
    scale C * size
  calc
    _ = total * (2 * (width C + 1) + width C) +
        (front-1 + 2^b*(b+1)) * (step C).length + 2^b * (capture C).length +
        (tree qs).length + overhead v b := by ring
    _ ≤ 3 * size * (2 * (width C + 1) + width C) + 3 * size * (step C).length +
        size * (capture C).length + 3 * size + size :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add loadBound stepBound)
        sampleBound) reduction) (Nat.le_add_left _ _)
    _ = _ := by unfold scale; ring

private def initialSize (φ : Formula) := (matrix φ).length + overhead (numVars φ) (depth φ)

private theorem stage_length (φ : Formula) (i : ℕ) (hi : i ≤ depth φ) :
    (stage C φ i).2.length + overhead (numVars φ) (depth φ) ≤
      scale C ^ i * initialSize φ := by
  induction i with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ i ih =>
    rw [stage_step, Nat.pow_succ', Nat.mul_assoc]
    exact (layer_length C _ _ _ (chunk_length φ i hi) _).trans
      (Nat.mul_le_mul_left _ (ih (by omega)))

private def cap (φ : Formula) := (2^depth φ)^(scale C) * initialSize φ

private theorem code_bound (φ : Formula) (i : ℕ) (hi : i ≤ depth φ) :
    (stage C φ i).2.length ≤ cap C φ := by
  have growth : scale C ^ i ≤ (2^depth φ)^(scale C) := by
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le i).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hi)
  exact (Nat.le_add_right _ _).trans
    ((stage_length C φ i hi).trans (Nat.mul_le_mul_right _ growth))

private abbrev inputEnc := padded encoding numVars

private theorem solver_poly : ComputableInPolyTime (solve C) inputEnc encBool := by
  have input := read_formula encoding numVars
  have v := variables_poly.comp input
  have b : ComputableInPolyTime depth inputEnc encUnary :=
    (logPad_poly encoding numVars variables_poly).comp input
  have pad : ComputableInPolyTime (fun φ => 2^depth φ) inputEnc encUnary :=
    (read_pair encoding numVars).snd'
  have args : ComputableInPolyTime settings inputEnc tapeEnc :=
    (v.prod (b.prod (catalogue_poly b pad))).prod pad
  have qs : ComputableInPolyTime quantifiers inputEnc bits :=
    (read_input.fst'.comp input).listAppend'
      (((b.unary_mul' b).unary_sub' v).replicate (.const false))
  have basic := matrix_poly.comp input
  have init : PolyBounded (fun φ => (inputEnc φ).length) initialSize := by
    have len : PolyBounded (fun φ => (inputEnc φ).length) (fun φ => (matrix φ).length) :=
      basic.polyBounded_length.mono fun _ => length_le_length_encList _ _
    exact len.add (((v.polyBounded.add b.polyBounded).add
      (pad.polyBounded.mul (b.polyBounded.add (.const 1)))).add (.const 2))
  have bound : PolyBounded (fun φ => (inputEnc φ).length) (cap C) :=
    (pad.polyBounded.pow (scale C)).mul init
  have run : ComputableInPolyTime (fun φ => stage C φ (depth φ)) inputEnc stateEnc := by
    have square := b.polyBounded.mul b.polyBounded
    refine .iterateWith (step := compile C) args b (qs.prod basic) (compile_poly C)
      ((((PolyBounded.const 2).mul (square.mul (.const 3))).add (.const 1)).add
        (bound.mul (.const (2 * Nat.card Op + 1)))) ?_
    intro φ i hi
    change (stateEnc (stage C φ i)).length ≤ _
    rw [length_encProd]
    have small : (stage C φ i).1.length ≤ depth φ * depth φ := by
      rw [remaining, List.length_drop, quantifiers_length]
      exact Nat.sub_le _ _
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      ((bits_length _).trans (Nat.mul_le_mul_right _ small))) 1)
      (Tape.word_length_le _ (code_bound C φ i hi))
  exact Cone.eval_pass.machine.comp run.snd'

theorem decide (ordered : Query.Ordered C) :
    DecidableInPowerExpTime language encoding numVars (1/2) := by
  obtain ⟨k, d, clock⟩ := remove_padding encoding numVars variables_poly (solver_poly C)
  exact ⟨k, d, decidableInTimeO_iff_exists_computableInTimeO.mpr
    ⟨solve C, fun φ => (solve_spec C ordered φ).symm, clock⟩⟩

end
end CellularAutomata.Separation.Prenex
