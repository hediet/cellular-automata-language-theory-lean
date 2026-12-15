import CellularAutomata.proofs.conditional.orbitPass
import CellularAutomata.proofs.conditional.orbitProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Uniform generation from indexed blocks. Frontier's streaming flatMap
charges each callback against the parameter and the *binary* index. -/

namespace CellularAutomata.Separation.Orbit
open Clock Turing.MultiTapeTM
noncomputable section

variable {α β : Type} {enc : α ↪ List Bool} {eb : β ↪ List Bool} {e n m : α → ℕ}

namespace Fast

private theorem index_fit {i n : ℕ} (hi : i ∈ List.range n) :
    (encNat i).length ≤ (encNat n).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size (List.mem_range.mp hi).le

theorem batch (binary : ComputableInPolyTime n enc encNat) (fit : Fits enc e n)
    {emit : α × ℕ → List β}
    (poly : ComputableInPolyTime emit (encProd enc encNat) (encList eb)) :
    Fast e (fun a => (List.range (n a)).flatMap fun i => emit (a,i)) enc (encList eb) := by
  obtain ⟨prep, _, short, _, count⟩ := binary.exists_computableInO
  obtain ⟨r, range⟩ := computableInO_listRange
  obtain ⟨d, stream⟩ := computableInO_streamFlatMapWith emit poly
  have run := stream.comp' (ComputableInO.id'.prod (range.comp' count))
  have v : PolyBounded (fun a => (enc a).length) (fun a => (enc a).length) := .self
  have b := binary.polyBounded_length
  have countFit := fit.add (.const 1)
  have setup := (Fits.poly v).add ((Fits.poly short).add (countFit.mul ((b.add (.const 1)).pow r)))
  have indices := fit.mul (((PolyBounded.const 2).mul b).add (.const 1))
  have records := countFit.mul (((v.add b).add (.const 1)).pow d)
  refine ⟨_,_,?_,run⟩
  refine (setup.add (((Fits.poly (((PolyBounded.const 2).mul v).add (.const 1))).add
    indices).add records)).mono fun a => ?_
  rw [encStateStream, length_encProd, List.length_range]
  apply Nat.add_le_add le_rfl
  apply Nat.add_le_add
  · apply Nat.add_le_add le_rfl
    simpa only [List.length_range] using length_encList_le encNat (List.range (n a))
      (b := (encNat (n a)).length) (fun _ => index_fit)
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ (Nat.add_le_add_left (listMax_le fun _ => index_fit) _)) _)

theorem repeatShort (binary : ComputableInPolyTime n enc encNat) (fit : Fits enc e n)
    {code : α → Code} (short : ComputableInPolyTime code enc (wordEnc Op)) :
    Fast e (fun a => repeatCode (n a) (code a)) enc (wordEnc Op) := by
  have run := batch binary fit (short.comp (.fst _ _))
  simpa only [List.flatMap_def, Function.comp_apply, List.map_const', List.length_range, repeatCode,
    List.length_replicate] using run

theorem catalogue (hn : ComputableInPolyTime n enc encUnary) (small : ∀ a, n a ≤ e a) :
    Fast e (fun a => catalog (n a)) enc (wordEnc (Option Bool)) := by
  have pass : Linear grow (wordEnc (Option Bool)) (wordEnc (Option Bool)) := by
    unfold grow
    exact (Linear.substitute _).append (Linear.substitute _)
  refine (Fast.const [none]).iterate hn pass ⟨_,
    ((Fits.exp.scale (hn.polyBounded.add (.const 1))).mul (.const (2*Nat.card (Option Bool)+1))),
    fun a i hi => ?_⟩
  apply Tape.word_length_le
  change (catalog i).length ≤ _
  rw [catalog_length]
  exact Nat.mul_le_mul (Nat.succ_le_succ hi) (Nat.pow_le_pow_right (by decide) (hi.trans (small a)))

end Fast

namespace Linear

theorem copies [Finite α] [Finite β] (b : β) :
    Linear (fun xs : List α => List.replicate xs.length b) (wordEnc α) (wordEnc β) := by
  simpa only [List.map_const'] using
    (Linear.id (ea := wordEnc α)).map (fun _ => b)

theorem copiesOf [Finite α] (code : Code) :
    Linear (fun xs : List α => repeatCode xs.length code) (wordEnc α) (wordEnc Op) :=
  (copies ()).flatMap (fun _ => code)

theorem skip [Finite α] :
    Linear (fun xs : List α => xs.drop 1) (wordEnc α) (wordEnc α) := by
  refine ⟨_, (ComputableInO.id'.drop' (.const 1)).weaken ⟨5, fun xs => ?_⟩ (.refl _)⟩
  simp only [length_encProd, show (encUnary 1).length = 1 by rfl, wordEnc]
  omega

open Packed Query
variable (C : CA_rt Token)

theorem script : Linear Query.script (wordEnc Op) (wordEnc Token) := by
  have spaced : Linear Skew.spaced (wordEnc Op) (wordEnc Op) := substitute _
  unfold Query.script
  simp only [List.replicate_succ]
  exact ((Linear.const [_]).append (copies _)).append (spaced.map _)

theorem literals : Linear (fun w : List Token => (w.map some).map Slot.fixed)
    (wordEnc Token) (wordEnc Slot) := (Linear.id.map some).map _

theorem candidates : Linear Packed.candidates (wordEnc (Option Bool)) (wordEnc Slot) :=
  literals.comp (Linear.id.map Token.send)

theorem load : Linear (Packed.load C) (wordEnc Slot) (wordEnc Op) := by
  obtain ⟨write,shift,layout⟩ := load_layout C
  simp_rw [funext layout]
  exact (((copies _).append .id).flatMap write).append (copiesOf shift)

theorem trace : Linear (fun z : List Slot × List Slot =>
    Packed.load C (z.1 ++ z.2) ++ repeatCode (z.1.length-1) (step C))
    (encProd (wordEnc Slot) (wordEnc Slot)) (wordEnc Op) := by
  have tail := (copiesOf (α := Slot) (step C)).comp skip
  simp only [List.length_drop] at tail
  exact ((load C).comp (Linear.fst.append .snd)).append (tail.comp .fst)

theorem simulate : Linear (fun z : List Slot × List Slot => Packed.simulate C z.1 z.2)
    (encProd (wordEnc Slot) (wordEnc Slot)) (wordEnc Op) :=
  (trace C).append ((Linear.const (watch C)).append ((copiesOf (step C ++ watch C)).comp .snd))

end Linear

namespace Context
open Packed Query

theorem template {code : α → Code → Code}
    (hv : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime m enc encUnary)
    (hc : Context e code enc (wordEnc Op)) :
    Context e (fun a c => Packed.template (n a) (m a) (code a c)) enc (wordEnc Slot) := by
  have start : ComputableInPolyTime (fun a => leader (m a)) enc (wordEnc Token) :=
    (ComputableInPolyTime.const [_]).listAppend' (hb.replicate (.const Token.request))
  exact (((fixed (.poly start)).thenDo Linear.literals).append
    (fixed (.poly (hv.replicate (.const Slot.hole))))).append
      ((hc.thenDo Linear.script).thenDo Linear.literals)

theorem quantify (C : CA_rt Token) {code : α → Code → Code}
    (hv : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime m enc encUnary)
    (cat : Fast e (fun a => catalog (m a)) enc (wordEnc (Option Bool)))
    (hc : Context e code enc (wordEnc Op)) :
    Context e (fun a c => Packed.quantify C (n a,m a,catalog (m a)) (code a c))
      enc (wordEnc Op) :=
  ((template hv hb hc).pair ((fixed cat).thenDo Linear.candidates)).thenDo (Linear.simulate C)

theorem vector (C : CA_rt Token) {code : α → Code → Code} {ys : α → List (Word Bool)}
    (hv : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime m enc encUnary)
    (entries : Fast e (fun a => Prenex.entries (ys a)) enc (wordEnc (Option Bool)))
    (count : ComputableInPolyTime (fun a => (ys a).length) enc encNat)
    (fit : Fits enc e (fun a => (ys a).length))
    (hc : Context e code enc (wordEnc Op)) :
    Context e (fun a c => Prenex.vector C (n a) (m a) (code a c) (ys a)) enc (wordEnc Op) := by
  have sample : ComputableInPolyTime (fun a => Prenex.sampleCode C (m a)) enc (wordEnc Op) := by
    unfold Prenex.sampleCode repeatCode
    exact ((Tape.flatMap (source := encFinite Unit) (.const _)).comp
      ((hb.unary_add' (.const 1)).replicate (.const ()))).listAppend' (.const _)
  have trace := ((template hv hb hc).pair ((fixed entries).thenDo Linear.candidates)).thenDo
    (Linear.trace C)
  exact (constant [_]).append (trace.append (fixed (Fast.repeatShort count fit sample)))

end Context
end
end CellularAutomata.Separation.Orbit
