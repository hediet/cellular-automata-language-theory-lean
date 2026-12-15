import CellularAutomata.proofs.conditional.orbitEmit

/-! Enumerate the actual query labels and the actual scanner code.
Both streams visit the slots in descending order. The query catalogue
reverses the keys too; the scanner visits keys in increasing order. -/

namespace CellularAutomata.Separation.Orbit.Power
open Cslib Turing.MultiTapeTM ComputableInPolyTime
noncomputable section

variable {α β : Type} {enc : α ↪ List Bool} {eb : β ↪ List Bool}
  {e n h l r m : α → ℕ}

private theorem fin_range (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

private theorem rev_range (n : ℕ) :
    (List.range n).reverse = (List.range n).map (fun i => n-1-i) := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [List.getElem_reverse]

private theorem grid (hn : ComputableInPolyTime n enc encNat)
    (hm : ComputableInPolyTime m enc encNat) (fit : Fits enc e (fun a => (n a+1)*m a))
    {write : α × ℕ × ℕ → List β}
    (hw : ComputableInPolyTime write (encProd enc (encProd encNat encNat)) (encList eb)) :
    Fast e (fun a => (List.range (n a+1)).reverse.flatMap fun i =>
      (List.range (m a)).flatMap fun j => write (a,i,j)) enc (encList eb) := by
  have input := ComputableInPolyTime.fst enc encNat
  have index := ComputableInPolyTime.snd enc encNat
  have width := hm.comp input
  have slot := (hn.comp input).binary_sub' (index.binary_div' width)
  have key := index.binary_mod' width
  have run := Fast.batch ((hn.binary_add' (.const 1)).binary_mul' hm) fit
    (hw.comp (input.prod (slot.prod key)))
  simp only [Function.comp_apply] at run
  simp_rw [rev_range, List.flatMap_map, Nat.add_sub_cancel]
  refine Eq.mp (congrArg (fun f => Fast e f enc (encList eb)) (funext fun a => ?_)) run
  rw [← List.flatMap_range_mul, List.flatMap_assoc]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun j hj => ?_
  have small := List.mem_range.mp hj
  rw [Nat.mul_add_div_of_lt i small, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt small]

/-- `n` itself need not be short in unary: only the total guess width
`n*h` is. Saturate the slot offset before converting to unary. -/
structure Plan (enc : α ↪ List Bool) (e n h l : α → ℕ) : Prop where
  slots : ComputableInPolyTime n enc encNat
  high : ComputableInPolyTime h enc encUnary
  low : ComputableInPolyTime l enc encUnary
  guesses : ComputableInPolyTime (fun a => n a*h a) enc encUnary
  records : Fits enc e (fun a => (n a+1)*2^(l a))
  seeds : ∀ a, n a*h a ≤ e a

private theorem field {i : α → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => unaryField (n a) (i a)) enc encBits :=
  ((bitsReplicate true).comp hi).bitsAppend ((bitsReplicate false).comp (hn.unary_sub' hi))

private theorem emit {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => Prenex.emit (w a)) enc (wordEnc (Option Bool)) :=
  (((ComputableInPolyTime.of_finite (encIn := encBool) some).map.comp
    (bitsToList.comp (bitsReverse.comp hw))).listAppend' (.const [none]))

theorem invoke_fast (C : CA_rt Token) {child : α → Code}
    (hp : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hc : Fast e child enc (wordEnc Op)) :
    Fast e (fun a => invoke C (n a) (r a) (m a) (child a)) enc (wordEnc Op) := by
  have entries : ComputableInPolyTime (fun a => Prenex.entries (selectors (n a))) enc
      (wordEnc (Option Bool)) := by
    have one := emit (field (hp.comp (.fst enc encUnary)) (.snd _ _))
    have gen := one.flatMapWith .id' ((listReverse _).comp (range.comp hp))
    simp only [selectors, Prenex.entries, List.ofFn_eq_map, ← List.map_reverse, List.flatMap_map]
    simp only [Function.comp_apply] at gen
    simp_rw [← fin_range, ← List.map_reverse, List.flatMap_map] at gen
    exact gen
  have count : ComputableInPolyTime (fun a => (selectors (n a)).length) enc encUnary := by
    simpa only [selectors, List.length_ofFn] using hp
  have size := (hp.unary_add' hr).unary_add' hm
  have swapGen : ComputableInPolyTime (fun a => swap (n a) (r a)) enc (wordEnc Op) :=
    (ComputableInPolyTime.const [Registers.openInput]).listAppend'
      ((swapCode.gen.comp (hp.prod hr)).listAppend'
        (Registers.close_poly (hp.unary_add' (hp.unary_add' hr))))
  have vector := Context.vector (e := e) C size hp (.poly entries) (unary_to_binary.comp count)
    (.poly count.polyBounded) ((Context.fixed (.poly swapGen)).append Context.child)
  exact (Fast.poly (Registers.close_poly size)).append (vector.apply hc)

def labels (n h l : ℕ) :=
  (indices (n+1) l (h+l)).map (List.ofFn ∘ (queryLabel (n := n) (h := h) (l := l)))

theorem labels_length (n h l : ℕ) :
    (labels n h l).length = (n+1)*(2^l*(h+l)) := by
  rw [labels, List.length_map, indices_length]

private def labelRow (n h l i j : ℕ) : Catalog :=
  let start := if i < 1 then n*h else min (n*h) ((i-1)*h)
  let key := BitString.lowBits l (2^l-1-j)
  (List.range (h+l)).reverse.flatMap fun k =>
    Prenex.emit (unaryField (n*h) start ++ (key ++ unaryField (h+l) k))

private theorem labelRow_poly (p : Plan enc e n h l) :
    ComputableInPolyTime (fun q : α × ℕ × ℕ => labelRow (n q.1) (h q.1) (l q.1) q.2.1 q.2.2)
      (encProd enc (encProd encNat encNat)) (wordEnc (Option Bool)) := by
  let input := encProd enc (encProd encNat encNat)
  have base := ComputableInPolyTime.fst enc (encProd encNat encNat)
  have slot := (ComputableInPolyTime.snd enc (encProd encNat encNat)).fst'
  have row := (ComputableInPolyTime.snd enc (encProd encNat encNat)).snd'
  have high := p.high.comp base
  have low := p.low.comp base
  have total := p.guesses.comp base
  have offset := ((slot.binary_sub' (.const 1)).binary_mul' (unary_to_binary.comp high))
  have start := (slot.binary_lt' (.const 1)).ite' total (total.binary_min_unary' offset)
  have key := bitsLow low (((binary_two_pow.comp low).binary_sub' (.const 1)).binary_sub' row)
  have width := high.unary_add' low
  have args := ComputableInPolyTime.fst input encUnary
  have one := emit (((field total start).comp args).bitsAppend
    ((key.comp args).bitsAppend (field (width.comp args) (.snd _ _))))
  have run := one.flatMapWith .id' ((listReverse _).comp (range.comp width))
  simpa only [labelRow, Function.comp_apply, decide_eq_true_eq] using run

private theorem low_range (l : ℕ) :
    (lows l).map List.ofFn = (List.range (2^l)).map (BitString.lowBits l) := by
  rw [lows, List.ofFn_eq_map, ← fin_range, List.map_map, List.map_map]
  exact List.map_congr_left fun i _ => (BitString.lowBits_eq_ofFn_equivFin_symm l i).symm

private theorem label_rows (n h l : ℕ) :
    Prenex.entries (labels n h l) = (List.range (n+1)).reverse.flatMap fun i =>
      (List.range (2^l)).flatMap fun j => labelRow n h l i j := by
  have eq (i : Index (n+1) l (h+l)) :
      List.ofFn (queryLabel (h := h) i) =
        unaryField (n*h) (if i.1.val < 1 then n*h else min (n*h) ((i.1.val-1)*h)) ++
          (List.ofFn i.2.1 ++ unaryField (h+l) i.2.2.val) := by
    rw [queryLabel, BitString.ofFn_ofList (by
      simp only [List.length_append, unary_length (offset_fit h i.1), List.length_ofFn,
        unary_length i.2.2.isLt.le])]
    rcases i with ⟨i,low,j⟩
    cases i using Fin.cases with
    | zero => simp [offset]
    | succ i => simp [offset, min_eq_right (Nat.mul_le_mul_right h i.isLt.le)]
  unfold Prenex.entries labels indices
  simp only [← List.map_reverse, List.reverse_flatMap, List.flatMap_assoc, List.flatMap_map,
    Function.comp_apply, eq]
  rw [← fin_range (n+1), ← List.map_reverse, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  simp only [labelRow, ← fin_range (h+l), ← List.map_reverse, List.flatMap_map]
  let row := fun key : List Bool => (List.finRange (h+l)).reverse.flatMap fun a =>
    Prenex.emit (unaryField (n*h) (if i.val < 1 then n*h else min (n*h) ((i.val-1)*h)) ++
      (key ++ unaryField (h+l) a.val))
  rw [← List.flatMap_map List.ofFn row, List.map_reverse, low_range, ← List.map_reverse,
    rev_range, List.flatMap_map, List.flatMap_map]

namespace Plan

theorem entries (p : Plan enc e n h l) :
    Fast e (fun a => Prenex.entries (labels (n a) (h a) (l a))) enc (wordEnc (Option Bool)) := by
  simp_rw [label_rows]
  exact grid p.slots (binary_two_pow.comp p.low) p.records (labelRow_poly p)

theorem count (p : Plan enc e n h l) :
    ComputableInPolyTime (fun a => (labels (n a) (h a) (l a)).length) enc encNat := by
  simp_rw [labels_length]
  exact (p.slots.binary_add' (.const 1)).binary_mul'
    ((binary_two_pow.comp p.low).binary_mul' (unary_to_binary.comp (p.high.unary_add' p.low)))

theorem fit (p : Plan enc e n h l) :
    Fits enc e (fun a => (labels (n a) (h a) (l a)).length) := by
  simp_rw [labels_length, ← Nat.mul_assoc]
  exact p.records.mul (p.high.unary_add' p.low).polyBounded

end Plan

namespace Scan

-- Reserve one extra index at the end of each table for the commit
-- operation (or the final projection for slot zero).
private def record (n h l i j : ℕ) : Code :=
  if j < 2^l then pickCode.code (h+l,min (n*h) (i*h),BitString.lowBits l j)
  else if i < 1 then finishCode.code (l,h+l)
  else commitCode.code (h,l,min (n*h) ((i-1)*h))

private theorem record_poly (p : Plan enc e n h l) :
    ComputableInPolyTime (fun q : α × ℕ × ℕ => record (n q.1) (h q.1) (l q.1) q.2.1 q.2.2)
      (encProd enc (encProd encNat encNat)) (wordEnc Op) := by
  have base := ComputableInPolyTime.fst enc (encProd encNat encNat)
  have slot := (ComputableInPolyTime.snd enc (encProd encNat encNat)).fst'
  have row := (ComputableInPolyTime.snd enc (encProd encNat encNat)).snd'
  have high := p.high.comp base
  have low := p.low.comp base
  have total := p.guesses.comp base
  have width := high.unary_add' low
  have before := total.binary_min_unary' (slot.binary_mul' (unary_to_binary.comp high))
  have after := total.binary_min_unary'
    ((slot.binary_sub' (.const 1)).binary_mul' (unary_to_binary.comp high))
  have get := pickCode.gen.comp (width.prod (before.prod (bitsLow low row)))
  have last := finishCode.gen.comp (low.prod width)
  have save := commitCode.gen.comp (high.prod (low.prod after))
  simpa only [record, Function.comp_apply, decide_eq_true_eq] using
    (row.binary_lt' (binary_two_pow.comp low)).ite' get ((slot.binary_lt' (.const 1)).ite' last save)

private theorem one_table (n h l i : ℕ) (hi : i ≤ n) :
    (List.range (2^l+1)).flatMap (record n h l i) =
      rows (h+l) (i*h) (lows l) ++
        (if i < 1 then finishCode.code (l,h+l) else commitCode.code (h,l,(i-1)*h)) := by
  rw [List.range_succ, List.flatMap_append]
  congr 1
  · show (List.range (2^l)).flatMap _ = rows _ _ _
    rw [rows, ← List.flatMap_map List.ofFn (fun key => pickCode.code (h+l,i*h,key)),
      low_range, List.flatMap_map]
    refine List.flatMap_congr fun j hj => ?_
    simp only [record, List.mem_range.mp hj, ite_true,
      min_eq_right (Nat.mul_le_mul_right h hi)]
  · simp [record, min_eq_right (Nat.mul_le_mul_right h (show i-1 ≤ n by omega))]

private theorem tables (n h l t : ℕ) (ht : t ≤ n) :
    (List.range (t+1)).reverse.flatMap (fun i =>
      (List.range (2^l+1)).flatMap (record n h l i)) = walk h l t := by
  induction t with
  | zero =>
    show _ = rows _ _ _ ++ _
    simpa using one_table n h l 0 ht
  | succ t ih =>
    rw [List.range_succ (n := t+1), List.reverse_append, List.flatMap_append, List.reverse_singleton,
      List.flatMap_singleton, one_table n h l _ ht, ih (by omega), walk]
    simp

theorem generate (p : Plan enc e n h l) :
    Fast e (fun a => scan (n a) (h a) (l a)) enc (wordEnc Op) := by
  have gridFit : Fits enc e (fun a => (n a+1)*(2^(l a)+1)) :=
    (p.records.add p.records).mono fun a => by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) _
  have stream := grid p.slots ((binary_two_pow.comp p.low).binary_add' (.const 1)) gridFit
    (record_poly p)
  have walkGen : Fast e (fun a => walk (h a) (l a) (n a)) enc (wordEnc Op) := by
    simp_rw [← tables _ _ _ _ le_rfl]
    exact stream
  have shift := Fast.repeatShort (p.count.binary_add' (.const 1)) (p.fit.add (.const 1))
    (ComputableInPolyTime.const (encOut := wordEnc Op) [pull true])
  have copies (d : ℕ) : repeatCode d [pull true] = List.replicate d (pull true) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [repeat_succ, ih, List.replicate_succ]; rfl
  simp only [copies, labels_length] at shift
  have width := p.high.unary_add' p.low
  have short := Registers.front_short_poly.comp (p.guesses.unary_add' (width.unary_add' width))
  have init := initCode.gen.comp (p.high.prod (p.low.prod p.guesses))
  unfold scan Registers.front
  simpa only [Function.comp_apply, List.append_assoc, fetch, List.cons_append, List.nil_append] using
    (((Fast.const [localOp fun c => { c with scratch := c.answer }]).append shift).append
      ((Fast.poly short).append ((Fast.poly init).append walkGen)))

end Scan

theorem Plan.layer (C : CA_rt Token) (p : Plan enc e n h l)
    (hr : ComputableInPolyTime r enc encUnary) :
    Context e (fun a => Power.layer C (n a) (h a) (l a) (r a)) enc (wordEnc Op) ∧
      ∃ overhead, Fits enc e overhead ∧ ∀ a c,
        (Power.layer C (n a) (h a) (l a) (r a) c).length ≤ growth C * c.length + overhead a := by
  have width := p.high.unary_add' p.low
  have size := width.unary_add' (width.unary_add' hr)
  have tag := p.guesses.unary_add' (p.low.unary_add' width)
  have cat := Fast.catalogue p.guesses p.seeds
  have scan := Scan.generate p
  have route := Fast.poly (e := e)
    (router_poly.comp (p.guesses.prod (p.high.prod (p.low.prod hr))))
  have queries := Context.vector C (p.guesses.unary_add' size) tag p.entries p.count p.fit
    ((Context.fixed route).append Context.child)
  constructor
  · exact Context.quantify C size p.guesses cat (queries.append (.fixed scan))
  · have fixed := (queries.apply (.const [])).word
    simp only [List.append_nil] at fixed
    have extra := (((Fits.poly size.polyBounded).add (.poly p.guesses.polyBounded)).add
      cat.word).add (.const 2)
    refine ⟨_, ((fixed.add scan.word).add extra).scale (.const (Packed.multiplier C)), fun a c => ?_⟩
    exact compile_length C _ _ _ _ _ _

end
end CellularAutomata.Separation.Orbit.Power
