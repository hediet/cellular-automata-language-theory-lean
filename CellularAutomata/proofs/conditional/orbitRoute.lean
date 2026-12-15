import CellularAutomata.proofs.conditional.orbitRegisters
import CellularAutomata.proofs.conditional.orbitPower

/-! One routing program for all slots of a split power. Labels specify
an offset into the guessed high words followed by the true initial state.
The offset has width `n*h`, even when `n` is exponential and `h = 0`. -/

namespace CellularAutomata.Separation.Orbit.Power
open Cslib Turing.MultiTapeTM ComputableInPolyTime
noncomputable section

variable {n h l : ℕ}

def unaryField (width value : ℕ) : List Bool :=
  List.replicate value true ++ List.replicate (width-value) false

theorem unary_length {width value : ℕ} (fit : value ≤ width) :
    (unaryField width value).length = width := by
  simp [unaryField, fit]

def count (xs : List Bool) := (xs.filter id).length

@[simp] theorem count_unary (width value : ℕ) : count (unaryField width value) = value := by
  simp [count, unaryField]

theorem count_poly {α : Type} {enc : α ↪ List Bool} {xs : α → List Bool}
    (compute : ComputableInPolyTime xs enc encBits) :
    ComputableInPolyTime (fun a => count (xs a)) enc encUnary :=
  length_bits_comp (bitsFilterWithInput (test := fun _ => id) compute (.snd _ _))

def request (x : State h l) (j : Fin (h+l)) (params : List Bool) :=
  List.ofFn (bits x) ++ (unaryField (h+l) j.val ++ params)

theorem request_length (x : State h l) (j : Fin (h+l)) (params : List Bool) :
    (request x j params).length = (h+l) + ((h+l) + params.length) := by
  simp only [request, List.length_append, List.length_ofFn, unary_length j.isLt.le]

def offset (h : ℕ) (i : Fin (n+1)) : ℕ := Fin.cases (n*h) (fun j => j.val*h) i

theorem offset_fit (h : ℕ) (i : Fin (n+1)) : offset h i ≤ n*h := by
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i => exact Nat.mul_le_mul_right h i.isLt.le

def queryLabel (i : Index (n+1) l (h+l)) : BitString (n*h + (l + (h+l))) :=
  BitString.ofList _ (unaryField (n*h) (offset h i.1) ++
    (List.ofFn i.2.1 ++ unaryField (h+l) i.2.2.val))

private theorem high_slice (x : State h l) (extra : List Bool) (w : List Bool)
    (hw : w.length = n*h) (i : Fin (n+1)) :
    ((w ++ (List.ofFn x.1 ++ extra)).drop (offset h i)).take h =
      List.ofFn (slots n x w i) := by
  cases i using Fin.cases with
  | zero =>
    simp only [offset, Fin.cases_zero, slots, Fin.cons_zero, ← hw, List.drop_left]
    simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn x.1) (l₂ := extra)
  | succ i =>
    simp only [offset, Fin.cases_succ, slots, Fin.cons_succ]
    have fit : i.val*h + h ≤ w.length := by
      rw [hw, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right h i.isLt
    apply List.ext_getElem (by simp; omega)
    intro j hj hj'
    have small : j < h := by simpa using hj'
    rw [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega),
      List.getElem_ofFn]
    change _ = BitString.ofList (n*h) w (finProdFinEquiv (i, ⟨j, small⟩))
    simp [BitString.ofList, Nat.mul_comm h i.val, Nat.add_comm j,
      List.getElem?_eq_getElem (show i.val*h+j < w.length by omega)]

/-- All compiler parameters are short, including the number of guessed
bits `g`. The slot count itself is not a unary compiler parameter. -/
abbrev Layout := ℕ × ℕ × ℕ × ℕ
abbrev layoutEnc := encProd encUnary (encProd encUnary (encProd encUnary encUnary))

def inputSize (a : Layout) :=
  let (g,h,l,r) := a
  g + (l + (h+l)) + (g + ((h+l) + ((h+l) + r)))

def outputSize (a : Layout) :=
  let (_,h,l,r) := a
  (h+l) + ((h+l) + r)

def rearrange (a : Layout) (xs : List Bool) : List Bool :=
  let (g,h,l,_) := a
  let data := xs.drop g
  let pool := data.drop (l + (h+l))
  let high := (pool.drop (count (xs.take g))).take h
  high ++ (data.take (l + (h+l)) ++ pool.drop (g + ((h+l) + (h+l))))

private theorem rearrange_size (a : Layout) (xs : List Bool) (size : xs.length = inputSize a) :
    (rearrange a xs).length = outputSize a := by
  obtain ⟨g,h,l,r⟩ := a
  have fit : count (xs.take g) ≤ g :=
    (List.length_filter_le ..).trans (List.length_take_le ..)
  simp only [rearrange, outputSize, List.length_append, List.length_take, List.length_drop]
  simp only [inputSize] at size
  rw [min_eq_left (by omega), min_eq_left (by omega)]
  omega

private theorem rearrange_spec (x : State h l) (j : Fin (h+l)) (params w : List Bool)
    (hw : w.length = n*h) (i : Index (n+1) l (h+l)) :
    rearrange (n*h,h,l,params.length)
      (List.ofFn (queryLabel i) ++ (w ++ request x j params)) =
      request (slots n x w i.1, i.2.1) i.2.2 params := by
  let address := unaryField (n*h) (offset h i.1)
  let fields := List.ofFn i.2.1 ++ unaryField (h+l) i.2.2.val
  have ha : address.length = n*h := unary_length (offset_fit _ _)
  have hf : fields.length = l + (h+l) := by
    simp only [fields, List.length_append, List.length_ofFn, unary_length i.2.2.isLt.le]
  have label : List.ofFn (queryLabel i) = address ++ fields :=
    BitString.ofFn_ofList (by rw [List.length_append, ha, hf])
  have remove (u v : List Bool) {b : ℕ} (len : u.length = b) :
      (u ++ v).take b = u ∧ (u ++ v).drop b = v := len ▸ ⟨List.take_left, List.drop_left⟩
  have suffix : (w ++ request x j params).drop (n*h + ((h+l) + (h+l))) = params := by
    rw [request, ← List.append_assoc, ← List.append_assoc]
    exact (remove _ _ (by simp [hw, unary_length j.isLt.le, Nat.add_assoc])).2
  rw [rearrange, label, List.append_assoc address]
  simp only [(remove address _ ha).1, (remove address _ ha).2,
    (remove fields _ hf).1, (remove fields _ hf).2, suffix]
  simp only [request, bits, List.ofFn_fin_append, List.append_assoc, address, fields, count_unary,
    high_slice x _ w hw]

theorem exists_router :
    ∃ route : Layout → Code, ComputableInPolyTime route layoutEnc (wordEnc Op) ∧
      ∀ {n h l : ℕ} (x : State h l) (j : Fin (h+l)) (params w : List Bool),
        w.length = n*h → ∀ i : Index (n+1) l (h+l),
        run (route (n*h,h,l,params.length))
          (start (List.ofFn (queryLabel i) ++ (w ++ request x j params))) =
          start (request (slots n x w i.1, i.2.1) i.2.2 params) := by
  have width := ComputableInPolyTime.id' (encIn := layoutEnc)
  have g := width.fst'
  have h := width.snd'.fst'
  have l := width.snd'.snd'.fst'
  have p := h.unary_add' l
  have fields := l.unary_add' p
  have out : ComputableInPolyTime outputSize layoutEnc encUnary :=
    p.unary_add' (p.unary_add' width.snd'.snd'.snd')
  have input : ComputableInPolyTime inputSize layoutEnc encUnary :=
    (g.unary_add' fields).unary_add' (g.unary_add' out)
  have args := ComputableInPolyTime.fst layoutEnc encBits
  have xs := ComputableInPolyTime.snd layoutEnc encBits
  have data := xs.bitsDropWithInput (g.comp args)
  have pool := data.bitsDropWithInput (fields.comp args)
  have pos := count_poly (xs.bitsTakeWithInput (g.comp args))
  have high := (pool.bitsDropWithInput pos).bitsTakeWithInput (h.comp args)
  have rest := pool.bitsDropWithInput ((g.unary_add' (p.unary_add' p)).comp args)
  have poly : ComputableInPolyTime (fun q : Layout × List Bool => rearrange q.1 q.2)
      (encProd layoutEnc encBits) encBits :=
    high.bitsAppend ((data.bitsTakeWithInput (fields.comp args)).bitsAppend rest)
  obtain ⟨route, gen, correct⟩ := Registers.route input out poly rearrange_size
  refine ⟨route, gen, ?_⟩
  intro n h l x j params w hw i
  rw [correct _ _ (by simp [request_length, hw, inputSize]), rearrange_spec x j params w hw i]

end
end CellularAutomata.Separation.Orbit.Power
