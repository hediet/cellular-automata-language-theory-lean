import CellularAutomata.proofs.advice_theory.chunks.sections
import CellularAutomata.proofs.advice_theory.chunks.powers

/-!
# A stable even/odd split

In each length-`2m` block the two fronts advance inwards for `m`
ticks. The left front meets letter `2i` at site `i`; the right front
meets letter `2i+1` at site `m+i`. Their next positions are the new
inner boundaries. The same command works on all current blocks.
-/

namespace CellularAutomata.Advice.Unary.Shuffle

open Section

variable {α : Type}

set_option synthInstance.maxSize 2048 in
structure Cell (α : Type) where
  first : Bool
  last : Bool
  east : Bool
  west : Bool
  forward : Option α
  backward : Option α
  data : α
  deriving Inhabited, DecidableEq, Fintype

def initial (l : Bool) (x : α) (r : Bool) : Cell α := ⟨l,r,l,r,some x,some x,x⟩

def step (reset : Bool) : Section.Gate (Cell α) (Cell α) :=
  fun l x r =>
    if reset then initial (x.first || x.east) x.data (x.last || x.west)
    else
      let a := if x.first then none else l
      let b := if x.last then none else r
      ⟨x.first,x.last,a.any Cell.east,b.any Cell.west,a.bind Cell.forward,b.bind Cell.backward,
       if x.east then x.backward.getD x.data else if x.west then x.forward.getD x.data else x.data⟩

def start (w : Word α) := Section.apply (fun l x r => initial l.isNone x r.isNone) w

def half [Inhabited α] (w : Word α) (m b : ℕ) :=
  (List.range m).map fun j => w[2*j+b]?.getD default

variable [Inhabited α]

private def site (w : Word α) (t i : ℕ) : Cell α :=
  let n := w.length
  ⟨decide (i = 0),decide (i+1 = n),decide (i = t),decide (i+t+1 = n),
    if t ≤ i then w[i-t]? else none,w[i+t]?,
    w[if i < t then 2*i else if n ≤ i+t then 2*i+1-n else i]?.getD default⟩

private def picture (w : Word α) (t : ℕ) := (List.range w.length).map (site w t)

@[simp] private theorem size (w : Word α) (t : ℕ) : (picture w t).length = w.length := by
  simp [picture]

private theorem get (w : Word α) (t i : ℕ) (h : i < (picture w t).length) :
    (picture w t)[i] = site w t i := by simp [picture]

private theorem entry (w : Word α) : picture w 0 = start w := by
  unfold start Section.apply
  refine List.ext_getElem (by simp) ?_
  intro i h _
  have lt : i < w.length := by simpa using h
  have left : (if i = 0 then none else w[i-1]?).isNone = decide (i = 0) := by
    by_cases z : i = 0
    · simp [z]
    simp [z,List.getElem?_eq_getElem (by omega : i-1 < w.length)]
  have right : w[i+1]?.isNone = decide (i+1 = w.length) := by
    by_cases z : i+1 = w.length
    · simp [z]
    simp [z,List.getElem?_eq_getElem (by omega : i+1 < w.length)]
  rw [get,List.getElem_mapIdx]
  simp [left,right,site,initial,not_le.mpr lt,List.getElem?_eq_getElem lt]

private theorem motion (w : Word α) (t : ℕ) (room : 2*t+2 ≤ w.length) :
    Changes (step false) (picture w t) (picture w (t+1)) := by
  refine ⟨by simp,?_⟩
  intro i hi l r left right
  have lt : i < w.length := by simpa using hi
  let a := if i = 0 then none else l
  let b := if i+1 = w.length then none else r
  have east : a.any Cell.east = decide (i = t+1) ∧
      a.bind Cell.forward = if t+1 ≤ i then w[i-(t+1)]? else none := by
    by_cases z : i = 0
    · simp [a,z]
    have p : i-1 < (picture w t).length := by omega
    simp only [a,ite_eq_right z,left (by omega),List.getElem?_eq_getElem p,get,
      Option.any_some,Option.bind_some,site]
    rw [show i-1-t = i-(t+1) by omega]
    simp only [show i-1 = t ↔ i = t+1 by omega,show t ≤ i-1 ↔ t+1 ≤ i by omega,and_self]
  have west : b.any Cell.west = decide (i+(t+1)+1 = w.length) ∧
      b.bind Cell.backward = w[i+(t+1)]? := by
    by_cases z : i+1 = w.length
    · simp [b,z,List.getElem?_eq_none (by omega : w.length ≤ i+(t+1)),
        show i+(t+1)+1 ≠ w.length by omega]
    have p : i+1 < (picture w t).length := by rw [size]; omega
    simp only [b,ite_eq_right z,right p,List.getElem?_eq_getElem p,get,
      Option.any_some,Option.bind_some,site,show i+1+t = i+(t+1) by omega,and_self]
  have value :
      (if i = t then w[i+t]?.getD (site w t i).data
        else if i+t+1 = w.length then
          (if t ≤ i then w[i-t]? else none).getD (site w t i).data
        else (site w t i).data) = (site w (t+1) i).data := by
    by_cases first : i = t
    · simp [site,first,List.getElem?_eq_getElem (by omega : t+t < w.length),two_mul]
    by_cases last : i+t+1 = w.length
    · have j : 2*i+1-w.length = i-t := by omega
      simp [site,first,last,show t ≤ i by omega,show ¬i < t+1 by omega,
        show w.length ≤ i+(t+1) by omega,j,List.getElem?_eq_getElem (by omega : i-t < w.length)]
    rw [ite_eq_right first,ite_eq_right last]
    simp only [site,show i < t+1 ↔ i < t by omega,
      show w.length ≤ i+(t+1) ↔ w.length ≤ i+t by omega]
  rw [get,get]
  simp only [step,Bool.false_eq_true,ite_false,site,decide_eq_true_eq,Cell.mk.injEq,true_and]
  exact ⟨east.1,west.1,east.2,west.2,value⟩

private theorem crossing (w : Word α) (m : ℕ) (len : w.length = 2*m) :
    Changes (step true) (picture w m) (start (half w m 0) ++ start (half w m 1)) := by
  rw [← entry,← entry]
  refine ⟨by simp [half,len,two_mul],?_⟩
  intro i hi l r _ _
  have bound : i < 2*m := by simpa [len] using hi
  rw [get]
  by_cases left : i < m
  · rw [List.getElem_append_left (by simpa [half] using left),get]
    simp [step,site,initial,len,left.ne,left,half,not_le.mpr left,
      show i+1 ≠ 2*m by omega,show i+m+1 = 2*m ↔ i+1 = m by omega]
  rw [List.getElem_append_right (by simp [half]; omega),get]
  have pos : 0 < i := by omega
  have ix : i-m < m := by omega
  have last : 2*(i-m)+1 = 2*i+1-2*m := by omega
  simp [step,site,initial,len,left,half,show 2*m ≤ i+m by omega,pos.ne',
    show i+m+1 ≠ 2*m by omega,show i-m = 0 ↔ i = m by omega,
    show i-m+1 = m ↔ i+1 = 2*m by omega,List.getElem?_range ix,not_le.mpr ix,last,
    List.getElem?_eq_getElem (by omega : 2*i+1-2*m < w.length)]

theorem split (w : Word α) (m : ℕ) (len : w.length = 2*m) :
    Runs step (start w) (List.replicate m false ++ [true])
      (start (half w m 0) ++ start (half w m 1)) := by
  have move (j) (h : j ≤ m) : Runs step (start w) (List.replicate j false) (picture w j) := by
    induction j with
    | zero => rw [entry]; exact .nil _
    | succ j ih =>
      rw [List.replicate_add]
      exact (ih (by omega)).thenDo (.cons (motion w j (by omega)) (.nil _))
  exact (move m le_rfl).thenDo (.cons (crossing _ _ len) (.nil _))

end CellularAutomata.Advice.Unary.Shuffle
