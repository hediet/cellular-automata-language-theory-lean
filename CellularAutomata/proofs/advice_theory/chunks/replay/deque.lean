import CellularAutomata.defs

/-!
# A deque with both ends at layer zero

Store the two ends at equal depth. For odd lengths both tracks share
the middle letter; one bit marks that case. Thus a push or a pop only
needs the adjacent layers, including when the two stacks meet.
-/

namespace CellularAutomata.Chunks.Replay.Deque

variable {β : Type}

structure Layer (β : Type) where
  first : Option β
  last : Option β
  middle : Bool
  deriving DecidableEq, Fintype, Inhabited

def blank : Layer β := ⟨none,none,false⟩

def layer (v : Word β) (p : ℕ) : Layer β :=
  if 2*p < v.length then ⟨v[p]?,v[v.length-1-p]?,decide (2*p+1 = v.length)⟩ else blank

def left (v : Word β) : ℕ → Option (Layer β)
  | 0 => none
  | p+1 => some (layer v p)

@[simp] theorem empty (p : ℕ) : layer ([] : Word β) p = blank := by simp [layer]

@[simp] theorem first (v : Word β) : (layer v 0).first = v.head? := by
  cases v <;> simp [layer,blank]

@[simp] theorem last (v : Word β) : (layer v 0).last = v.getLast? := by
  rw [List.getLast?_eq_getElem?]
  cases v <;> simp [layer,blank]

def flip (c : Layer β) : Layer β := ⟨c.last,c.first,c.middle⟩

theorem reverse (v : Word β) (p : ℕ) : layer v.reverse p = flip (layer v p) := by
  unfold layer
  rw [List.length_reverse]
  split
  · rw [List.getElem?_reverse (by omega),List.getElem?_reverse (by omega),
      show v.length-1-(v.length-1-p) = p by omega]
    rfl
  rfl

private def incoming (b : β) (l : Option (Layer β)) :=
  l.elim (some b) fun c => if c.middle then none else c.last

private def double (x : Option β) : Layer β := ⟨x,x,x.isSome⟩

def push (b : β) (l : Option (Layer β)) (c : Layer β) : Layer β :=
  let y := incoming b l
  if c.first.isSome then ⟨c.first,y,false⟩ else double y

def pop (c r : Layer β) : Layer β :=
  if c.middle then blank
  else if r.last.isSome then ⟨c.first,r.last,false⟩ else double c.first

private theorem shifted (v : Word β) (b : β) (p : ℕ) :
    incoming b (left v p) =
      if 2*p ≤ v.length then (v ++ [b])[v.length-p]? else none := by
  cases p with
  | zero => simp [incoming,left]
  | succ p =>
    by_cases h : 2*(p+1) ≤ v.length
    · simp only [incoming,left,Option.elim_some,layer,ite_eq_left (by omega : 2*p < v.length),
        decide_eq_true_eq,ite_eq_right (by omega : 2*p+1 ≠ v.length),ite_eq_left h,
        List.getElem?_append_left (by omega : v.length-(p+1) < v.length),
        show v.length-1-p = v.length-(p+1) by omega]
    simp only [incoming,left,Option.elim_some,layer,ite_eq_right h]
    split
    · simp [show 2*p+1 = v.length by omega]
    rfl

theorem push_spec (v : Word β) (b : β) (p : ℕ) :
    layer (v ++ [b]) p = push b (left v p) (layer v p) := by
  simp only [push,shifted,layer,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  rcases lt_trichotomy (2*p) v.length with lt|eq|gt
  · rw [ite_eq_left (by omega),ite_eq_left lt,ite_eq_left lt.le,
      List.getElem?_append_left (by omega : p < v.length)]
    simp [List.getElem?_eq_getElem (by omega : p < v.length),lt.ne]
  · simp only [ite_eq_left (by omega : 2*p < v.length+1),ite_eq_right (by omega : ¬2*p < v.length),
      ite_eq_left eq.le,show v.length-p = p by omega,show 2*p+1 = v.length+1 by omega]
    simp [blank,double,List.getElem?_eq_getElem (by simp;omega : p < (v ++ [b]).length)]
  · simp only [ite_eq_right (by omega : ¬2*p < v.length+1),ite_eq_right gt.not_ge,
      ite_eq_right gt.not_gt]
    rfl

theorem pop_spec (v : Word β) (p : ℕ) :
    layer v.dropLast p = pop (layer v p) (layer v (p+1)) := by
  simp only [layer,List.length_dropLast,pop]
  by_cases small : v.length ≤ 2*p
  · simp only [ite_eq_right (by omega : ¬2*p < v.length-1),ite_eq_right small.not_gt,
      ite_eq_right (by omega : ¬2*(p+1) < v.length)]
    rfl
  rw [ite_eq_left (not_le.mp small)]
  by_cases one : 2*p+1 = v.length
  · simp [one,show ¬2*p < v.length-1 by omega]
  rw [ite_eq_left (by omega : 2*p < v.length-1),List.getElem?_dropLast,
    List.getElem?_dropLast,ite_eq_left (by omega),ite_eq_left (by omega)]
  by_cases pair : 2*(p+1) < v.length
  · rw [ite_eq_left pair,show v.length-1-1-p = v.length-1-(p+1) by omega]
    simp [one,show 2*p+1 ≠ v.length-1 by omega,
      List.getElem?_eq_getElem (by omega : v.length-1-(p+1) < v.length)]
  rw [ite_eq_right pair,show v.length-1-1-p = p by omega]
  simp [blank,double,show 2*p+1 = v.length-1 by omega,show v.length-1 ≠ v.length by omega,
    List.getElem?_eq_getElem (by omega : p < v.length)]

inductive Op (β : Type) where
  | stay | snoc (b : β) | cons (b : β) | dropLast | tail

def Op.apply : Op β → Word β → Word β
  | .stay,v => v
  | .snoc b,v => v ++ [b]
  | .cons b,v => b :: v
  | .dropLast,v => v.dropLast
  | .tail,v => v.tail

def Op.localStep (l : Option (Layer β)) (c r : Layer β) : Op β → Layer β
  | .stay => c
  | .snoc b => push b l c
  | .cons b => flip (push b (l.map flip) (flip c))
  | .dropLast => pop c r
  | .tail => flip (pop (flip c) (flip r))

theorem Op.spec (v : Word β) (p : ℕ) (a : Op β) :
    layer (a.apply v) p = a.localStep (left v p) (layer v p) (layer v (p+1)) := by
  cases a with
  | stay => rfl
  | snoc b => exact push_spec ..
  | dropLast => exact pop_spec ..
  | cons b =>
    have l : (left v p).map flip = left v.reverse p := by
      cases p <;> simp [left,reverse]
    rw [apply,localStep,l,← reverse,← push_spec,← List.reverse_cons,reverse]
    rfl
  | tail =>
    rw [apply,localStep,← reverse,← reverse,← pop_spec,List.dropLast_reverse,reverse]
    rfl

end CellularAutomata.Chunks.Replay.Deque
