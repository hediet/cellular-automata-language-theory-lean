import CellularAutomata.defs

/-!
# Reading twelve adjacent letters at a logical right edge

At height `h` and right index `n` (one-based), the lanes contain
indices `9*n - 12*h + i`. One step through the left or middle child
supplies every lane except the rightmost input letter itself. Three
boundary pulses recognize exactly when to insert that letter.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Post

variable {α : Type}

structure Cell (α : Type) where
  raw : Option α
  pulse : Fin 3 → Bool
  lane : Fin 12 → Option α
  deriving DecidableEq, Fintype, Inhabited

def read (w : Word α) (j : ℤ) : Option α :=
  if 0 < j then w[(j-1).toNat]? else none

def index (n h : ℕ) (i : Fin 12) : ℤ := 9*n - 12*h + i

def row (w : Word α) (h : ℕ) : Cell α :=
  ⟨w.getLast?,fun q => decide (2*w.length+q.val = 3*h),
    fun i => read w (index w.length h i)⟩

def seed (a : Option α) : Cell α :=
  ⟨a,fun q => a.isNone && decide (q.val = 0),fun _ => none⟩

private def clock (l m r : Cell α) (q : Fin 3) :=
  r.raw.isSome && if q.val = 0 then l.pulse 1 else if q.val = 1 then m.pulse 0 else m.pulse 1

private def here (tick : Fin 3 → Bool) (i : Fin 12) :=
  i.val % 4 == 0 && tick ⟨i.val / 4,by omega⟩

def update (l m r : Cell α) : Cell α :=
  let tick := clock l m r
  ⟨r.raw,tick,fun i =>
    if r.raw.isNone then none
    else if here tick i then r.raw
    else if lt : i.val < 3 then l.lane ⟨i.val+6,by omega⟩
    else m.lane ⟨i.val-3,by omega⟩⟩

private theorem outside {w : Word α} {j : ℤ} (off : j ≤ 0 ∨ w.length < j) :
    read w j = none := by
  unfold read
  split
  · exact List.getElem?_eq_none (by omega)
  rfl

theorem seed_eq (w : Word α) : seed w.getLast? = row w 0 := by
  have empty (q : Fin 3) :
      (w.getLast?.isNone && decide (q.val = 0)) = decide (2*w.length+q.val = 3*0) := by
    apply Bool.eq_iff_iff.mpr
    cases w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a =>
      rw [List.getLast?_concat,List.length_append,List.length_singleton,decide_eq_true_eq]
      exact iff_of_false (by simp) (by omega)
  have off (i : Fin 12) : read w (index w.length 0 i) = none := by
    apply outside
    unfold index; omega
  simp only [seed,row,empty,off]

private theorem clock_eq (w : Word α) (h : ℕ) :
    clock (row w.dropLast.dropLast h) (row w.dropLast h) (row w h) = (row w (h+1)).pulse := by
  funext q
  apply Bool.eq_iff_iff.mpr
  cases w using List.reverseRecOn with
  | nil => simp [row,clock]; omega
  | append_singleton w a =>
    simp only [clock,row,List.getLast?_concat,Option.isSome_some,Bool.true_and,
      List.length_dropLast,List.length_append,List.length_singleton,Fin.val_one,Fin.val_zero]
    split_ifs <;> simp only [decide_eq_true_eq] <;> omega

private theorem here_eq (w : Word α) (h : ℕ) (i : Fin 12) :
    here (row w h).pulse i = true ↔ index w.length h i = w.length := by
  simp only [here,row,index,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

private theorem before (w : Word α) (j : ℤ) (ne : j ≠ w.length) :
    read w.dropLast j = read w j := by
  unfold read
  split
  · rw [List.getElem?_dropLast]
    split
    · rfl
    exact (List.getElem?_eq_none (by omega)).symm
  rfl

private theorem right (w : Word α) : read w w.length = w.getLast? := by
  rw [read,List.getLast?_eq_getElem?]
  split
  · rw [show ((w.length:ℤ)-1).toNat = w.length-1 by omega]
  exact (List.getElem?_eq_none (by omega)).symm

theorem update_eq (w : Word α) (h : ℕ) :
    update (row w.dropLast.dropLast h) (row w.dropLast h) (row w h) = row w (h+1) := by
  unfold update
  rw [clock_eq]
  refine congrArg (Cell.mk w.getLast? (row w (h+1)).pulse) ?_
  funext i
  change (if w.getLast?.isNone then _ else _) = read w (index w.length (h+1) i)
  split
  · have len : w.length = 0 := by
      cases w using List.reverseRecOn <;> simp_all
    exact (outside (by unfold index; omega)).symm
  have pos : 0 < w.length := by
    cases w <;> simp_all
  split
  next e => rw [(here_eq ..).mp e,right]; rfl
  next e =>
    have ne := mt (here_eq ..).mpr e
    split
    next lt =>
      change read w.dropLast.dropLast (index w.dropLast.dropLast.length h ⟨i.val+6,_⟩) = _
      by_cases single : w.length = 1
      · rw [outside (w := w.dropLast.dropLast) (by simp only [List.length_dropLast]; omega),
          outside (by unfold index; omega)]
      rw [show index w.dropLast.dropLast.length h ⟨i.val+6,by omega⟩ = index w.length (h+1) i
            by simp only [index,List.length_dropLast]; omega,
        before _ _ (by simp only [List.length_dropLast,index]; omega),before _ _ ne]
    next ge =>
      change read w.dropLast (index w.dropLast.length h ⟨i.val-3,_⟩) = _
      rw [show index w.dropLast.length h ⟨i.val-3,by omega⟩ = index w.length (h+1) i
            by simp only [index,List.length_dropLast]; omega,before _ _ ne]

end CellularAutomata.UniformLocal.Pace.Packing.Post
