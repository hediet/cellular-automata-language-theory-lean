import CellularAutomata.defs

/-!
# Alternating sweeps inside a marked interval

A missing neighbour denotes an end mark, not the exterior of the
simulated automaton. At an end the head can turn in place or stop.
One sweep takes exactly one local update per cell, including the turn.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

variable {A X L R S : Type}

def sweep (f : S → A → S × X) (s : S) : Word A → S × Word X
  | [] => (s,[])
  | a :: w =>
    let d := f s a
    let e := sweep f d.1 w
    (e.1,d.2 :: e.2)

@[simp] theorem sweep_length (f : S → A → S × X) (s : S) (w : Word A) :
    (sweep f s w).2.length = w.length := by
  induction w generalizing s <;> simp_all [sweep]

theorem sweep_append (f : S → A → S × X) (s : S) (u v : Word A) :
    sweep f s (u ++ v) =
      let d := sweep f s u
      let e := sweep f d.1 v
      (e.1,d.2 ++ e.2) := by
  induction u generalizing s <;> simp_all [sweep]

structure Shuttle (X L R : Type) where
  left : L → X → L × X
  right : R → X → R × X
  atLeft : L → Option R
  atRight : R → Option L

namespace Shuttle

abbrev Site (X L R : Type) := X × Option L × Option R

variable (M : Shuttle X L R)

def step (l : Option (Site X L R)) (c : Site X L R) (r : Option (Site X L R)) :
    Site X L R :=
  let west (a : Site X L R) := a.2.1.map fun q => M.left q a.1
  let east (a : Site X L R) := a.2.2.map fun q => M.right q a.1
  let out := ((west c).map Prod.snd).or ((east c).map Prod.snd)
  (out.getD c.1,
   r.elim ((east c).bind fun d => M.atRight d.1) (fun a => (west a).map Prod.fst),
   l.elim ((west c).bind fun d => M.atLeft d.1) (fun a => (east a).map Prod.fst))

private def row (l : Option (Site X L R)) : Word (Site X L R) → Word (Site X L R)
  | [] => []
  | c :: w => M.step l c w.head? :: row (some c) w

def tick := M.row none

def quiet (w : Word X) : Word (Site X L R) := w.map fun a => (a,none,none)

def east (r : Option R) : Word X → Word (Site X L R)
  | [] => []
  | a :: w => (a,none,r) :: quiet w

def west (l : Option L) (w : Word X) : Word (Site X L R) :=
  match w.reverse with
  | [] => []
  | a :: v => quiet v.reverse ++ [(a,l,none)]

private theorem rest (a : X) (l : Option L) (w : Word X) :
    M.row (some (a,l,none)) (quiet w) = quiet w := by
  induction w generalizing a l with
  | nil => rfl
  | cons x w ih =>
    rw [show quiet (L := L) (R := R) (x :: w) = (x,none,none) :: quiet w from rfl,row,ih]
    cases w <;> rfl

theorem stopped (w : Word X) : M.tick (quiet w) = quiet w := by
  cases w with
  | nil => rfl
  | cons a w =>
    rw [tick,show quiet (L := L) (R := R) (a :: w) = (a,none,none) :: quiet w from rfl,
      row,rest]
    cases w <;> rfl

theorem preserved {Y : Type} (f : X → Y)
    (left : ∀ q a, f (M.left q a).2 = f a) (right : ∀ q a, f (M.right q a).2 = f a)
    (w : Word (Site X L R)) (n : ℕ) :
    (M.tick^[n] w).map (f ∘ Prod.fst) = w.map (f ∘ Prod.fst) := by
  have one (v : Word (Site X L R)) (l : Option (Site X L R)) :
      (M.row l v).map (f ∘ Prod.fst) = v.map (f ∘ Prod.fst) := by
    induction v generalizing l with
    | nil => rfl
    | cons c v ih =>
      rw [row,List.map_cons,List.map_cons,ih]
      obtain ⟨x,_|a,_|b⟩ := c <;> simp [step,left,right]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',tick,one]; exact ih

private theorem pass (u : Word X) (l : Option (Site X L R))
    (off : l.bind (fun c => c.2.2) = none) (a : X) (q : R) (v : Word X) :
    M.row l (quiet u ++ (a,none,some q) :: quiet v) =
      quiet u ++ ((M.right q a).2,if v.isEmpty then M.atRight (M.right q a).1 else none,none)
        :: east (some (M.right q a).1) v := by
  induction u generalizing l with
  | nil =>
    have no : ∀ r, (M.step l (a,none,some q) r).2.2 = none := by
      cases l with
      | none => exact fun _ => rfl
      | some c => change c.2.2 = none at off; simp [step,off]
    simp only [quiet,List.map_nil,List.nil_append,row]
    refine congrArg₂ List.cons ?_ ?_
    · refine Prod.ext rfl (Prod.ext ?_ (no _))
      cases v <;> rfl
    cases v with
    | nil => rfl
    | cons x w =>
      change M.row _ ((x,none,none) :: quiet w) = _
      rw [row,rest]
      cases w <;> rfl
  | cons x u ih =>
    change M.row l ((x,none,none) :: (quiet u ++ _)) =
      (x,none,none) :: (quiet u ++ _)
    rw [row,ih _ rfl]
    refine congrArg (· :: _) (Prod.ext rfl (Prod.ext ?_ ?_))
    · cases u <;> rfl
    cases l with
    | none => rfl
    | some c => change c.2.2 = none at off; simp [step,off]

private theorem back (u : Word X) (l : Option (Site X L R))
    (off : l.bind (fun c => c.2.2) = none) (a : X) (q : L) (v : Word X) :
    M.row l (quiet u ++ (a,some q,none) :: quiet v) =
      west (some (M.left q a).1) u ++
        ((M.left q a).2,none,if l.isNone && u.isEmpty then M.atLeft (M.left q a).1 else none)
        :: quiet v := by
  induction u generalizing l with
  | nil =>
    change M.row l ((a,some q,none) :: quiet v) = _
    rw [row,rest]
    cases l with
    | none => cases v <;> rfl
    | some c =>
      change c.2.2 = none at off
      cases v <;> simp [step,off,quiet,west]
  | cons x u ih =>
    change M.row l ((x,none,none) :: (quiet u ++ _)) = _
    rw [row,ih _ rfl]
    have no : ∀ r, (M.step l (x,none,none) r).2.2 = none := by
      cases l with
      | none => exact fun _ => rfl
      | some c => change c.2.2 = none at off; simp [step,off]
    cases u using List.reverseRecOn with
    | nil =>
      cases l with
      | none => rfl
      | some c =>
        change c.2.2 = none at off
        simp [quiet,step,west,off]
    | append_singleton w b =>
      have eq : ∀ r, (M.step l (x,none,none) (some (r,none,none))) = (x,none,none) :=
        fun _ => Prod.ext rfl (Prod.ext rfl (no _))
      have first : ∃ r s, quiet (L := L) (R := R) (w ++ [b]) = (r,none,none) :: s := by
        cases w <;> simp [quiet]
      obtain ⟨r,s,hs⟩ := first
      rw [hs,List.cons_append,List.head?_cons,eq]
      simp [west,quiet]

private theorem west_cons (l : Option L) (a b : X) (w : Word X) :
    west (R := R) l (a :: b :: w) = (a,none,none) :: west l (b :: w) := by
  simp only [west,List.reverse_cons]
  cases w.reverse <;> simp [quiet]

private theorem forth (u w : Word X) (q : R) (live : w ≠ []) :
    M.tick^[w.length] (quiet u ++ east (some q) w) =
      quiet u ++ west (M.atRight (sweep M.right q w).1) (sweep M.right q w).2 := by
  induction w generalizing u q with
  | nil => contradiction
  | cons a w ih =>
    rw [List.length_cons,Function.iterate_succ_apply,east,tick,pass _ _ _ rfl]
    cases w with
    | nil => rfl
    | cons b w =>
      have next := ih (u ++ [(M.right q a).2]) (M.right q a).1 (by simp)
      simpa [tick,sweep,west_cons,quiet,east] using next

theorem right_run (w : Word X) (q : R) (live : w ≠ []) :
    M.tick^[w.length] (east (some q) w) =
      west (M.atRight (sweep M.right q w).1) (sweep M.right q w).2 :=
  M.forth [] w q live

private theorem returnTrip (w v : Word X) (q : L) (live : w ≠ []) :
    M.tick^[w.length] (west (some q) w.reverse ++ quiet v) =
      east (M.atLeft (sweep M.left q w).1) ((sweep M.left q w).2.reverse ++ v) := by
  induction w generalizing v q with
  | nil => contradiction
  | cons a w ih =>
    rw [List.length_cons,Function.iterate_succ_apply,west,List.reverse_reverse]
    change M.tick^[w.length] (M.tick ((quiet w.reverse ++ [(a,some q,none)]) ++ quiet v)) = _
    rw [List.append_assoc,List.singleton_append,tick,back _ _ _ rfl]
    cases w with
    | nil => rfl
    | cons b w =>
      have next := ih ((M.left q a).2 :: v) (M.left q a).1 (by simp)
      simpa [tick,sweep,quiet] using next

theorem left_run (w : Word X) (q : L) (live : w ≠ []) :
    M.tick^[w.length] (west (some q) w) =
      east (M.atLeft (sweep M.left q w.reverse).1) (sweep M.left q w.reverse).2.reverse := by
  simpa [quiet] using M.returnTrip w.reverse [] q (by simpa)

end Shuttle
end CellularAutomata.UniformLocal.Pace.Packing
