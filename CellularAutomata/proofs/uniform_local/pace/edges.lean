import CellularAutomata.proofs.uniform_local.unit.terms

/-!
# The two outer paths of an arbitrary opaque computation

One physical step can spend several levels of the target tree, or none.
Descent through the right branch preserves the right endpoint. Descent
through the left branch removes two positions per level. In either case
a sufficiently tall target tree has to reach an incoming register.
-/

namespace CellularAutomata.UniformLocal

namespace Pace

open UnitRate (row at_dir run_step)
open Motion (move)

variable {α β R : Type}

private def span : Term β → ℕ
  | .leaf _ => 0
  | .node l _ r => max (span l) (span r) + 1

private def source (left : Bool) : Term (β ⊕ R) → Option R
  | .leaf (.inl _) => none
  | .leaf (.inr j) => some j
  | .node l _ r => if left then source left l else source left r

private def cut (left : Bool) (v : Word β) (d : ℕ) :=
  if left then v.take (v.length-2*d) else v

private theorem peel (left : Bool) (f : R → Term (Option β ⊕ Empty))
    (u : Term (Option β ⊕ R)) {h : ℕ} {v : Word β}
    (hit : (u.fill f).close = tip h v) (large : span u < h) :
    ∃ j d, source left u = some j ∧ d ≤ span u ∧ (f j).close = tip (h-d) (cut left v d) := by
  induction u generalizing h v with
  | leaf x =>
    cases x with
    | inl =>
      cases h with
      | zero => omega
      | succ => contradiction
    | inr j =>
      refine ⟨j,0,rfl,le_rfl,?_⟩
      simpa [cut,Term.fill] using hit
  | node l c r hl _ hr =>
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    rw [Term.fill,Term.close,tip,Term.node.injEq] at hit
    rw [span] at large
    cases left
    · obtain ⟨j,d,ref,bound,eq⟩ := hr hit.2.2 (by omega)
      exact ⟨j,d+1,ref,by rw [span];omega,by simpa [cut] using eq⟩
    · obtain ⟨j,d,ref,bound,eq⟩ := hl hit.1 (by omega)
      refine ⟨j,d+1,ref,by rw [span];omega,?_⟩
      rw [Nat.succ_sub_succ_eq_sub]
      have same : cut true v.dropLast.dropLast d = cut true v (d+1) := by
        simp only [cut,ite_true,List.dropLast_eq_take,List.take_take,List.length_take]
        congr 1
        omega
      rw [← same,eq]

private def emit (last : R → Option β) : Term (Option β ⊕ R) → Word β
  | .leaf (.inl a) => a.toList
  | .leaf (.inr _) => []
  | .node l c r => emit last l ++ (c.edge last).toList ++ (r.edge last).toList

private theorem expansion (f : R → Term (Option β ⊕ Empty)) (u : Term (Option β ⊕ R)) :
    (u.fill f).close.payload =
      ((source true u).elim [] fun j => (f j).close.payload) ++ emit (fun j => (f j).close.last) u := by
  induction u with
  | leaf x => cases x <;> simp [source,emit,Term.fill,Term.close,Term.payload]
  | node l c r hl _ _ =>
    simp only [Term.fill,Term.close,Term.payload,hl,source,ite_true,emit,
      Term.edge_fill,List.append_assoc]

private theorem depth (f : R → Term (Option β ⊕ Empty)) (u : Term (Option β ⊕ R)) :
    (u.fill f).close.height =
      ((source false u).elim 0 fun j => (f j).close.height) + u.height := by
  induction u with
  | leaf x => cases x <;> rfl
  | node _ _ r _ _ ih => exact congrArg Nat.succ ih

variable (T : Table (Option α) (Option β))

def Holds (w : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) (h : ℕ) (v : Word β) :=
  ((T.run w t p).2 i).close = tip h v

def contents (w : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) :=
  ((T.run w t p).2 i).close.payload

def instruction (i : T.Slot) : T.Event → Option (Fin 3 × T.Slot) × Word β
  | .inl a => (none,((T.beginCell a).2 i).close.payload)
  | .inr s =>
    let u := (T.step fun j => (s j).1).2 i
    (source true u,emit (fun j => (s j.1).2 j.2) u)

/-- The right path contributes a height increment instead of a payload block. -/
def levels (i : T.Slot) : T.Event → Option (Fin 3 × T.Slot) × ℕ
  | .inl a => (none,((T.beginCell a).2 i).close.height)
  | .inr s =>
    let u := (T.step fun j => (s j).1).2 i
    (source false u,u.height)

structure Bounds (D : ℕ) : Prop where
  initial : ∀ a i, span ((T.start a).2 i) ≤ D
  step : ∀ d i, span ((T.step d).2 i) ≤ D

private theorem right_le (u : Term β) : u.height ≤ span u := by
  induction u with
  | leaf => exact le_rfl
  | node l _ r _ _ ih =>
    exact Nat.succ_le_succ (ih.trans (le_max_right ..))

theorem Bounds.right {T : Table (Option α) (Option β)} {D : ℕ}
    (b : Bounds T D) (d : Fin 3 → T.Control) (i : T.Slot) :
    ((T.step d).2 i).height ≤ D :=
  (right_le _).trans (b.step d i)

theorem bounded [Alphabet α] : ∃ D, Bounds T D := by
  let a := fun j : Option α × T.Slot => span ((T.start j.1).2 j.2)
  let s := fun j : (Fin 3 → T.Control) × T.Slot => span ((T.step j.1).2 j.2)
  exact ⟨Finset.univ.sup a + Finset.univ.sup s,
    fun x i => Nat.le_add_right_of_le (Finset.le_sup (f := a) (Finset.mem_univ (x,i))),
    fun d i => Nat.le_add_left_of_le (Finset.le_sup (f := s) (Finset.mem_univ (d,i)))⟩

variable {T} {w : Word α} {t h D : ℕ} {p : ℤ} {i : T.Slot} {v : Word β}

theorem initial (b : Bounds T D) (hit : Holds T w 0 p i h v) : h ≤ D := by
  by_contra! tall
  let a := word_to_config w p
  obtain ⟨j,_⟩ := peel false Empty.elim ((T.start a).2 i) hit ((b.initial a i).trans_lt tall)
  exact j.elim

variable [Alphabet α] [Alphabet β]

theorem output (T : Table (Option α) (Option β)) (w : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) :
    let c := instruction T i (T.logCA.comp w (t+1) p)
    contents T w (t+1) p i =
      (c.1.elim [] fun j => contents T w t (p+move j.1) j.2) ++ c.2 := by
  rw [T.log_succ]
  simp only [contents,run_step,expansion,instruction,Function.comp_apply,Table.summary,Table.map]
  simp only [← at_dir T w t p,row]

theorem height_step (T : Table (Option α) (Option β)) (w : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) :
    let c := levels T i (T.logCA.comp w (t+1) p)
    ((T.run w (t+1) p).2 i).close.height =
      (c.1.elim 0 fun j => ((T.run w t (p+move j.1)).2 j.2).close.height) + c.2 := by
  rw [T.log_succ]
  simp only [run_step,depth,levels,Function.comp_apply,Table.summary,Table.map]
  simp only [← at_dir T w t p,row]

theorem descend (b : Bounds T D) (hit : Holds T w (t+1) p i h v) (tall : D < h)
    (left : Bool) :
    ∃ (j : Fin 3 × T.Slot) (d : ℕ), d ≤ D ∧
      Holds T w t (p+move j.1) j.2 (h-d) (if left then v.take (v.length-2*d) else v) ∧
      (left = true → (instruction T i (T.logCA.comp w (t+1) p)).1 = some j) := by
  let s := row T w t p
  let u := (T.step fun j => (s j).1).2 i
  let f := fun j : Fin 3 × T.Slot => (s j.1).2 j.2
  have small : span u ≤ D := b.step _ _
  obtain ⟨j,d,ref,cost,eq⟩ := peel left f u hit (small.trans_lt tall)
  refine ⟨j,d,cost.trans small,?_,?_⟩
  · unfold Holds
    rwa [← at_dir]
  · rintro rfl
    rw [T.log_succ]
    exact ref

theorem height (b : Bounds T D) (hit : Holds T w t p i h v) : h ≤ D*(t+1) := by
  induction t generalizing p i h with
  | zero => simpa using initial b hit
  | succ t ih =>
    rw [Nat.mul_succ]
    by_cases tall : D < h
    · obtain ⟨j,d,cost,prev,_⟩ := descend b hit tall false
      have := ih prev
      omega
    omega

end Pace

/-- Only exact tall cones containing at least `h` positions are timed.
The definition places no upper bound on the number of target levels
advanced in a tick, nor does it require a stationary register path. -/
def Table.BoundedLag {α β : Type} (T : Table (Option α) (Option β)) :=
  ∃ B : ℕ, ∀ {w t p i h v}, B ≤ h → h ≤ List.length v →
    Pace.Holds T w t p i h v → t ≤ h+B

end CellularAutomata.UniformLocal
