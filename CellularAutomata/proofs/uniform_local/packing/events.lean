import CellularAutomata.proofs.uniform_local.packing.discards

/-!
# Reading the right edge with a fixed finite observer

At each slot the observer uses the table control and the *evaluated*
registers only. Traverse the finite update expression from its rightmost
leaf back to its root. On an exact tall hit this recovers an incoming
register and exactly the logical events between the two heights.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open UnitRate (row at_dir run_step)
open Motion (move)

variable {α β E R : Type} (C : CellAutomaton (Option β) (Option E))

def event (y : Word β) (h : ℕ) := C.project ((tip h y).eval C)

/-- The events strictly after `a`, through `b` inclusive. -/
def between (y : Word β) (a b : ℕ) :=
  (List.range' (a+1) (b-a)).filterMap (event C y)

theorem between_empty (y : Word β) {a b : ℕ} (le : b ≤ a) :
    between C y a b = [] := by simp [between,Nat.sub_eq_zero_of_le le]

theorem join (y : Word β) {a b h : ℕ} (ab : a ≤ b) (bh : b ≤ h) :
    between C y a b ++ between C y b h = between C y a h := by
  unfold between
  rw [← List.filterMap_append,show b+1 = a+1+(b-a) by omega,List.range'_append_1]
  rw [show b-a+(h-b) = h-a by omega]

private theorem append (y : Word β) {a h : ℕ} (le : a ≤ h) :
    between C y a h ++ (event C y (h+1)).toList = between C y a (h+1) := by
  rw [← join C y le (Nat.le_succ h)]
  have one : between C y h (h+1) = (event C y (h+1)).toList := by
    rw [between,Nat.add_sub_cancel_left,List.range'_succ,List.range'_zero]
    cases e : event C y (h+1) <;> simp [e]
  rw [one]

def follow (v : R → C.Q) : Term (Option β ⊕ R) → Option R × Word E
  | .leaf (.inl _) => (none,[])
  | .leaf (.inr j) => (some j,[])
  | .node l m r =>
    let prev := follow v r
    (prev.1,prev.2 ++ (C.project ((Term.node l m r).plug C v)).toList)

private theorem read_step (f : R → Term (Option β ⊕ Empty)) (u : Term (Option β ⊕ R))
    {h : ℕ} {y : Word β} (hit : (u.fill f).close = tip h y) (big : u.height < h) :
    ∃ j, follow C (fun i => (f i).plug C Empty.elim) u =
        (some j,between C y (h-u.height) h) ∧
      (f j).close = tip (h-u.height) y := by
  induction u generalizing h with
  | leaf x =>
    cases x with
    | inl =>
      cases h with
      | zero => omega
      | succ => contradiction
    | inr j =>
      exact ⟨j,by rw [Term.height,Nat.sub_zero,between_empty C y le_rfl]; rfl,hit⟩
  | node l m r _ _ ih =>
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    have right := hit
    rw [Term.fill,Term.close,tip,Term.node.injEq] at right
    rw [Term.height] at big
    obtain ⟨j,cmd,prev⟩ := ih right.2.2 (by omega)
    refine ⟨j,?_,by rw [Term.height,Nat.succ_sub_succ_eq_sub]; exact prev⟩
    have obs : C.project ((Term.node l m r).plug C (fun i => (f i).plug C Empty.elim)) =
        event C y (h+1) := by
      rw [event,← hit,Term.eval_close,Term.plug_fill]
    rw [follow,cmd,obs,Term.height,Nat.succ_sub_succ_eq_sub]
    exact congrArg (Prod.mk (some j)) (append C y (Nat.sub_le ..))

variable (T : Table (Option α) (Option β)) (x : Word α)

def inspect (t : ℕ) (p : ℤ) (i : T.Slot) : Option (Fin 3 × T.Slot) × Word E :=
  let cells := fun d => (T.compile C).nextt x t (p+move d)
  let u := (T.step (fun d => (cells d).1)).2 i
  follow C (fun j => (cells j.1).2 j.2) u

private theorem inspect_eq (t : ℕ) (p : ℤ) (i : T.Slot) :
    inspect C T x t p i =
      follow C (fun j => ((row T x t p j.1).2 j.2).plug C Empty.elim)
        ((T.step fun d => (row T x t p d).1).2 i) := by
  simp only [inspect,← T.interpret_run,← at_dir T x t p,Table.interpret,Table.map,
    Function.comp_apply]

variable {T x} {s t h D : ℕ} {p : ℤ} {i : T.Slot} {y : Word β}

theorem inspect_step (cost : Bounds T D) (hit : Holds T x (t+1) p i h y) (tall : D < h) :
    ∃ j : Fin 3 × T.Slot, ∃ a, a ≤ h ∧ h ≤ a+D ∧
      inspect C T x t p i = (some j,between C y a h) ∧
      Holds T x t (p+move j.1) j.2 a y := by
  rw [Holds,run_step] at hit
  let u := (T.step fun d => (row T x t p d).1).2 i
  have le : u.height ≤ D := cost.right _ _
  obtain ⟨j,eq,prev⟩ := read_step C _ u hit (le.trans_lt tall)
  exact ⟨j,h-u.height,by omega,by omega,(inspect_eq ..).trans eq,
    by rwa [Holds,← at_dir]⟩

theorem inspect_before {w : Word α} (pre : w <+: x)
    (inside : t+1+p.natAbs < w.length) (i : T.Slot) :
    inspect C T x t p i = inspect C T w t p i := by
  have same : row T x t p = row T w t p := by
    funext d
    have := UnitRate.bounds d
    rw [at_dir,at_dir,same_run T pre (by omega)]
  rw [inspect_eq,inspect_eq,same]

end CellularAutomata.UniformLocal.Pace.Packing
