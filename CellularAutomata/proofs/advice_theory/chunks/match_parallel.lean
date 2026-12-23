import CellularAutomata.proofs.advice_theory.chunks.sections
import CellularAutomata.proofs.uniform_local.packing.shuttle

/-!
# Independent shuttles on a single planner line

The frame ends double as masks for both neighbours. The same gate runs
on every frame on every tick; the time bound is a maximum, not a sum.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {X A L R : Type}

namespace Matching

open Shuttle

variable (M : Shuttle A L R)

private def mask : Section.Gate (Option (Site A L R)) (Option (Site A L R)) :=
  fun l c r => c.map fun a => M.step l.join a r.join

private def continueAt {B : Type} (f : Word B → Word B) (l : Option B) (w : Word B) :=
  l.elim (f w) fun a => (f (a :: w)).tail

private theorem apply_cons {B : Type} (r : Section.Gate B B) (l : Option B) (a : B) (w : Word B) :
    continueAt (Section.apply r) l (a :: w) =
      r l a w.head? :: continueAt (Section.apply r) (some a) w := by
  cases l <;> simp [continueAt,Section.apply,List.mapIdx_cons,List.head?_eq_getElem?]

private theorem tick_cons (l : Option (Site A L R)) (a : Site A L R) (w : Word (Site A L R)) :
    continueAt M.tick l (a :: w) =
      M.step l a w.head? :: continueAt M.tick (some a) w := by
  cases l <;> rfl

private theorem field (w : Word (Site A L R)) (v : Word (Option (Site A L R)))
    (l : Option (Option (Site A L R))) :
    continueAt (Section.apply (mask M)) l (enclose w ++ v) =
      enclose (continueAt M.tick l.join w) ++ Section.apply (mask M) v := by
  induction w generalizing l with
  | nil =>
    change continueAt _ _ (none :: v) = _
    rw [apply_cons]
    have empty : continueAt M.tick l.join [] = [] := by cases l.join <;> rfl
    rw [empty]
    have same : continueAt (Section.apply (mask M)) (some none) v = Section.apply (mask M) v := by
      cases v with
      | nil => rfl
      | cons a v =>
        change _ = continueAt (Section.apply (mask M)) none (a :: v)
        rw [apply_cons,apply_cons]
        rfl
    rw [same]; rfl
  | cons a w ih =>
    change continueAt _ _ (some a :: (enclose w ++ v)) = _
    rw [apply_cons,tick_cons,ih]
    have peek : (enclose w ++ v).head?.join = w.head? := by cases w <;> rfl
    simp only [mask,Option.map_some,peek]
    rfl

private theorem together (s : List X) (w : X → Word (Site A L R)) (t : ℕ) :
    (Section.apply (mask M))^[t] (s.flatMap (enclose ∘ w)) =
      s.flatMap fun x => enclose (M.tick^[t] (w x)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    clear ih
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [List.flatMap_cons,List.flatMap_cons,Function.iterate_succ_apply']
      change continueAt (Section.apply (mask M)) none _ = _
      rw [field,ih]
      rfl

end Matching

open Matching

set_option synthInstance.maxSize 2048 in
theorem Frames.shuttles [Alphabet A] [Alphabet L] [Alphabet R]
    {J : ℕ → List X} {input output : X → Word A} {k : X → ℕ} {K : ℕ}
    (h : Frames J input) (M : Shuttle A L R) (q : L)
    (time : ∀ b x, x ∈ J b → k x ≤ K*(b+1))
    (done : ∀ x, M.tick^[k x] (Shuttle.west (some q) (input x)) = Shuttle.quiet (output x)) :
    Frames J output := by
  let start := fun x => Shuttle.west (R := R) (some q) (input x)
  let finish := fun x => Shuttle.quiet (L := L) (R := R) (output x)
  have load : Frames J start := by
    have one := h.length.const 1
    have rest := (h.rev.drop one).rev.map fun a => (a,(none : Option L),(none : Option R))
    have head := (h.rev.take one).map fun a => (a,some q,(none : Option R))
    refine (rest.append head).congr fun x => ?_
    dsimp only [start,Shuttle.west]
    cases (input x).reverse <;> rfl
  have run (b t) (enough : K*(b+1) ≤ t) :
      (Section.apply (mask M))^[t] ((J b).flatMap (enclose ∘ start)) =
        (J b).flatMap (enclose ∘ finish) := by
    rw [together]
    apply List.flatMap_congr
    intro x hx
    rw [← Nat.sub_add_cancel ((time b x hx).trans enough),Function.iterate_add_apply]
    unfold start
    rw [done,Function.iterate_fixed (M.stopped _)]
    rfl
  have result : Frames J finish := Built.loop (row := tape)
    (init := fun b => (J b).flatMap (enclose ∘ start))
    (finish := fun b => (J b).flatMap (enclose ∘ finish))
    load (Section.local_apply (mask M)) K run
  exact (result.map Prod.fst).congr fun x => by simp [finish,Shuttle.quiet,Function.comp_def]

end CellularAutomata.Advice.Unary
