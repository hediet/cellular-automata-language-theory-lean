import CellularAutomata.proofs.advice_theory.chunks.indexed.cells
import CellularAutomata.proofs.uniform_local.pace.edges

/-!
# Indexed payloads and heights of symbolic registers

On either outer path a register has at most one predecessor, but the
direction need not be centered, and the path can stop. Mark all events
of one physical generation. Later steps copy the mark of the chosen
predecessor, or clear it at a literal. Tabulating the surviving marks
recovers the word in order, without materializing an expression tree.
-/

namespace CellularAutomata.Indexed.Records

open UniformLocal CellAutomaton
open Motion (move)
open Flat (near)

set_option linter.concreteInstances false
set_option synthInstance.maxSize 2048

variable {α β γ X : Type} [Alphabet α] [Alphabet β] (T : Table (Option α) (Option β))

private abbrev Tag := Option (T.Slot × T.Event)
private abbrev Cell := T.Event × (T.Slot → Tag T)
private abbrev Instruction (γ : Type) := T.Slot → T.Event → Option (Fin 3 × T.Slot) × Word γ

variable (cmd : Instruction T γ)

private def mark (v : Word α) (j : ℕ) : ℕ → ℤ → T.Slot → Tag T
  | 0,p,i => some (i,T.logCA.comp v j p)
  | r+1,p,i => (cmd i (T.logCA.comp v (j+(r+1)) p)).1.bind fun a =>
      mark v j r (p+move a.1) a.2

private def cell (v : Word α) (j r : ℕ) (p : ℤ) : Cell T :=
  (T.logCA.comp v (j+r) p,mark T cmd v j r p)

private def step (l c r : Cell T) : Cell T :=
  let event := T.logCA.δ l.1 c.1 r.1
  (event,fun i => (cmd i event).1.bind fun a => (near l c r a.1).2 a.2)

private theorem tick (v : Word α) (j r : ℕ) (p : ℤ) :
    let q := cell T cmd v j r
    cell T cmd v j (r+1) p = step T cmd (q (p-1)) (q p) (q (p+1)) := by
  intro q
  have atDir (d : Fin 3) : near (q (p-1)) (q p) (q (p+1)) d = q (p+move d) := by
    fin_cases d <;> simp [near,move,sub_eq_add_neg]
  have event : T.logCA.comp v (j+(r+1)) p = T.logCA.δ (q (p-1)).1 (q p).1 (q (p+1)).1 := by
    rw [← Nat.add_assoc,comp_apply,nextt_succ,next_apply]
    rfl
  refine Prod.ext event (funext fun i => ?_)
  change mark _ _ _ _ (r+1) p i = _
  rw [mark,event]
  simp only [step,atDir]
  rfl

private def tag (v : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) (j : ℕ) :=
  mark T cmd v j (t-j) p i

private def emit (u : Tag T) : Word γ := u.elim [] fun a => (cmd a.1 a.2).2

private theorem here (v : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) :
    emit T cmd (tag T cmd v t p i t) = (cmd i (T.logCA.comp v t p)).2 := by
  rw [tag,Nat.sub_self];rfl

private theorem earlier (v : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) {j : ℕ} (le : j ≤ t) :
    tag T cmd v (t+1) p i j =
      (cmd i (T.logCA.comp v (t+1) p)).1.bind fun a =>
        tag T cmd v t (p+move a.1) a.2 j := by
  unfold tag
  rw [Nat.sub_add_comm le,mark,← Nat.add_assoc,Nat.add_sub_of_le le]

private theorem decode (v : Word α) (out : ℕ → ℤ → T.Slot → Word γ)
    (zero : ∀ p i, out 0 p i = (cmd i (T.logCA.comp v 0 p)).2)
    (next : ∀ t p i, let c := cmd i (T.logCA.comp v (t+1) p)
      out (t+1) p i = (c.1.elim [] fun j => out t (p+move j.1) j.2) ++ c.2)
    (t : ℕ) (p : ℤ) (i : T.Slot) :
    ((List.range (t+1)).map (tag T cmd v t p i)).flatMap (emit T cmd) = out t p i := by
  induction t generalizing p i with
  | zero =>
    change emit T cmd (tag T cmd v 0 p i 0) ++ [] = _
    rw [List.append_nil,here,zero]
  | succ t ih =>
    rw [List.range_succ,List.map_append,List.flatMap_append,List.map_singleton,
      List.flatMap_singleton,here,next]
    congr 1
    let src := (cmd i (T.logCA.comp v (t+1) p)).1
    have eq : (List.range (t+1)).map (tag T cmd v (t+1) p i) =
        (List.range (t+1)).map fun k => src.bind fun a => tag T cmd v t (p+move a.1) a.2 k :=
      List.map_congr_left fun _ hk => earlier T cmd v t p i
        (Nat.le_of_lt_succ (List.mem_range.mp hk))
    rw [eq]
    change _ = src.elim [] _
    cases src with
    | none => simp [List.flatMap_eq_nil_iff,emit]
    | some a => exact ih _ _

variable [Alphabet X] [Collapsed] {v : Word X → Word α} {t j : Word X → ℕ} {p : Word X → ℤ}

private theorem marked (w : Row v) (time : Qty t) (pos : Coord p) (i : T.Slot) (start : Qty j) :
    Letter fun x => tag T cmd (v x) (t x) (p x) i (j x) := by
  have first : Plane fun x => cell T cmd (v x) (j x) 0 := by
    intro Y _ z π hz
    have e := (w.lift π).cell T.logCA (start.lift π) hz
    exact e.map fun a => (a,fun k => some (k,a))
  have h := Plane.evolve (g := fun x => cell T cmd (v x) (j x)) (step T cmd)
    first (fun _ => tick T cmd _ _) (time.sub start) pos
  exact h.map fun c => c.2 i

private theorem read (w : Row v) (time : Qty t) (pos : Coord p) (i : T.Slot)
    (out : Word α → ℕ → ℤ → T.Slot → Word γ)
    (zero : ∀ u p i, out u 0 p i = (cmd i (T.logCA.comp u 0 p)).2)
    (next : ∀ (u : Word α) t p i, let c := cmd i (T.logCA.comp u (t+1) p)
      out u (t+1) p i = (c.1.elim [] fun j => out u t (p+move j.1) j.2) ++ c.2) :
    Row fun x => out (v x) (t x) (p x) i := by
  have tags := Row.range time.succ (fun x => tag T cmd (v x) (t x) (p x) i)
    fun π k => marked T cmd (w.lift π) (time.lift π) (pos.lift π) i k
  exact (tags.flatMap (emit T cmd)).congr fun x _ =>
    decode T cmd (v x) (out (v x)) (zero _) (next _) _ _ _

theorem payload (w : Row v) (time : Qty t) (pos : Coord p) (i : T.Slot) :
    Row fun x => ((T.run (v x) (t x) (p x)).2 i).close.payload :=
  read T (Pace.instruction T) w time pos i (Pace.contents T)
    (fun _ _ _ => rfl) (Pace.output T)

theorem height (w : Row v) (time : Qty t) (pos : Coord p) (i : T.Slot) :
    Qty fun x => ((T.run (v x) (t x) (p x)).2 i).close.height := by
  let f : Instruction T Unit := fun i e => ((Pace.levels T i e).1,
    List.replicate (Pace.levels T i e).2 ())
  refine read T f w time pos i
    (fun u t p i => List.replicate ((T.run u t p).2 i).close.height ())
    (fun _ _ _ => rfl) ?_
  intro u k z a
  simp only [Pace.height_step,List.replicate_add,f]
  cases (Pace.levels T a (T.logCA.comp u (k+1) z)).1 <;> rfl

theorem summary (w : Row v) (time : Qty t) (pos : Coord p) :
    Letter fun x => T.summary (T.run (v x) (t x) (p x)) := by
  exact ((w.cell T.logCA time.succ pos).map (Sum.elim (fun _ => default)
    (fun row => row 1))).congr fun _ => by rw [T.log_succ];rfl

end CellularAutomata.Indexed.Records
