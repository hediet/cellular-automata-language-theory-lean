import CellularAutomata.proofs.advice_theory.chunks.indexed.cells
import CellularAutomata.proofs.uniform_local.pace.voters

/-!
# Addressing one intact register history

The two moving marks and the sign of the cell identify one folded
frame, even outside the input. Project the entire history to that
frame before simulating the table. Every query follows the same
predecessors, rather than taking a union of possible answers.
-/

namespace CellularAutomata.Indexed.History

open UniformLocal Diagonal Diagonal.History
open Flat (near)
open Motion (move)

set_option linter.concreteInstances false
set_option synthInstance.maxSize 2048

private abbrev Signals := Bool × Bool × Bool

private def marks (j t : ℕ) (p : ℤ) : Signals :=
  (decide (0 ≤ p),decide (p+t+1 = j),decide ((t:ℤ)-p = j))

private def marked (s : Signals) := if s.1 then s.2.1 else s.2.2

private theorem hit (j t : ℕ) (p : ℤ) :
    marked (marks j t p) = (frame t p + 1 == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [marked,marks,frame,decide_eq_true_eq,beq_iff_eq]
  split <;> simp only [decide_eq_true_eq] <;> omega

private def shift (l c r : Signals) : Signals := (c.1,r.2.1,l.2.2)

private theorem shifted (j t : ℕ) (p : ℤ) :
    marks j (t+1) p = shift (marks j t (p-1)) (marks j t p) (marks j t (p+1)) := by
  simp only [marks,shift,Prod.mk.injEq,decide_eq_decide,true_and]
  omega

variable {X α β : Type} [Alphabet α] [Alphabet β] (T : Table (Option α) (Option β))

private abbrev Cell := Signals × memory T (budget T) (Chunk T)

private def state (v : Word α) (j t : ℕ) (p : ℤ) : Cell T :=
  (marks j t p,project T (fun h => h j) (data T v t p))

private def value (s : Cell T) (i : T.Slot) : Chunk T :=
  let cmd := finish (s.2.2.2 i)
  if marked s.1 then cmd.2 else cmd.1.elim (blank T) Prod.snd

private theorem value_eq (v : Word α) (j t : ℕ) (p : ℤ) (i : T.Slot) :
    value T (state T v j t p) i = line T v t p i j := by
  let g := fun h : Line T => h j
  have eq : finish ((state T v j t p).2.2.2 i) =
      rename (Prod.map id g) (command T v t p i) :=
    (relabel_finish (Prod.map id g) _).symm
  simp only [value,eq,show (state T v j t p).1 = marks j t p from rfl,hit,line,write,rename]
  cases (command T v t p i).1 <;> rfl

private def step (l c r : Cell T) : Cell T :=
  (shift l.1 c.1 r.1,update T (fun d => (near l c r d).2) fun d => value T (near l c r d))

private theorem tick (v : Word α) (j t : ℕ) (p : ℤ) :
    let q := state T v j t
    state T v j (t+1) p = step T (q (p-1)) (q p) (q (p+1)) := by
  intro q
  have atDir (d : Fin 3) : near (q (p-1)) (q p) (q (p+1)) d = q (p+move d) := by
    fin_cases d <;> simp [near,move,sub_eq_add_neg]
  refine Prod.ext (shifted ..) ?_
  change project T _ (data T v (t+1) p) = update T
    (fun d => (near (q (p-1)) (q p) (q (p+1)) d).2)
    fun d => value T (near (q (p-1)) (q p) (q (p+1)) d)
  rw [data,project_update]
  simp only [atDir]
  refine congrArg₂ (update T) rfl ?_
  funext d i
  exact (value_eq T v j t (p+move d) i).symm

variable [Alphabet X] [Collapsed] {v : Word X → Word α} {a t j : Word X → ℕ} {p : Word X → ℤ}

theorem lookup (w : Row v) (time : Qty t) (pos : Coord p) (i : T.Slot) (index : Qty j) :
    Letter fun x => line T (v x) (t x) (p x) i (j x) := by
  let _ : Alphabet (memory T (budget T) (Chunk T)) := by unfold memory;infer_instance
  have first : Plane fun x => state T (v x) (j x) 0 := by
    intro Y _ z π hz
    have k := (index.lift π).coord
    have flags := (Letter.bit hz.nonneg).pair
      ((Letter.bit ((hz.add (Coord.const 1)).eq k)).pair (Letter.bit (hz.neg.eq k)))
    have mem := ((w.lift π).config hz).map (init (X := Chunk T) T (budget T))
    exact (flags.pair mem).congr fun x => by simp [state,data,project_init,marks]
  have result := Plane.evolve (g := fun x => state T (v x) (j x)) (step T)
    first (fun _ => tick T _ _) time pos
  exact (result.map fun s => value T s i).congr fun _ => value_eq ..

private theorem point (cut : Qty a) (time : Qty t) (b c : Bool) :
    Coord fun w => Pace.Frame.point (a w) (t w) b c := by
  have h := ((cut.coord.sub (Coord.const 1)).sub time.coord).sub
    (Coord.const (if b then 0 else 1))
  cases c
  · exact (Coord.const (-1)).sub h
  exact h

theorem read (w : Row v) (cut : Qty a) (time : Qty t) (d : Pace.Frame.Address T) :
    Row fun x => Pace.Frame.read T (v x) (a x) (t x) d := by
  have pos := point cut time d.1 d.2.1
  have blocks := Row.range w.length
    (fun x r => line T (v x) (t x) (Pace.Frame.point (a x) (t x) d.1 d.2.1) d.2.2 (r+1))
    fun π r => lookup T (w.lift π) (time.lift π) (pos.lift π) d.2.2 r.succ
  exact blocks.flatMap unpack

end CellularAutomata.Indexed.History
