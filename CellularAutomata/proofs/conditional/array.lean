import CellularAutomata.proofs.conditional.words
import CellularAutomata.proofs.basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype

/-!
# A fixed alphabet of synchronous array instructions

Each letter of a program is one radius-one rule on eight bits. The same
rule runs at all sites. There is no dependence of this alphabet on the
number of states of the real-time machine we will later simulate.
-/

namespace CellularAutomata.Separation

structure Cell where
  origin : Bool := false
  arg : Bool := false
  anchor : Bool := false
  data : Bool := false
  scratch : Bool := false
  term : Bool := false
  fresh : Bool := false
  answer : Bool := false
  deriving DecidableEq, Inhabited

instance : Fintype Cell := by
  letI : Fintype ((_ : Bool) × (_ : Bool) × (_ : Bool) × Bool) := inferInstance
  exact derive_fintype% _

abbrev Op := Cell → Cell → Cell → Cell
abbrev Code := List Op
abbrev Row := Config Cell

def start (input : Word Bool) : Row := fun p =>
  { origin := decide (p = 0)
    arg := if 0 < p then input[p.toNat-1]?.getD false else false }

theorem start_pad (bits : Word Bool) (k : ℕ) :
    start (bits ++ List.replicate k false) = start bits := by
  have same (i : ℕ) : (bits ++ List.replicate k false)[i]?.getD false = bits[i]?.getD false := by
    by_cases early : i < bits.length
    · rw [List.getElem?_append_left early]
    · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show bits.length ≤ i by omega),
        List.getElem?_replicate]
      split <;> rfl
  funext p
  simp only [start, same]

def tick (op : Op) (s : Row) : Row :=
  fun p => op (s (p-1)) (s p) (s (p+1))

def run (code : Code) (s : Row) := code.foldl (fun row op => tick op row) s

def eval (code : Code) (input : Word Bool) : Bool := (run code (start input) 0).answer

@[simp] theorem run_nil (s : Row) : run [] s = s := rfl

@[simp] theorem run_cons (op : Op) (code : Code) (s : Row) :
    run (op :: code) s = run code (tick op s) := rfl

@[simp] theorem run_append (a b : Code) (s : Row) : run (a ++ b) s = run b (run a s) :=
  List.foldl_append

def localOp (f : Cell → Cell) : Op := fun _ c _ => f c

@[simp] theorem local_tick (f : Cell → Cell) (s : Row) (p : ℤ) :
    tick (localOp f) s p = f (s p) := rfl

def idle := localOp id

@[simp] theorem tick_idle (s : Row) : tick idle s = s := rfl

def repeatCode (n : ℕ) (code : Code) : Code :=
  (List.replicate n ()).flatMap (fun _ => code)

@[simp] theorem repeat_zero (code : Code) : repeatCode 0 code = [] := rfl

theorem repeat_succ (n : ℕ) (code : Code) :
    repeatCode (n+1) code = code ++ repeatCode n code := by
  rw [repeatCode, List.replicate_succ, List.flatMap_cons]; rfl

theorem repeat_succ_right (n : ℕ) (code : Code) :
    repeatCode (n+1) code = repeatCode n code ++ code := by
  simp [repeatCode, List.replicate_add]

@[simp] theorem repeat_length (n : ℕ) (code : Code) :
    (repeatCode n code).length = n*code.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [repeat_succ_right, List.length_append, ih, Nat.succ_mul]

theorem pass_repeat {X : Type} [Register X] {n : X → ℕ} (h : Pass n) (code : Code) :
    Pass (fun x => repeatCode (n x) code) :=
  (h.replicate ()).flatMap (fun _ => code)

/-! At the very end no evaluator oracle is needed. Run the final
program by shrinking its finite cone, one ordinary zip per pair of
neighboring tracks. This is a polynomial-cost word program. -/
namespace Cone

def step (row : List Cell) (op : Op) :=
  List.zipWith (fun pair right => op pair.1 pair.2 right)
    (List.zipWith Prod.mk row row.tail) row.tail.tail

private theorem step_pass (op : Op) : Pass (fun row => step row op) :=
  ((((Pass.identity.pair Pass.tail).thenDo (Pass.zip Prod.mk)).pair
    (Pass.tail.thenDo Pass.tail)).thenDo
      (Pass.zip (fun (pair : Cell × Cell) right => op pair.1 pair.2 right)))

theorem reduce (code : Code) (s : Row) (row : List Cell)
    (window : ∀ i : ℕ, i ≤ 2*code.length → row[i]? = some (s (i - (code.length : ℤ)))) :
    (code.foldl step row).head? = some (run code s 0) := by
  induction code generalizing s row with
  | nil =>
    simpa [List.head?_eq_getElem?] using window 0 (by simp)
  | cons op code ih =>
    show (code.foldl step (step row op)).head? = some (run code (tick op s) 0)
    apply ih
    intro i hi
    simp only [List.length_cons] at window
    simp only [step, List.getElem?_zipWith, List.getElem?_tail, window i (by omega),
      window (i+1) (by omega), window (i+1+1) (by omega)]
    unfold tick
    congr 2 <;> congr 1 <;> omega

def input (n : ℕ) : List Cell :=
  List.replicate n ({} : Cell) ++ [{ origin := true }] ++ List.replicate n ({} : Cell)

theorem input_spec (n i : ℕ) (hi : i ≤ 2*n) :
    (input n)[i]? = some (start [] (i - (n : ℤ))) := by
  simp only [input, List.getElem?_append, List.length_append, List.length_replicate,
    List.length_singleton, List.getElem?_replicate, start]
  rcases lt_trichotomy i n with lt | eq | gt
  · simp [lt, show i < n+1 by omega, show (i : ℤ)-n ≠ 0 by omega]
  · simp [eq]
  · simp [show ¬ i < n+1 by omega, show i-(n+1) < n by omega, show (i : ℤ)-n ≠ 0 by omega]

theorem eval_pass : Pass (fun code => eval code []) := by
  let output := fun v : Option Cell => (v.getD {}).answer
  have build : Pass (fun code : Code => input code.length) :=
    ((Pass.size.replicate ({} : Cell)).append (Pass.constant [{ origin := true }])).append
      (Pass.size.replicate {})
  have prog := (((build.pair Pass.identity).thenDo
    (Pass.fold step step_pass (by intro row op; simp [step]; omega))).thenDo Pass.head).thenDo
      (Pass.table output)
  have spec (code : Code) :
      output (code.foldl step (input code.length)).head? = eval code [] := by
    rw [reduce code (start []) _ (input_spec _)]
    rfl
  simpa only [id_eq, spec] using prog

end Cone
end CellularAutomata.Separation
