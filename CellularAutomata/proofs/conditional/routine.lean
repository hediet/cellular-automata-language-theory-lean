import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# Deterministic word routines with an explicit clock

`Routine f time` is a finite program deriving *both* an input-output
function and its cost. Words have fixed finite alphabets; numbers are
unary. Pairs, references and finite table accesses cost one. Word scans
pay for the letters traversed, substitutions also for the output. Unary
square root is charged quadratically (subtract successive odd numbers).

Both loop clocks add the cost of the body on each actual intermediate
word. There is no constructor using a correctness hypothesis, an oracle
on words, a per-length table, or a supplied upper bound as an instruction.
The two loop bodies have no size restrictions in this machine model.
-/

namespace CellularAutomata.Separation

def foldTime (f : List α → β → List α) (cost : β → List α → ℕ) :
    List α → List β → ℕ
  | _, [] => 1
  | w, a :: as => cost a w + 1 + foldTime f cost (f w a) as

def loopTime (f : β → List α → List α) (cost : β × List α → ℕ)
    (params : β) (w : List α) : ℕ → ℕ
  | 0 => 1
  | n+1 => loopTime f cost params w n + cost (params, (f params)^[n] w) + 1

inductive Routine : {α β : Type} → (α → β) → (α → ℕ) → Prop
  | identity : Routine (id : α → α) (fun _ => 1)
  | first : Routine (Prod.fst : α × β → α) (fun _ => 1)
  | second : Routine (Prod.snd : α × β → β) (fun _ => 1)
  | pair {f : α → β} {g : α → γ} {s t : α → ℕ} :
      Routine f s → Routine g t →
      Routine (fun x => (f x, g x)) (fun x => s x + t x + 1)
  | thenDo {f : α → β} {g : β → γ} {s : α → ℕ} {t : β → ℕ} :
      Routine f s → Routine g t →
      Routine (fun x => g (f x)) (fun x => s x + t (f x) + 1)
  | table [Fintype α] [Fintype β] (f : α → β) : Routine f (fun _ => 1)
  | constant [Fintype β] (w : List β) : Routine (fun _ : α => w) (fun _ => w.length+1)
  | number (n : ℕ) : Routine (fun _ : α => n) (fun _ => n+1)
  | plus : Routine (fun x : ℕ × ℕ => x.1 + x.2) (fun x => x.1+x.2+1)
  | minus : Routine (fun x : ℕ × ℕ => x.1 - x.2) (fun x => x.1+x.2+1)
  | root : Routine Nat.sqrt (fun n => (n+1)^2)
  | size [Fintype α] : Routine (List.length (α := α)) (fun w => w.length+1)
  | copies [Fintype α] (a : α) : Routine (fun n => List.replicate n a) (fun n => n+1)
  | join [Fintype α] : Routine (fun x : List α × List α => x.1 ++ x.2)
      (fun x => x.1.length+x.2.length+1)
  | substitute [Fintype α] [Fintype β] (f : α → List β) :
      Routine (List.flatMap f) (fun w => w.length + (w.flatMap f).length + 1)
  | head [Fintype α] : Routine (List.head? (α := α)) (fun _ => 1)
  | tail [Fintype α] : Routine (List.tail (α := α)) (fun w => w.length+1)
  | zip [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ) :
      Routine (fun x : List α × List β => List.zipWith f x.1 x.2)
        (fun x => x.1.length+x.2.length+1)
  | fold [Fintype α] [Fintype β] (f : List α → β → List α) (cost : β → List α → ℕ)
      (body : ∀ a, Routine (fun w => f w a) (cost a)) :
      Routine (fun x : List α × List β => x.2.foldl f x.1) (fun x => foldTime f cost x.1 x.2)
  | loop [Fintype α] (f : β → List α → List α) {cost : β × List α → ℕ}
      (body : Routine (fun z : β × List α => f z.1 z.2) cost) :
      Routine (fun x : β × ℕ × List α => (f x.1)^[x.2.1] x.2.2)
        (fun x => loopTime f cost x.1 x.2.2 x.2.1)

end CellularAutomata.Separation
