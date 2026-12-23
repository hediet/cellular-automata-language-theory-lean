import CellularAutomata.proofs.advice_theory.chunks.cycles

/-!
# Consuming a finite tape on the planner line

Each input letter chooses a fixed local circuit. The bound on the
number of iterations comes from the length of the tape, not from a
bound on the amount of work between consecutive deadlines.
-/

namespace CellularAutomata.Advice.Unary

variable {X A B I : Type}

def tape (w : Word B) (p : ℕ) := w[p]?

namespace From

variable {s : X → ℕ} {v : X → ℕ → A} {l : X → Word B}

theorem top [Alphabet B] (h : From s v (fun x => tape (l x))) :
    From s v (fun x _ => (l x).head?) :=
  h.root.congr fun _ _ => by simp [tape,List.head?_eq_getElem?]

theorem pop [Alphabet B] (h : From s v (fun x => tape (l x))) :
    From s v (fun x => tape (l x).tail) :=
  h.right.congr fun _ _ => by simp [tape,List.getElem?_tail]

theorem push [Alphabet B] {b : X → B} (h : From s v (fun x => tape (l x)))
    (z : From s v (fun x _ => b x)) : From s v (fun x => tape (b x :: l x)) := by
  refine ((h.pair z).gate (fun a left _ _ => left.elim (some a.2) Prod.fst)).congr ?_
  intro x p
  cases p <;> simp [line,tape]

theorem select [Fintype I] [Inhabited B] {f : I → X → ℕ → B} {i : X → I}
    (h : ∀ j, From s v (f j)) (g : From s v (fun x _ => i x)) :
    From s v (fun x p => f (i x) x p) :=
  (From.pi (u := fun x p j => f j x p) h).combine g fun a b => a b

end From

def Printable (w : ℕ → Word A) := Built (fun b => tape (w b))

theorem Built.fold [Alphabet A] [Alphabet I] {row : X → ℕ → A} {w : ℕ → Word I}
    (init : X) (f : X → I → X) (input : Printable w)
    (start : Built (fun _ => row init))
    (step : ∀ i, Local row (fun x => row (f x i)))
    (k : ℕ) (size : ∀ b, (w b).length ≤ k*(b+1)) :
    Built (fun b => row ((w b).foldl f init)) := by
  let recode (z : X × Word I) (p : ℕ) := (row z.1 p,tape z.2 p)
  let advance (z : X × Word I) := (z.2.head?.elim z.1 (f z.1),z.2.tail)
  have run (t : ℕ) (x : X) (u : Word I) (le : u.length ≤ t) :
      advance^[t] (x,u) = (u.foldl f x,[]) := by
    induction t generalizing x u with
    | zero => simp [List.eq_nil_of_length_eq_zero (by omega : u.length = 0)]
    | succ t ih =>
      rw [Function.iterate_succ_apply]
      cases u with
      | nil => exact ih x [] (Nat.zero_le _)
      | cons a u => exact ih (f x a) u (Nat.le_of_succ_le_succ le)
  have one : Local recode (recode ∘ advance) := by
    have state : Local recode (fun z => row z.1) := (From.input _ recode).map Prod.fst
    have word : Local recode (fun z => tape z.2) := (From.input _ recode).map Prod.snd
    have body (i : Option I) : Local recode (fun z => row (i.elim z.1 (f z.1))) := by
      cases i with
      | none => exact state
      | some i => exact Local.trans state ((step i).specialize Prod.fst)
    exact (From.select (f := fun i z => row (i.elim z.1 (f z.1))) body word.top).pair word.pop
  have initBuilt : Built (recode ∘ (fun b => (init,w b))) := start.pair input
  exact (Built.loop (finish := fun b => ((w b).foldl f init,[])) initBuilt one k
    (fun b t le => run _ _ _ ((size b).trans le))).map Prod.fst

end CellularAutomata.Advice.Unary
