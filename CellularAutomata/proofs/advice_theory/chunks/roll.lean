import CellularAutomata.proofs.advice_theory.chunks.press

/-!
# Operations on compact planner tapes

In particular, put a compacted subsequence back into a known pattern of
holes. The shape of the tape, not the values of the missing letters,
drives the scan.
-/

namespace CellularAutomata.Advice.Unary

variable {A B C X Q : Type} {u : ℕ → Word A} {v : ℕ → Word B}

theorem Short.bound (h : Short u) (k : ℕ)
    (le : ∀ b, (v b).length ≤ k * (u b).length) : Short v := by
  obtain ⟨l,fit⟩ := h
  exact ⟨k*l,fun b => by rw [Nat.mul_assoc]; exact (le b).trans (Nat.mul_le_mul_left _ (fit b))⟩

theorem From.empty {s : X → ℕ} {row : X → ℕ → Q} :
    From s row (fun _ => tape ([] : Word A)) :=
  (From.const none).congr fun _ _ => by simp [tape]

theorem From.list {s : X → ℕ} {row : X → ℕ → Q} [Alphabet A] (l : Word A) :
    From s row (fun _ => tape l) := by
  induction l with
  | nil => exact .empty
  | cons a _ ih => exact ih.push (.const a)

namespace Printable

theorem congr (h : Printable u) {z : ℕ → Word A} (e : ∀ b, u b = z b) :
    Printable z := funext e ▸ h

theorem rev [Alphabet A] (h : Printable u) : Printable fun b => (u b).reverse := by
  obtain ⟨k,ok⟩ := h.short
  exact h.reverse k ok

theorem zip (h : Printable u) (g : Printable v) :
    Printable fun b => (u b).zip (v b) :=
  (From.combine h g (fun a b => a.bind fun x => b.map (x,·))).congr fun b p => by
    simp only [tape,List.zip_eq_zipWith,List.getElem?_zipWith]
    cases (u b)[p]? <;> cases (v b)[p]? <;> rfl

theorem flatMap [Alphabet A] [Alphabet B] (h : Printable u) (f : A → Word B) :
    Printable fun b => (u b).flatMap f := by
  let C := Finset.univ.sup (fun a => (f a).length)
  have le (l : Word A) : (l.flatMap f).length ≤ C*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add ih (Finset.le_sup (f := fun a => (f a).length) (Finset.mem_univ a))
  let step (_ : Unit) (_ : A) := ()
  let emit (_ : Unit) (i : A) := f i
  have eq (l) : (Press.run step emit () l).2 = l.flatMap f := by
    induction l <;> simp_all [Press.run,step,emit]
  simp_rw [← eq]
  refine Press.print step emit (v := fun _ _ => ()) (fun _ => .const ())
    (fun i => .list (f i)) h (fun _ => ()) (.const ()) (h.short.bound C ?_)
  intro b; rw [eq]; exact le _

theorem filterMap [Alphabet A] [Alphabet B] (h : Printable u) (f : A → Option B) :
    Printable fun b => (u b).filterMap f := by
  simpa only [List.filterMap_eq_flatMap_toList] using h.flatMap fun a => (f a).toList

theorem restore [Alphabet A] [Alphabet B] [Alphabet C] {w : ℕ → Word C}
    (f : C → A) (g : C → Option B) (put : A → Option B → C)
    (ok : ∀ c y, put (f c) (if (g c).isSome then g c else y) = c)
    (use : A → Bool) (yes : ∀ c, use (f c) = (g c).isSome)
    (h : Printable (fun b => (w b).map f)) (data : Printable (fun b => (w b).filterMap g)) :
    Printable w := by
  let step (l : Word B) (a : A) := if use a then l.tail else l
  let emit (l : Word B) (a : A) := [put a l.head?]
  have scan (l : Word C) :
      (Press.run step emit (l.filterMap g) (l.map f)).2 = l := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      have here := ok c (l.filterMap g).head?
      cases e : g c <;> simp [Press.run,emit,step,yes,e,ih] at here ⊢ <;> exact here
  have next (a) : Local tape (fun l => tape (step l a)) := by
    unfold step
    by_cases z : use a <;> simp only [z,ite_true,ite_false,Bool.false_eq_true]
    · exact (From.input _ tape).pop
    exact From.input _ _
  have out (a) : Local tape (fun l => tape (emit l a)) :=
    From.empty.push ((From.input _ tape).top.map (put a))
  refine (Press.print step emit next out h (fun b => (w b).filterMap g) data
    (h.short.bound 1 ?_)).congr fun b => scan _
  intro b
  simp [scan]

end Printable
end CellularAutomata.Advice.Unary
