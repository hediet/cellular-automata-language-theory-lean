import CellularAutomata.proofs.conditional.array

/-!
# A family of sliding tests with two independent information requirements

On `b+1` bits compute `f(newest b) XOR oldest`. The truth table `f` is
arbitrary, but flipping the oldest bit always flips the answer. A depth-first
tree walk uses a constant number of instructions per node, not per input bit
per leaf: the negative half-line is a stack of partial matches.
-/

namespace CellularAutomata.Separation.Lookup

abbrev Table (b : ℕ) := (Fin b → Bool) → Bool

def test {b : ℕ} (f : Table b) (y : Word Bool) :=
  f (fun i => y[i.val]?.getD false) ^^ y[b]?.getD false

private def enter (bit : Bool) : Op := fun _ c r =>
  { c with arg := r.arg, term := if c.origin then c.term && (r.arg == bit) else r.term }

private def leave : Op := fun l c _ => { c with arg := l.arg, term := l.term }

private def leaf (bit : Bool) : Op := fun _ c r =>
  { c with answer := if c.term then bit ^^ r.arg else c.answer }

private def branch (bit : Bool) (child : Code) := enter bit :: child ++ [leave]

private def tree : (b : ℕ) → Table b → Code
  | 0, f => [leaf (f Fin.elim0)]
  | b+1, f =>
    branch false (tree b (fun x => f (Fin.cons false x))) ++
    branch true (tree b (fun x => f (Fin.cons true x)))

def program {b : ℕ} (f : Table b) : Code :=
  localOp (fun c => { c with term := true }) :: tree b f

private theorem tree_size (b : ℕ) (f : Table b) : (tree b f).length + 4 = 5 * 2^b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show (tree (b+1) f).length + 4 = 5 * 2^(b+1)
    have left := ih (fun x => f (Fin.cons false x))
    have right := ih (fun x => f (Fin.cons true x))
    simp only [tree, branch, List.length_append, List.length_cons, List.length_nil, pow_succ]
    omega

theorem size {b : ℕ} (f : Table b) : (program f).length + 3 = 5 * 2^b :=
  tree_size b f

private def Pinned (s : Row) := ∀ p : ℤ, (s p).origin = decide (p = 0)

private structure Restored (s u : Row) : Prop where
  pin : Pinned u
  input : ∀ p, (u p).arg = (s p).arg
  stack : ∀ p, p ≤ 0 → (u p).term = (s p).term

private def read (s : Row) (i : ℕ) := (s (i+1)).arg

private def Correct {b : ℕ} (f : Table b) (code : Code) : Prop :=
  ∀ s : Row, Pinned s →
    let result := run code s
    Restored s result ∧ (result 0).answer =
      if (s 0).term then f (fun i => read s i.val) ^^ read s b else (s 0).answer

private theorem visit {b : ℕ} {f : Table b} {code : Code} (child : Correct f code)
    (bit : Bool) (s : Row) (pin : Pinned s) :
    let result := run (branch bit code) s
    Restored s result ∧ (result 0).answer =
      if (s 0).term && (read s 0 == bit) then
        f (fun i => read s (i.val+1)) ^^ read s (b+1)
      else (s 0).answer := by
  let pushed := tick (enter bit) s
  obtain ⟨frame, answer⟩ := child pushed pin
  have shift (i : ℕ) : read pushed i = read s (i+1) := by
    simp [read, pushed, tick, enter]
  simp only [branch, List.cons_append, run_cons, run_append, run_nil]
  refine ⟨⟨frame.pin, ?_, ?_⟩, ?_⟩
  · intro p
    show (run code pushed (p-1)).arg = (s p).arg
    rw [frame.input]
    simp [pushed, tick, enter]
  · intro p hp
    show (run code pushed (p-1)).term = (s p).term
    rw [frame.stack _ (by omega)]
    simp [pushed, tick, enter, pin (p-1), show p-1 ≠ 0 by omega]
  · show (run code pushed 0).answer = _
    rw [answer]
    simp only [shift]
    simp [pushed, tick, enter, pin 0, read]

private theorem correct (b : ℕ) (f : Table b) : Correct f (tree b f) := by
  induction b with
  | zero =>
    intro s pin
    have empty : Fin.elim0 = (fun i : Fin 0 => read s i.val) := by
      funext i
      exact Fin.elim0 i
    exact ⟨⟨pin, fun _ => rfl, fun _ _ => rfl⟩, by rw [tree, empty]; rfl⟩
  | succ b ih =>
    intro s pin
    let left := fun x : Fin b → Bool => f (Fin.cons false x)
    let right := fun x : Fin b → Bool => f (Fin.cons true x)
    let middle := run (branch false (tree b left)) s
    obtain ⟨first, out₁⟩ := visit (ih left) false s pin
    obtain ⟨second, out₂⟩ := visit (ih right) true middle first.pin
    rw [tree, run_append]
    refine ⟨⟨second.pin, fun p => (second.input p).trans (first.input p),
      fun p hp => (second.stack p hp).trans (first.stack p hp)⟩, ?_⟩
    have same (i : ℕ) : read middle i = read s i := first.input _
    have split : (fun i : Fin (b+1) => read s i.val) =
        Fin.cons (read s 0) (fun i : Fin b => read s (i.val+1)) :=
      (Fin.cons_self_tail _).symm
    rw [out₂, first.stack 0 le_rfl, out₁, split]
    simp only [same, left, right]
    cases (s 0).term <;> cases read s 0 <;> simp

theorem eval_program {b : ℕ} (f : Table b) (y : Word Bool) :
    eval (program f) y = test f y := by
  let ready := tick (localOp (fun c => { c with term := true })) (start y)
  have bits (i : ℕ) : read ready i = y[i]?.getD false := by
    simp [read, ready, start]
  change (run (tree b f) ready 0).answer = _
  rw [(correct b f ready (fun _ => rfl)).2]
  simp only [bits, test]
  rfl

end CellularAutomata.Separation.Lookup
