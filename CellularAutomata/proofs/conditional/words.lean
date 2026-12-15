import CellularAutomata.proofs.conditional.tape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair

/-!
# Certified word programs

`Pass` builds both a costed word routine and a polynomial-time multitape
machine on *all* inputs. `Runs` allows polynomial overhead in a budget:
its machine works on any representation from which the registers are
polynomial-time computable and whose length polynomially bounds the budget.
Neither the budget nor the abstract instance is a register.
-/

namespace CellularAutomata.Separation

open Turing.MultiTapeTM

structure Pass {α β : Type} [Register α] [Register β] (f : α → β) : Prop where
  word : ∃ time, Routine f time ∧ Poly cells time ∧ Poly cells (fun x => cells (f x))
  machine : ComputableInPolyTime f tapeEnc tapeEnc

namespace Pass

variable {X α β γ : Type} [Register X]

theorem identity : Pass (id : X → X) := ⟨⟨_, .identity, Poly.constant 1, Poly.base⟩, .id'⟩

theorem first [Register α] [Register β] : Pass (Prod.fst : α × β → α) :=
  ⟨⟨_, .first, Poly.constant 1, Poly.base.mono fun _ => Nat.le_add_right _ _⟩, .fst _ _⟩

theorem second [Register α] [Register β] : Pass (Prod.snd : α × β → β) :=
  ⟨⟨_, .second, Poly.constant 1, Poly.base.mono fun _ => Nat.le_add_left _ _⟩, .snd _ _⟩

theorem pair [Register α] [Register β] {f : X → α} {g : X → β}
    (a : Pass f) (b : Pass g) : Pass (fun x => (f x, g x)) := by
  obtain ⟨_,p,pt,ps⟩ := a.word
  obtain ⟨_,q,qt,qs⟩ := b.word
  exact ⟨⟨_, p.pair q, (pt.add qt).add (Poly.constant 1), ps.add qs⟩, a.machine.prod b.machine⟩

theorem thenDo [Register α] [Register β] {f : X → α} {g : α → β}
    (a : Pass f) (b : Pass g) : Pass (fun x => g (f x)) := by
  obtain ⟨_,p,pt,ps⟩ := a.word
  obtain ⟨_,q,qt,qs⟩ := b.word
  exact ⟨⟨_, p.thenDo q, (pt.add (qt.after f ps)).add (Poly.constant 1), qs.after f ps⟩,
    b.machine.comp a.machine⟩

theorem table [Fintype α] [Fintype β] [Register α] [Register β] (f : α → β) : Pass f :=
  ⟨⟨_, .table f, Poly.constant 1, (Poly.constant (Finset.univ.sup (fun x => cells (f x)))).mono
    fun x => Finset.le_sup (f := fun y => cells (f y)) (Finset.mem_univ x)⟩, .of_finite f⟩

theorem constant [Fintype β] (w : List β) : Pass (fun _ : X => w) :=
  ⟨⟨_, .constant w, Poly.constant _, Poly.constant _⟩, .const w⟩

theorem number (n : ℕ) : Pass (fun _ : X => n) :=
  ⟨⟨_, .number n, Poly.constant _, Poly.constant _⟩, .const n⟩

private theorem scan [Register α] {f : X → α} (p : Routine f (fun x => cells x+1))
    (machine : ComputableInPolyTime f tapeEnc tapeEnc)
    (small : ∀ x, cells (f x) ≤ cells x) : Pass f :=
  ⟨⟨_, p, Poly.base.add (Poly.constant 1), Poly.base.mono small⟩, machine⟩

theorem plus : Pass (fun x : ℕ × ℕ => x.1 + x.2) := scan .plus .unary_add fun _ => le_rfl

theorem minus : Pass (fun x : ℕ × ℕ => x.1 - x.2) :=
  scan .minus .unary_sub fun _ => (Nat.sub_le _ _).trans (Nat.le_add_right _ _)

theorem root : Pass Nat.sqrt :=
  ⟨⟨_, .root, (Poly.base.add (Poly.constant 1)).pow 2, Poly.base.mono Nat.sqrt_le_self⟩,
    .unary_sqrt⟩

theorem size [Fintype α] : Pass (List.length (α := α)) :=
  scan .size (.length_list (encFinite α)) fun _ => le_rfl

theorem copies [Fintype α] (a : α) : Pass (fun n => List.replicate n a) :=
  scan (.copies a) (.replicate .id' (.const a)) fun _ => List.length_replicate.le

theorem join [Fintype α] : Pass (fun x : List α × List α => x.1 ++ x.2) :=
  scan .join (.listAppend (encFinite α)) fun _ => List.length_append.le

theorem substitute [Fintype α] [Fintype β] (f : α → List β) : Pass (List.flatMap f) :=
  ⟨⟨_, .substitute f, (Poly.base.add (substitution_bound f)).add (Poly.constant 1),
    substitution_bound f⟩, Tape.flatMap (.of_finite f)⟩

theorem head [Fintype α] : Pass (List.head? (α := α)) :=
  ⟨⟨_, .head, Poly.constant 1, Poly.constant 1⟩,
    (ComputableInPolyTime.of_finite id).comp (.head? (encFinite α) (encL := wordEnc α))⟩

theorem tail [Fintype α] : Pass (List.tail (α := α)) :=
  scan .tail (.tail (encA := encFinite α) (encL := wordEnc α)) fun _ =>
    List.length_tail.le.trans (Nat.sub_le _ _)

theorem zip [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ) :
    Pass (fun x : List α × List β => List.zipWith f x.1 x.2) :=
  scan (.zip f) (Tape.zipWith f) fun _ =>
    List.length_zipWith.le.trans ((min_le_left _ _).trans (Nat.le_add_right _ _))

theorem fold [Fintype α] [Fintype β] (f : List α → β → List α)
    (body : ∀ a, Pass (fun w => f w a)) (small : ∀ w a, (f w a).length ≤ w.length) :
    Pass (fun x : List α × List β => x.2.foldl f x.1) := by
  obtain ⟨cost,steps⟩ := Classical.skolem.mp (fun a => (body a).word)
  exact ⟨⟨_, .fold f cost (fun a => (steps a).1), fold_bound f cost (fun a => (steps a).2.1) small⟩,
    Tape.fold f (fun a => (body a).machine) small⟩

variable {f g : X → List α} {n m : X → ℕ}

theorem add (a : Pass n) (b : Pass m) : Pass (fun x => n x + m x) := (a.pair b).thenDo plus

theorem sub (a : Pass n) (b : Pass m) : Pass (fun x => n x - m x) := (a.pair b).thenDo minus

variable [Fintype α]

theorem len (h : Pass f) : Pass (fun x => (f x).length) := h.thenDo size

theorem replicate (h : Pass n) (a : α) : Pass (fun x => List.replicate (n x) a) :=
  h.thenDo (copies a)

theorem append (a : Pass f) (b : Pass g) : Pass (fun x => f x ++ g x) :=
  (a.pair b).thenDo join

theorem flatMap [Fintype β] (h : Pass f) (k : α → List β) :
    Pass (fun x => (f x).flatMap k) := h.thenDo (substitute k)

theorem map [Fintype β] (h : Pass f) (k : α → β) : Pass (fun x => (f x).map k) := by
  have eq (w : List α) : w.flatMap (fun a => [k a]) = w.map k := by
    induction w <;> simp_all
  simpa only [eq] using h.flatMap (fun a => [k a])

end Pass

structure Runs {X α β : Type} [Register α] [Register β]
    (input : X → α) (budget : X → ℕ) (answer : X → β) : Prop where
  word :
    let size := fun x => cells (input x) + budget x
    ∃ (f : α → β) (time : α → ℕ), Routine f time ∧ (∀ x, f (input x) = answer x) ∧
      Poly size (fun x => time (input x)) ∧ Poly size (fun x => cells (answer x))
  machine : ∀ {Y : Type} {enc : Y ↪ List Bool} (I : Y → X),
    ComputableInPolyTime (fun y => input (I y)) enc tapeEnc →
    PolyBounded (fun y => (enc y).length) (fun y => budget (I y)) →
    ComputableInPolyTime (fun y => answer (I y)) enc tapeEnc

namespace Runs
variable {X α β γ : Type} [Register α] [Register β] [Register γ]
  {input : X → α} {budget : X → ℕ}

theorem read : Runs input budget input :=
  ⟨⟨_, _, .identity, fun _ => rfl, Poly.constant 1, Poly.base.mono fun _ => Nat.le_add_right _ _⟩,
    fun _ data _ => data⟩

theorem apply {f : X → β} {g : β → γ} (a : Runs input budget f) (b : Pass g) :
    Runs input budget (fun x => g (f x)) := by
  obtain ⟨_,_,p,eq,pt,ps⟩ := a.word
  obtain ⟨_,q,qt,qs⟩ := b.word
  refine ⟨⟨_, _, p.thenDo q, fun x => congrArg g (eq x), ?_, qs.after f ps⟩,
    fun I data bound => b.machine.comp (a.machine I data bound)⟩
  simp only [eq]
  exact (pt.add (qt.after f ps)).add (Poly.constant 1)

theorem pair {f : X → β} {g : X → γ} (a : Runs input budget f) (b : Runs input budget g) :
    Runs input budget (fun x => (f x, g x)) := by
  obtain ⟨_,_,p,left,pt,ps⟩ := a.word
  obtain ⟨_,_,q,right,qt,qs⟩ := b.word
  exact ⟨⟨_, _, p.pair q, fun x => Prod.ext (left x) (right x),
    (pt.add qt).add (Poly.constant 1), ps.add qs⟩,
    fun I data bound => (a.machine I data bound).prod (b.machine I data bound)⟩

theorem loop [Fintype σ] {params : X → β} {count : X → ℕ} {init : X → List σ}
    (body : β → List σ → List σ)
    (step : Pass (fun z : β × List σ => body z.1 z.2))
    (args : Runs input budget params)
    (ticks : Runs input budget count)
    (start : Runs input budget init)
    (short : ∀ x, count x ≤ budget x)
    (small : ∀ x i, i ≤ count x → ((body (params x))^[i] (init x)).length ≤ budget x) :
    Runs input budget (fun x => (body (params x))^[count x] (init x)) := by
  obtain ⟨_,_,prep,eq,pt,ps⟩ := (args.pair (ticks.pair start)).word
  obtain ⟨_,routine,per,_⟩ := step.word
  have cap : Poly (fun x => cells (input x) + budget x) budget :=
    Poly.base.mono fun _ => Nat.le_add_left _ _
  refine ⟨⟨_, _, prep.thenDo (.loop body routine), ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [eq]
  · simp only [eq]
    have size : Poly (fun x => cells (input x) + budget x) (fun x => cells (params x)) :=
      ps.mono fun _ => Nat.le_add_right _ _
    exact (pt.add (loop_bound body per size cap short small)).add (Poly.constant 1)
  · exact cap.mono fun x => small x _ le_rfl
  · intro Y enc I data bound
    show ComputableInPolyTime (fun y => (body (params (I y)))^[count (I y)] (init (I y)))
      enc (wordEnc σ)
    exact .iterateWith (step := body) (args.machine I data bound) (ticks.machine I data bound)
      (start.machine I data bound) step.machine (bound.mul (.const (2 * Nat.card σ + 1)))
      (fun y i hi => Tape.word_length_le _ (small (I y) i hi))

end Runs

end CellularAutomata.Separation
