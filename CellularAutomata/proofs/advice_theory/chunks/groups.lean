import CellularAutomata.proofs.advice_theory.chunks.tracks

/-!
# Nested print jobs

The outer tape gives one tick per inner record followed by an end.
The inner tape gives the records with their own ends. Zip at the
ends, not at equal physical offsets. Either level may be empty.
-/

namespace CellularAutomata.Advice.Unary

variable {X Y A : Type} {J : ℕ → List X} {l : X → List Y} {f : Y → Word A}

def rows (J : ℕ → List X) (l : X → List Y) := fun b => (J b).flatMap l

theorem Fits.rows {d : Y → ℕ} :
    Fits (Unary.rows J l) d ↔ Fits J (fun x => ((l x).map d).sum) := by
  have sum (s : List X) : ((s.flatMap l).map d).sum =
      (s.map fun x => ((l x).map d).sum).sum := by
    induction s <;> simp_all
  simp only [Fits,Unary.rows,sum]

theorem Frames.split [Alphabet A] (h : Frames J fun x => (l x).flatMap (enclose ∘ f)) :
    Frames (rows J l) f := by
  exact h.flat.congr fun b => List.flatMap_assoc.symm

namespace Frames

private abbrev Input := Word (Option Unit)
private abbrev State (A : Type) := Input × Word (Option A) × Word (Option A)

private def step : State A → State A
  | (none :: l,r,u) => (l,r,none :: u)
  | (some () :: l,none :: r,u) => (l,r,u)
  | (some () :: l,some a :: r,u) => (some () :: l,r,some a :: u)
  | s => s

private def view (s : State A) (p : ℕ) := (tape s.1 p,tape s.2.1 p,tape s.2.2 p)

variable [Alphabet A]

private theorem update : Local (view (A := A)) (view ∘ step) := by
  have input := From.input (fun _ => 0) (view (A := A))
  have a : Local view (fun s : State A => tape s.1) := input.map Prod.fst
  have b : Local view (fun s : State A => tape s.2.1) := input.map fun z => z.2.1
  have c : Local view (fun s : State A => tape s.2.2) := input.map fun z => z.2.2
  have pop := a.pop.pair (b.pop.pair c)
  have send := a.pair (b.pop.pair (c.push (b.top.map (·.getD none))))
  have finish := a.pop.pair (b.pair (c.push (.const none)))
  refine (From.branch (a.top.map Option.isSome)
    (From.branch (a.top.map (fun z => (z.getD none).isSome))
      (From.branch (b.top.map Option.isSome)
        (From.branch (b.top.map (fun z => (z.getD none).isSome)) send pop) input)
      finish) input).congr ?_
  rintro ⟨m,r,u⟩ _
  cases m with
  | nil => rfl
  | cons x l =>
    cases x with
    | none => rfl
    | some v => cases r with
      | nil => rfl
      | cons y r => cases y <;> rfl

omit [Alphabet A] in
private theorem one (a : Word A) (m : Input) (r u : Word (Option A)) :
    step^[(enclose a).length] (some () :: m,enclose a ++ r,u) =
      (m,r,(a.map some).reverse ++ u) := by
  induction a generalizing u with
  | nil => rfl
  | cons x a ih =>
    rw [enclose_length,List.length_cons,← enclose_length,Function.iterate_succ_apply]
    simpa [enclose,step] using ih (some x :: u)

omit [Alphabet A] in
private theorem group (s : List Y) (g : Y → Word A) (m : Input) (r u : Word (Option A)) :
    step^[(s.flatMap (enclose ∘ g)).length+1]
      (enclose (List.replicate s.length ()) ++ m,s.flatMap (enclose ∘ g) ++ r,u) =
      (m,r,(enclose (s.flatMap g)).reverse ++ u) := by
  induction s generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons,List.replicate_succ,List.flatMap_cons,List.length_append,
      Nat.add_assoc,Nat.add_comm _ (_+1),Function.iterate_add_apply,List.append_assoc]
    rw [show enclose (() :: List.replicate l.length ()) ++ m =
      some () :: (enclose (List.replicate l.length ()) ++ m) by rfl,Function.comp_apply,one,ih]
    simp [enclose]

private def counts (l : X → List Y) := fun x => enclose (List.replicate (l x).length ())

omit [Alphabet A] in
private theorem done (s : List X) (l : X → List Y) (f : Y → Word A) (u : Word (Option A))
    (t : ℕ) (time : ((s.flatMap l).flatMap (enclose ∘ f)).length + s.length ≤ t) :
    step^[t] (s.flatMap (counts l),(s.flatMap l).flatMap (enclose ∘ f),u) =
      ([],[],(s.flatMap fun x => enclose ((l x).flatMap f)).reverse ++ u) := by
  induction s generalizing u t with
  | nil => exact Function.iterate_fixed (by rfl) _
  | cons x s ih =>
    simp only [List.flatMap_cons,List.flatMap_append,List.length_append,List.length_cons] at time ⊢
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show ((l x).flatMap (enclose ∘ f)).length+1 ≤ t by omega)
    rw [eq,Nat.add_comm,Function.iterate_add_apply,counts,group,ih _ k (by omega)]
    simp

theorem join (h : Frames (rows J l) f) (n : Meter J fun x => (l x).length) :
    Frames J fun x => (l x).flatMap f := by
  obtain ⟨C,cost⟩ := h.pack.short
  obtain ⟨D,len⟩ := n.units.count
  let first (b) : State A :=
    ((J b).flatMap (counts l),(rows J l b).flatMap (enclose ∘ f),[])
  let last (b) : State A := ([],[],((J b).flatMap fun x => enclose ((l x).flatMap f)).reverse)
  have start : Built (view ∘ first) := From.pair n (From.pair h .empty)
  have run (b t) (le : (C+D)*(b+1) ≤ t) : step^[t] (first b) = last b := by
    rw [Nat.add_mul] at le
    have limit := (Nat.add_le_add (cost b) (len b)).trans le
    simp only [List.map_const',List.sum_replicate,smul_eq_mul,Nat.mul_one] at limit
    simpa [first,last,rows] using done (J b) l f [] t limit
  have back : Printable (fun b => (last b).2.2) :=
    (Built.loop start update _ run).map fun z => z.2.2
  exact back.rev.congr fun b => List.reverse_reverse _

end Frames

open UniformLocal.Pace.Packing

theorem Printed.each [Alphabet A] {s : Y → Script A}
    (h : Printed (rows J l) s) (n : Meter J fun x => (l x).length) :
    Printed J fun x => Script.each (l x) s := by
  intro m i
  refine ((h.branch m i).join n).congr fun x => ?_
  dsimp only
  induction l x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons,ih]
    rfl

theorem Frames.scatter [Alphabet A] {g : X → Word A}
    (h : Frames J g) (n : Meter J fun x => (l x).length)
    (cost : Fits J fun x => (l x).length * (g x).length)
    (eq : ∀ x, ∀ y ∈ l x, f y = g x) : Frames (rows J l) f := by
  have lim := cost.add n.fits
  refine Frames.split ((h.act enclose (From.input _ _).enclose (by simpa using h.fit)
    |>.copies n (by simpa [Nat.mul_succ] using lim)).congr ?_)
  intro x
  rw [List.flatMap_def]
  congr 1
  rw [← List.map_const' (l := l x)]
  exact List.map_congr_left fun y hy => by simp [eq x y hy]

theorem Meter.scatter {d e : X → ℕ} {g : Y → ℕ} (h : Meter J d) (n : Meter J e)
    (cost : Fits J fun x => e x * d x)
    (len : ∀ x, (l x).length = e x) (eq : ∀ x, ∀ y ∈ l x, g y = d x) : Meter (rows J l) g :=
  h.units.scatter (by simp only [len]; exact n) (by simpa [len] using cost)
    fun x y hy => by rw [eq x y hy]

end CellularAutomata.Advice.Unary
