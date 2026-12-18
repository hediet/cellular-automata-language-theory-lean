import CellularAutomata.proofs.uniform_local.pace.arrival

/-!
# Reading both halves of a frame in real time

Fold at the edge between -1 and 0 and shift an extra track to the
left. Both simulated cells can use the letter indexed by their frame,
even when that letter is outside the negative cell's original cone.
Accumulate the responses on the same diagonal as the shifted letter.
-/

namespace CellularAutomata.UniformLocal.Diagonal

open CellAutomaton

structure Sweep (α B Q Y : Type) where
  start : Option α → Q
  step : B × Q → B × Q → B × Q → Q
  emit : B × Q → Finset Y

namespace Sweep

variable {α B Q Y : Type} [Alphabet Y] (S : Sweep α B Q Y)

private abbrev Cell (B Q Y : Type) := B × (Q × Q) × Finset Y

private def add (b : B) (x y : Q) (past : Finset Y) : Cell B Q Y :=
  (b,(x,y),S.emit (b,x) ∪ S.emit (b,y) ∪ past)

private def pos (x : Cell B Q Y) := (x.1,x.2.1.1)
private def neg (x : Cell B Q Y) := (x.1,x.2.1.2)

variable [Alphabet B] [Alphabet Q]

set_option synthInstance.maxSize 1024 in
def machine : CArtTransducer (α × B) (Finset Y) where
  Q := Option (Cell B Q Y)
  embed a := a.map fun x => S.add x.2 (S.start (some x.1)) (S.start none) ∅
  δ l m r := match m,r with
    | some c,some d =>
      some (S.add d.1 (S.step (l.elim (neg c) pos) (pos c) (pos d))
        (S.step (neg d) (neg c) (l.elim (pos c) neg)) d.2.2)
    | _,_ => none
  project a := a.elim ∅ fun x => x.2.2

variable (b : ℕ → B) (q : ℕ → ℤ → Q)

private def collect (r : ℕ) : ℕ → Finset Y
  | 0 => ∅
  | t+1 =>
    let p := (r:ℤ)-t
    S.emit (b r,q t p) ∪ S.emit (b r,q t (-p-1)) ∪ collect r t

private def cell (t p : ℕ) : Cell B Q Y :=
  (b (t+p),(q t p,q t (-(p:ℤ)-1)),S.collect b q (t+p) (t+1))

omit [Alphabet B] [Alphabet Q] in
private theorem cell_eq (t p : ℕ) :
    S.cell b q t p =
      S.add (b (t+p)) (q t p) (q t (-(p:ℤ)-1)) (S.collect b q (t+p) t) := by
  simp [cell,add,collect]

variable {w : Word α} {u : Word (α × B)}

private theorem outside (t : ℕ) :
    S.machine.nextt u t (-1) = none := by
  induction t with
  | zero =>
    change S.machine.embed (word_to_config u (-1)) = none
    rw [word_to_config_apply,dite_eq_right (by omega)]
    rfl
  | succ t ih =>
    rw [nextt_succ,next_apply,ih]
    rfl

def atFrame (t : ℕ) (p : ℤ) := (b (frame t p),q t p)

variable (len : u.length = w.length)
    (input : ∀ i, ∀ h : i < w.length, u[i]'(by omega) = (w[i],b i))
    (first : ∀ p, q 0 p = S.start (word_to_config w p))
    (tick : ∀ t p, q (t+1) p = S.step (atFrame b q t (p-1))
      (atFrame b q t p) (atFrame b q t (p+1)))

include len input first tick in
private theorem run (t p : ℕ) (inside : t+p < w.length) :
    S.machine.nextt u t p = some (S.cell b q t p) := by
  induction t generalizing p with
  | zero =>
    change S.machine.embed (word_to_config u p) = _
    rw [cell_eq,first,first,word_to_config_apply,word_to_config_apply,
      word_to_config_apply,dite_eq_left (by omega),dite_eq_left (by omega),
      dite_eq_right (by omega)]
    simp only [Int.toNat_natCast,input _ (by omega : p < w.length),zero_add]
    rfl
  | succ t ih =>
    rw [nextt_succ,next_apply,ih p (by omega),← Int.natCast_succ,ih (p+1) (by omega),
      cell_eq S b q (t+1) p,tick,tick,show t+1+p = t+(p+1) by omega]
    have front (a : ℕ) : atFrame b q t a = pos (S.cell b q t a) := by
      rw [atFrame,show frame t a = t+a by unfold frame;omega];rfl
    have back (a : ℕ) : atFrame b q t (-(a:ℤ)-1) = neg (S.cell b q t a) := by
      rw [atFrame,show frame t (-(a:ℤ)-1) = t+a by unfold frame;omega];rfl
    rw [front,← Int.natCast_succ,front,back,show -(p:ℤ)-1-1 = -↑(p+1 : ℕ)-1 by omega,back]
    cases p with
    | zero =>
      rw [show (↑(0:ℕ):ℤ)-1 = -1 by omega,outside,show (-1:ℤ) = -↑(0:ℕ)-1 by omega,back,
        show -↑(0:ℕ)-1+1 = (↑(0:ℕ):ℤ) by omega,front]
      rfl
    | succ p =>
      rw [show (↑(p+1 : ℕ):ℤ)-1 = p by omega,ih p (by omega),front,
        show -↑(p+1:ℕ)-1+1 = -(p:ℤ)-1 by omega,back]
      rfl

omit [Alphabet B] [Alphabet Q] in
private theorem mem (r t : ℕ) (y : Y) :
    y ∈ S.collect b q r t ↔
      ∃ s < t, y ∈ S.emit (b r,q s ((r:ℤ)-s)) ∨ y ∈ S.emit (b r,q s (-((r:ℤ)-s)-1)) := by
  induction t with
  | zero => simp [collect]
  | succ t ih =>
    rw [collect,Finset.mem_union,Finset.mem_union,ih]
    constructor
    · rintro (h|⟨s,lt,h⟩)
      · exact ⟨t,by omega,h⟩
      · exact ⟨s,by omega,h⟩
    · rintro ⟨s,lt,h⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|smaller
      · exact .inl h
      · exact .inr ⟨_,smaller,h⟩

include len input first tick in
theorem read (r : ℕ) (inside : r < w.length) (y : Y) :
    y ∈ S.machine.trace u r ↔
      ∃ t p, frame t p = r ∧ y ∈ S.emit (b r,q t p) := by
  rw [trace_eq_comp,comp_apply,← Int.natCast_zero,
    S.run b q len input first tick r 0 (by omega)]
  change y ∈ S.collect b q r (r+1) ↔ _
  rw [mem]
  unfold frame
  constructor
  · rintro ⟨t,le,h|h⟩
    · exact ⟨t,(r:ℤ)-t,by omega,h⟩
    · exact ⟨t,-((r:ℤ)-t)-1,by omega,h⟩
  · rintro ⟨t,p,eq,h⟩
    refine ⟨t,by omega,?_⟩
    rcases le_or_gt 0 p with pos|neg
    · exact .inl (by rwa [show (r:ℤ)-t = p by omega])
    · exact .inr (by rwa [show -((r:ℤ)-t)-1 = p by omega])

end Sweep
end CellularAutomata.UniformLocal.Diagonal
