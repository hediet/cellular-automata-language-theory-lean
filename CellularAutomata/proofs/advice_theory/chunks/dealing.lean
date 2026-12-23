import CellularAutomata.proofs.advice_theory.chunks.dealer
import CellularAutomata.proofs.advice_theory.chunks.tape

/-!
# The command generator is a finite planner

The control sees only the header, the old pointers and the first two
layers of the stacks. On a header it pops every occupied stack at once
and prepends one instruction to the output track.
-/

namespace CellularAutomata.Advice.Unary.Edges

open MenuLinks

attribute [local instance] pieceAlphabet
set_option synthInstance.maxSize 2048

variable {I β : Type} [Alphabet I] [Alphabet β] {R W : ℕ}

namespace Dealer

def row (d : Dealer I β R W) (p : ℕ) :=
  (tape d.cards p,(fun j => tape (d.queue j) p),d.name,tape d.out p)

theorem local_step (z : Token I β R) :
    Local (row (W := W)) (fun d => row (step d z)) := by
  let obs := row (I := I) (β := β) (R := R) (W := W)
  have input := From.input (fun _ => 0) obs
  have cards : Local obs (fun d => tape d.cards) := input.map Prod.fst
  have queue (j) : Local obs (fun d => tape (d.queue j)) := input.map fun c => c.2.1 j
  have out : Local obs (fun d => tape d.out) := input.map fun c => c.2.2.2
  cases z with
  | inl c => exact (cards.push (.const c)).pair (input.map Prod.snd)
  | inr h =>
    have top : Local obs (fun d _ j => (d.queue j).head?) := From.pi fun j => (queue j).top
    have a : Local obs (fun d _ => lane d.queue) :=
      top.map fun f => free (Finset.univ.filter fun j => (f j).isSome)
    let q := fun (d : Dealer I β R W) => load d.queue d.cards
    let v := fun (d : Dealer I β R W) => resolve (lane d.queue) h d.name
    have held (j) : Local obs (fun d => tape (q d j)) := by
      refine (a.combine (cards.pair (queue j)) (fun k u => if j = k then u.1 else u.2)).congr ?_
      intro d p
      by_cases eq : j = lane d.queue <;> simp [q,load,eq]
    have names : Local obs (fun d _ => v d) :=
      a.combine (input.map fun c => c.2.2.1) (fun k => resolve k h)
    have peak : Local obs (fun d _ j => (q d j).head?) := From.pi fun j => (held j).top
    have more : Local obs (fun d _ j => (q d j).tail.head?.isSome) :=
      From.pi fun j => (held j).pop.top.map Option.isSome
    have command : Local obs (fun d _ => print (lane d.queue) h (v d) (q d)) :=
      (a.pair names).combine (peak.pair more) (fun u w => issue u.1 h u.2 w.1 w.2)
    have rest : Local obs (fun d p j => tape (q d j).tail p) := From.pi fun j => (held j).pop
    exact (From.const none).pair (rest.pair (names.pair (out.push command)))

end Dealer

theorem plannable {e : Edges I β} (ok : e.Valid) (pos : 0 < R) (width : e.Width R W)
    (cost : ∃ C, ∀ N, ∑ n ∈ Finset.range (N+1), (e.label n).length ≤ C*N)
    (input : Printable (fun b => e.script R (4*b-1))) :
    Plannable (e.plan R (fun b => e.coloring R W (2*b-1))) := by
  obtain ⟨C,bound⟩ := cost
  have size (b) : (e.script R (4*b-1)).length ≤ (1+C)*4*(b+1) := by
    refine (e.script_cost pos _).trans ((Nat.add_le_add_left (bound _) _).trans ?_)
    rw [Nat.mul_assoc,Nat.add_mul,one_mul]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
  let init : Dealer I β R W := Dealer.initial
  have start : Built (fun _ => Dealer.row init) := by
    refine (From.const (Dealer.row init 0)).congr ?_
    intro b p
    simp [init,Dealer.initial,Dealer.row,tape]
  have done := Built.fold (row := Dealer.row) init Dealer.step input start Dealer.local_step _ size
  refine Built.plannable (done.map (fun c => c.2.2.2)) ?_
  intro b _ i hi
  dsimp only [Dealer.row,tape,plan,init]
  rw [Dealer.run ok pos width,List.getElem?_eq_getElem (by simp; omega),List.getElem_map,
    List.getElem_range,show 2*(2*b) = 4*b by omega]
  rfl

end CellularAutomata.Advice.Unary.Edges
