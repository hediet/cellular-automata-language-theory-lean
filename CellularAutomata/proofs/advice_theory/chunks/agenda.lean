import CellularAutomata.proofs.advice_theory.chunks.spool

/-!
# From raw suffix letters to a unary planner

The agenda advances once per deadline and contains no suffix letters.
Its counters give the length of the request and the number of letters
to skip on each capped copy. Together with one unmarked stream, this
suffices to generate the actual commands, not just a finite schedule.
-/

namespace CellularAutomata.Advice.Unary.Edges

open MenuLinks

attribute [local instance] pieceAlphabet
set_option synthInstance.maxSize 2048

variable {I β Q : Type} {e : Edges I β} {R W : ℕ}

structure Agenda (e : Edges I β) (v : ℕ → ℕ → Q) : Prop where
  start : Built (fun _ => v 0)
  tick : Local v (fun n => v (n+1))
  header : Local v (fun n _ => e.header (n+1))
  counters : Local v (fun n => gauge (e.bill (n+1)))

variable [Alphabet I] [Alphabet β] [Alphabet Q] {v : ℕ → ℕ → Q}

namespace Spool

def row (v : ℕ → ℕ → Q) (x : Spool I β R) (p : ℕ) :=
  (Unary.segment x.jobs p,v x.tick p,gauge x.meter p,raw x.data p,tape x.out p)

private theorem dataStep (v : ℕ → ℕ → Q) :
    Local (row (I := I) (β := β) (R := R) v)
      (fun x => raw (x.data.drop (min R x.meter.1))) := by
  let a := row (I := I) (β := β) (R := R) v
  have input := From.input (fun _ => 0) a
  have bits : Local a (fun x => Unary.segment x.meter.1) := input.map fun z => z.2.2.1.1
  have letters : Local a (fun x => raw x.data) := input.map fun z => z.2.2.2.1
  refine (From.select (f := fun (i : Fin (R+1)) x p => raw x.data (p+i.val))
    (fun i => letters.offset i.val) (bits.cutoff R)).congr ?_
  intro x p
  simp [cut,raw,List.getElem?_drop,Nat.add_comm]

private theorem cardStep (v : ℕ → ℕ → Q) :
    Local (row (I := I) (β := β) (R := R) v) (fun x _ => deal R x.meter x.data) := by
  let a := row (I := I) (β := β) (R := R) v
  have input := From.input (fun _ => 0) a
  have bits : Local a (fun x => Unary.segment x.meter.1) := input.map fun z => z.2.2.1.1
  have drop (i) : Local a (fun x => Unary.segment (x.meter.2 i)) :=
    input.map fun z => z.2.2.1.2 i
  have letters : Local a (fun x => raw x.data) := input.map fun z => z.2.2.2.1
  exact From.pi fun i =>
    ((letters.window R).pair (bits.cutoff R)).combine ((drop i).cutoff R)
      (fun z => group z.1 z.2)

theorem local_step (h : Agenda e v) :
    Local (row (R := R) v) (fun x => row v (step e x)) := by
  let a := row (I := I) (β := β) (R := R) v
  have input := From.input (fun _ => 0) a
  have jobs : Local a (fun x => Unary.segment x.jobs) := input.map Prod.fst
  have clock : Local a (fun x => v x.tick) := input.map fun z => z.2.1
  have bits : Local a (fun x => Unary.segment x.meter.1) := input.map fun z => z.2.2.1.1
  have drop (i) : Local a (fun x => Unary.segment (x.meter.2 i)) :=
    input.map fun z => z.2.2.1.2 i
  have letters : Local a (fun x => raw x.data) := input.map fun z => z.2.2.2.1
  have printed : Local a (fun x => tape x.out) := input.map fun z => z.2.2.2.2
  have rest : Local a (fun x => gauge (spend R x.meter)) :=
    (bits.decrease R).pair (From.pi fun i => (drop i).decrease R)
  have next : Local a (fun x => v (x.tick+1)) := Local.trans clock (h.tick.specialize tick)
  have header : Local a (fun x _ => e.header (x.tick+1)) :=
    Local.trans clock (h.header.specialize tick)
  have bill : Local a (fun x => gauge (e.bill (x.tick+1))) :=
    Local.trans clock (h.counters.specialize tick)
  have pay := jobs.pair (clock.pair (rest.pair ((dataStep (R := R) v).pair
    (printed.push ((cardStep v).map Sum.inl)))))
  have start := (jobs.decrease 1).pair (next.pair (bill.pair
    (letters.pair (printed.push (header.map Sum.inr)))))
  refine (From.branch (b := fun x => Unary.segment x.meter.1 0) bits.root pay
    (From.branch (b := fun x => Unary.segment x.jobs 0) jobs.root start input)).congr ?_
  intro x p
  by_cases live : 0 < x.meter.1
  · simp only [Unary.segment,decide_eq_true_eq,ite_eq_left live,step]
    rfl
  by_cases more : 0 < x.jobs <;>
    simp only [Unary.segment,decide_eq_true_eq,step,live,more,ite_true,ite_false] <;> rfl

end Spool

/-- No job delimiters, groups, colors, dates, or save bits are included. -/
def Supplied [Inhabited β] (e : Edges I β) :=
  Built (fun b => raw (e.stock (4*b-1)))

theorem Agenda.records (h : Agenda e v) (ok : e.Valid) (pos : 0 < R)
    (cost : ∃ C, ∀ N, ∑ n ∈ Finset.range (N+1), (e.label n).length ≤ C*N)
    (input : Supplied e) : Printable (fun b => e.script R (4*b-1)) := by
  obtain ⟨C,bound⟩ := cost
  let init := fun b => Spool.beginAt e R (4*b-1)
  let finish := fun b => Spool.endAt e R 0 (4*b-1) []
  have z : Built (fun _ => gauge (Spool.idle (I := I))) :=
    (Built.fixed 0).pair (From.pi fun _ => Built.fixed 0)
  have data : Built (fun b => raw (e.stock (4*b-1))) := input
  have empty : Built (fun _ => tape ([] : Word (Token I β R))) :=
    (From.const none).congr fun _ p => by simp [tape]
  have start : Built (Spool.row v ∘ init) :=
    Built.horizon.pair (h.start.pair (z.pair (data.pair empty)))
  have done (b t) (le : (1+C)*4*(b+1) ≤ t) :
      (Spool.step e)^[t] (init b) = finish b := by
    rw [Nat.mul_assoc,Nat.add_mul,one_mul] at le
    apply Spool.finish ok pos
    exact (Nat.add_le_add (by omega : 4*b-1 ≤ 4*(b+1))
      ((bound _).trans (Nat.mul_le_mul_left _ (by omega)))).trans le
  exact (Built.loop start (Spool.local_step h) _ done).map fun c => c.2.2.2.2

theorem Agenda.plannable (h : Agenda e v) (ok : e.Valid) (pos : 0 < R) (width : e.Width R W)
    (cost : ∃ C, ∀ N, ∑ n ∈ Finset.range (N+1), (e.label n).length ≤ C*N)
    (input : Supplied e) : Plannable (e.plan R (fun b => e.coloring R W (2*b-1))) :=
  Edges.plannable ok pos width cost (h.records ok pos cost input)

end CellularAutomata.Advice.Unary.Edges
