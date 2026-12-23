import CellularAutomata.proofs.uniform_local.packing.post
import CellularAutomata.proofs.uniform_local.packing.serial

/-!
# A fixed finite target for reading and testing packets

Before the gates, one lane of the carrier supplies the events. The
middle child is the input stream of the next column; the right child
stores its control and memory. The projections for extraction and
comparison use the very same transition.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

structure Observer (α E V : Type) where
  lane : Fin 12
  mark : α → Option E
  control : α → Option (Gate V)
  test : V → E → Bool

namespace Observer

variable {α E V : Type} [Alphabet α] [Alphabet E] (o : Observer α E V)

abbrev State (α E : Type) := Post.Cell α × Gate.Register E

def ca : CellAutomaton (Option α) (Option E) where
  Q := State α E
  embed a := (Post.seed a,none,none)
  δ l m r :=
    let c := Post.update l.1 m.1 r.1
    (c,match c.raw.bind o.control with
      | none => (none,(c.lane o.lane).bind o.mark)
      | some g => Gate.step o.test g r.2.1 m.2.2)
  project s := s.2.2

def checker : CA_rt α where
  Q := State α E
  embed := o.ca.embed
  δ := o.ca.δ
  project s := decide (s.2.1 = some true)

private def state (w : Word α) (t : ℕ) : State α E := (tip t w).eval o.ca

def flow (w : Word α) : Gate.Flow E := fun t => (o.state w t).2

theorem data (w : Word α) : event o.ca w = Gate.data (o.flow w) := rfl

theorem accepts (w : Word α) (ne : w ≠ []) :
    w ∈ o.checker.L ↔ (o.flow w (w.length-1)).1 = some true := by
  have same (z : Term (Option α)) : z.eval o.checker.toCellAutomaton = z.eval o.ca := by
    induction z with
    | leaf => rfl
    | node _ _ _ l m r => rw [Term.eval,Term.eval,l,m,r]; rfl
  rw [← trace_L,← eval_root _ _ ne,same]
  change decide ((o.flow w (w.length-1)).1 = some true) = true ↔ _
  rw [decide_eq_true_eq]

private theorem carrier (w : Word α) (t : ℕ) : (o.state w t).1 = Post.row w t := by
  induction t generalizing w with
  | zero => exact Post.seed_eq w
  | succ t ih =>
    change Post.update (o.state w.dropLast.dropLast t).1 (o.state w.dropLast t).1
      (o.state w t).1 = _
    rw [ih,ih,ih,Post.update_eq]

private theorem step (w : Word α) (t : ℕ) :
    o.flow w (t+1) =
      match w.getLast?.bind o.control with
      | none => (none,((Post.row w (t+1)).lane o.lane).bind o.mark)
      | some g => Gate.step o.test g (o.flow w t).1 (Gate.data (o.flow w.dropLast) t) := by
  let c := Post.update (o.state w.dropLast.dropLast t).1 (o.state w.dropLast t).1
    (o.state w t).1
  change (match c.raw.bind o.control with
    | none => (none,(c.lane o.lane).bind o.mark)
    | some g => Gate.step o.test g (o.flow w t).1 (Gate.data (o.flow w.dropLast) t)) = _
  rw [show c = Post.row w (t+1) from o.carrier w (t+1)]
  rfl

theorem source (w : Word α) (raw : w.getLast?.bind o.control = none) (t : ℕ) :
    Gate.data (o.flow w) t = (Post.read w (Post.index w.length t o.lane)).bind o.mark := by
  cases t with
  | zero =>
    change none = ((Post.row w 0).lane o.lane).bind o.mark
    rw [← Post.seed_eq]; rfl
  | succ t => rw [Gate.data,step,raw]; rfl

theorem snoc (w : Word α) {a : α} {g : Gate V} (eq : o.control a = some g) :
    o.flow (w ++ [a]) = Gate.run o.test g (Gate.data (o.flow w)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [step,List.getLast?_concat,Option.bind_some,eq,List.dropLast_concat,ih,Gate.run]

theorem append (w v : Word α) (gs : Word (Gate V)) (eq : v.map o.control = gs.map some) :
    o.flow (w ++ v) = Gate.chain o.test (o.flow w) gs := by
  induction v generalizing w gs with
  | nil =>
    cases gs <;> simp_all [Gate.chain]
  | cons a v ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [List.map_cons,List.cons.injEq] at eq
      rw [show w ++ a :: v = (w ++ [a]) ++ v by simp,ih _ gs eq.2,snoc _ _ eq.1]
      rfl

end Observer
end CellularAutomata.UniformLocal.Pace.Packing
