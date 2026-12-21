import CellularAutomata.proofs.advice_theory.chunks.projection

/-!
# Real-time broadcast down a half-line

At time `k+p` cell `p` holds layers `2*p, 2*p+1` after `k` commands.
Its right neighbour is one command behind. Reconstruct just that
neighbour's low lane from its two lanes and the previous command,
old root and old high lane saved here. The same saved high lane
supplies the left boundary to the next cell as the command travels.
-/

namespace CellularAutomata.Chunks.Replay

open CellAutomaton MenuTests

variable {α Q : Type}

structure Relay (α Q : Type) where
  seed : Q
  step : α → Q → Option Q → Q → Q → Q

namespace Relay

private structure Message (α Q : Type) where
  letter : α
  root : Q
  oldHigh : Q
  lanes : Q × Q
  deriving DecidableEq, Inhabited, Fintype

private abbrev Pulse (α Q : Type) := Option (Message α Q)

private structure Cell (α E : Type) where
  raw : Option α
  feed : Option α
  now : E
  deriving DecidableEq, Inhabited, Fintype

variable (R : Relay α Q)

private def value (e : Pulse α Q) := e.elim (R.seed,R.seed) Message.lanes

private def edge (c r : Pulse α Q) :=
  c.elim R.seed fun z =>
    R.step z.letter z.root (some z.oldHigh) (R.value r).1 (R.value r).2

private def write (a : α) (q : Q) (l : Option Q) (c r : Pulse α Q) : Message α Q :=
  let u := R.value c
  ⟨a,q,u.2,R.step a q l u.1 u.2,R.step a q (some u.1) u.2 (R.edge c r)⟩

private def pass (l c r : Pulse α Q) : Pulse α Q :=
  l.map fun z => R.write z.letter z.root (some z.oldHigh) c r

variable [Alphabet α] [Alphabet Q] (accept : Q → Bool)

private def machine : CA_rt α where
  Q := Cell α (Pulse α Q)
  embed a := ⟨a,a,none⟩
  δ l c r :=
    let e := if l.raw.isNone && c.raw.isSome then
        some (R.write (c.feed.getD default) (R.value c.now).1 none c.now r.now)
      else R.pass l.now c.now r.now
    ⟨c.raw,r.feed,e⟩
  project c := accept (R.value c.now).1

private def cell (w : Word α) (t : ℕ) (p : ℤ) : Cell α (Pulse α Q) :=
  (R.machine accept).nextt w t p

private def pulse (w : Word α) (t p : ℕ) := (R.cell accept w t p).now

private theorem raw (w : Word α) (t : ℕ) (p : ℤ) :
    (R.cell accept w t p).raw = word_to_config w p := by
  induction t with
  | zero => rfl
  | succ t ih => unfold cell;rw [nextt_succ,next_apply];exact ih

private theorem feed (w : Word α) (k p : ℕ) :
    (R.cell accept w k p).feed = w[p+k]? := by
  induction k generalizing p with
  | zero => exact Separation.Blocks.lookup w p
  | succ k ih =>
    unfold cell
    rw [nextt_succ,next_apply,show (p:ℤ)+1 = ↑(p+1:ℕ) by omega,
      show p+(k+1) = (p+1)+k by omega]
    exact ih (p+1)

private theorem origin {w : Word α} {k : ℕ} (lt : k < w.length) :
    R.pulse accept w (k+1) 0 = some (R.write w[k] (R.value (R.pulse accept w k 0)).1
      none (R.pulse accept w k 0) (R.pulse accept w k 1)) := by
  have left : (R.cell accept w k (-1)).raw = none := by
    rw [raw];simp [word_to_config]
  have head : (R.cell accept w k 0).raw.isSome = true := by
    rw [raw];simp [word_to_config,show 0 < w.length by omega]
  have letter := R.feed accept w k 0
  rw [zero_add,List.getElem?_eq_getElem lt,Nat.cast_zero] at letter
  unfold pulse cell
  rw [nextt_succ,next_apply]
  change (if (R.cell accept w k (-1)).raw.isNone && (R.cell accept w k 0).raw.isSome then
    some (R.write ((R.cell accept w k 0).feed.getD default) _ _ _ _) else _) = _
  rw [left,head,letter]
  rfl

private theorem right (w : Word α) (t p : ℕ) :
    R.pulse accept w (t+1) (p+1) = R.pass (R.pulse accept w t p)
      (R.pulse accept w t (p+1)) (R.pulse accept w t (p+2)) := by
  unfold pulse cell
  rw [nextt_succ,next_apply,show (↑(p+1:ℕ):ℤ)-1 = p by omega,
    show (↑(p+1:ℕ):ℤ)+1 = ↑(p+2:ℕ) by omega]
  change (if (R.cell accept w t p).raw.isNone && (R.cell accept w t (↑(p+1:ℕ))).raw.isSome
    then _ else _) = _
  rw [raw,raw,Separation.Blocks.lookup,Separation.Blocks.lookup]
  by_cases lt : p < w.length
  · rw [List.getElem?_eq_getElem lt];rfl
  rw [List.getElem?_eq_none (by omega : w.length ≤ p+1)]
  simp only [Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false]

private theorem early (w : Word α) {t p : ℕ} (le : t ≤ p) :
    R.pulse accept w t p = none := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    obtain _|p := p
    · omega
    rw [right,ih (by omega)]
    rfl

structure Runs (row : Word α → ℕ → Q) : Prop where
  init : ∀ p, row [] p = R.seed
  origin : ∀ w a, row (w ++ [a]) 0 =
    R.step a (row w 0) none (row w 0) (row w 1)
  right : ∀ w a p, row (w ++ [a]) (p+1) =
    R.step a (row w 0) (some (row w p)) (row w (p+1)) (row w (p+2))

variable {R} {row : Word α → ℕ → Q}

private theorem Runs.trace (run : R.Runs row) (w : Word α) {k : ℕ} (le : k ≤ w.length) (p : ℕ) :
    R.value (R.pulse accept w (k+p) p) = (row (w.take k) (2*p),row (w.take k) (2*p+1)) ∧
    R.edge (R.pulse accept w (k+p) p) (R.pulse accept w (k+p) (p+1)) =
      row (w.take k) (2*p+2) := by
  induction k generalizing p with
  | zero =>
    rw [early _ _ _ (by omega),List.take_zero,run.init,run.init,run.init]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    have old := ih (Nat.le_of_lt le)
    have pulse_eq (p : ℕ) : R.pulse accept w (k+p+1) p =
        some ⟨w[k],row (w.take k) 0,row (w.take k) (2*p+1),
          row (w.take (k+1)) (2*p),row (w.take (k+1)) (2*p+1)⟩ := by
      rw [List.take_succ_eq_append_getElem le]
      induction p with
      | zero =>
        have here := old 0
        simp only [Nat.add_zero,Nat.zero_add] at here
        rw [Nat.add_zero,Relay.origin _ _ le,write,here.1,here.2,
          Nat.mul_zero,run.origin,run.right]
      | succ p ip =>
        rw [Nat.add_assoc] at ip
        rw [Relay.right,ip,pass,Option.map_some,write,(old (p+1)).1,
          show p+2 = p+1+1 by omega,(old (p+1)).2,
          show 2*(p+1) = 2*p+1+1 by omega,run.right _ _ (2*p+1),run.right _ _ (2*p+1+1)]
    rw [show k+1+p = k+p+1 by omega,pulse_eq]
    refine ⟨rfl,?_⟩
    rw [edge,Option.elim_some,Nat.add_assoc k p 1,(old (p+1)).1,Nat.mul_succ,
      List.take_succ_eq_append_getElem le]
    exact (run.right _ _ (2*p+1)).symm

/-- One fixed right quotient pays for injecting the first command.
On the empty command stream the projection reads the seed. -/
theorem Runs.test (run : R.Runs row) :
    Test fun w => accept (row w 0) = true := by
  have base : Test fun w => w ∈ (R.machine accept).L := ⟨_,fun _ => Iff.rfl⟩
  refine (base.snoc default).congr fun w => ?_
  let v := w ++ [default]
  have h := (run.trace accept v (k := w.length) (by simp [v]) 0).1
  rw [Nat.add_zero,show v.take w.length = w from List.take_left] at h
  change accept (R.value (R.pulse accept v (v.length-1) 0)).1 = true ↔ _
  rw [show v.length-1 = w.length by simp [v],h]

end Relay
end CellularAutomata.Chunks.Replay
