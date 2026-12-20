import CellularAutomata.proofs.advice_theory.chunks.projection

/-!
# Broadcasting a command per letter down a half-line

At time `2*k+p+1` cell `p` writes layer `p` after command `k`. The
command carries the *old* layer zero. The previous row's left, centre
and right neighbours are three, two and one ticks old respectively.
Input moves left one place every two ticks, on a separate track.
-/

namespace CellularAutomata.Chunks.Replay

open CellAutomaton MenuTests

variable {α Q : Type}

structure Relay (α Q : Type) where
  seed : Q
  step : α → Q → Option Q → Q → Q → Q

namespace Relay

private abbrev Pulse (α Q : Type) := Option (α × Q × Q)

private structure Cell (α E : Type) where
  raw : Option α
  feed : Option α
  hold : Option α
  now : E
  prev : E
  past : E
  deriving DecidableEq, Inhabited, Fintype

variable (R : Relay α Q)

private def value (e : Pulse α Q) := e.elim R.seed (·.2.2)

private def send (a : α) (c r : Pulse α Q) : Pulse α Q :=
  let q := R.value c
  some (a,q,R.step a q none q (R.value r))

private def pass (cmd l c r : Pulse α Q) : Pulse α Q :=
  cmd.map fun z => (z.1,z.2.1,R.step z.1 z.2.1 (some (R.value l)) (R.value c) (R.value r))

variable [Alphabet α] [Alphabet Q] (accept : Q → Bool)

private def machine : CA_2n α where
  Q := Cell α (Pulse α Q)
  embed a := ⟨a,a,a,none,none,none⟩
  δ l c r :=
    let e := if l.raw.isNone && c.raw.isSome then R.send (c.feed.getD default) c.prev r.now
      else R.pass l.now l.past c.prev r.now
    ⟨c.raw,r.hold,c.feed,e,c.now,c.prev⟩
  project c := accept (R.value c.prev)

private def cell (w : Word α) (t : ℕ) (p : ℤ) : Cell α (Pulse α Q) :=
  (R.machine accept).nextt w t p

private def pulse (w : Word α) (t p : ℕ) := (R.cell accept w t p).now

private theorem raw (w : Word α) (t : ℕ) (p : ℤ) :
    (R.cell accept w t p).raw = word_to_config w p := by
  induction t with
  | zero => rfl
  | succ t ih => unfold cell;rw [nextt_succ,next_apply];exact ih

private theorem feed (w : Word α) (k p : ℕ) :
    (R.cell accept w (2*k) p).feed = w[p+k]? := by
  induction k generalizing p with
  | zero => exact Separation.Blocks.lookup w p
  | succ k ih =>
    unfold cell
    rw [Nat.mul_succ,nextt_succ,next_apply]
    change (R.cell accept w (2*k+1) (↑p+1)).hold = _
    unfold cell
    rw [nextt_succ,next_apply,show (p:ℤ)+1 = ↑(p+1:ℕ) by omega,
      show p+(k+1) = (p+1)+k by omega]
    exact ih (p+1)

private theorem prev (w : Word α) (t p : ℕ) :
    (R.cell accept w t p).prev = R.pulse accept w (t-1) p := by
  cases t with
  | zero => rfl
  | succ t => unfold cell;rw [nextt_succ,next_apply];rfl

private theorem past (w : Word α) (t p : ℕ) :
    (R.cell accept w t p).past = R.pulse accept w (t-2) p := by
  cases t with
  | zero => rfl
  | succ t => unfold cell;rw [nextt_succ,next_apply];exact R.prev accept w t p

private theorem origin {w : Word α} {k : ℕ} (lt : k < w.length) :
    R.pulse accept w (2*k+1) 0 =
      R.send w[k] (R.pulse accept w (2*k-1) 0) (R.pulse accept w (2*k) 1) := by
  have left : (R.cell accept w (2*k) (-1)).raw = none := by
    rw [raw];simp [word_to_config]
  have head : (R.cell accept w (2*k) 0).raw.isSome = true := by
    rw [raw];simp [word_to_config,show 0 < w.length by omega]
  have letter := R.feed accept w k 0
  have old := R.prev accept w (2*k) 0
  rw [zero_add,List.getElem?_eq_getElem lt,Nat.cast_zero] at letter
  rw [Nat.cast_zero] at old
  unfold pulse cell
  rw [nextt_succ,next_apply]
  change (if (R.cell accept w (2*k) (-1)).raw.isNone && (R.cell accept w (2*k) 0).raw.isSome then
    R.send ((R.cell accept w (2*k) 0).feed.getD default) (R.cell accept w (2*k) 0).prev
      (R.pulse accept w (2*k) 1) else _) = _
  rw [left,head,letter,old]
  rfl

private theorem right (w : Word α) (t p : ℕ) :
    R.pulse accept w (t+1) (p+1) = R.pass (R.pulse accept w t p)
      (R.pulse accept w (t-2) p) (R.pulse accept w (t-1) (p+1))
      (R.pulse accept w t (p+2)) := by
  unfold pulse cell
  rw [nextt_succ,next_apply,show (↑(p+1:ℕ):ℤ)-1 = p by omega,
    show (↑(p+1:ℕ):ℤ)+1 = ↑(p+2:ℕ) by omega]
  change (if (R.cell accept w t p).raw.isNone && (R.cell accept w t (↑(p+1:ℕ))).raw.isSome
    then _ else R.pass (R.pulse accept w t p) (R.cell accept w t p).past
      (R.cell accept w t (↑(p+1:ℕ))).prev (R.pulse accept w t (p+2))) = _
  rw [raw,raw,Separation.Blocks.lookup,Separation.Blocks.lookup,past,prev]
  by_cases lt : p < w.length
  · rw [List.getElem?_eq_getElem lt];rfl
  rw [List.getElem?_eq_none (by omega : w.length ≤ p+1)]
  simp only [Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false]
  rfl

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

theorem Runs.trace (run : R.Runs row) (w : Word α) {k : ℕ} (le : k ≤ w.length) (p : ℕ) :
    R.value (R.pulse accept w (2*k+p-1) p) = row (w.take k) p := by
  induction k generalizing p with
  | zero =>
    rw [early _ _ _ (by omega),List.take_zero,run.init]
    rfl
  | succ k ih =>
    have old := ih (Nat.le_of_lt le)
    have pulse_eq (p : ℕ) : R.pulse accept w (2*k+p+1) p =
        some (w[k],row (w.take k) 0,row (w.take (k+1)) p) := by
      rw [List.take_succ_eq_append_getElem le]
      induction p with
      | zero =>
        rw [Nat.add_zero,Relay.origin _ _ le,send,run.origin]
        have c := old 0
        have r := old 1
        simp only [Nat.add_zero,Nat.add_sub_cancel] at c r
        rw [c,r]
      | succ p ip =>
        rw [Nat.add_assoc] at ip
        rw [Relay.right,ip,pass,Option.map_some,run.right]
        have r := old (p+2)
        rw [show 2*k+(p+2)-1 = 2*k+(p+1) by omega] at r
        rw [show 2*k+(p+1)-2 = 2*k+p-1 by omega,old p,old (p+1),r]
    rw [show 2*(k+1)+p-1 = 2*k+p+1 by omega,pulse_eq]
    rfl

/-- A dummy final letter gives the `2*(n-1)` deadline. Remove it by
right quotient *after* applying language collapse. -/
theorem Runs.test (run : R.Runs row) (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    Test fun w => accept (row w 0) = true := by
  have base : Test fun w => w ∈ (R.machine accept).L := by
    rw [Test.iff_rt,Separation.collapse_of_binary collapse,← ca_2n_eq_ca_lt]
    exact ⟨R.machine accept,rfl⟩
  refine (base.snoc default).congr fun w => ?_
  let v := w ++ [default]
  have h := run.trace accept v (k := w.length) (by simp [v]) 0
  rw [Nat.add_zero,show v.take w.length = w from List.take_left] at h
  change accept (R.value (R.cell accept v (2*(v.length-1)) (↑(0:ℕ))).prev) = true ↔ _
  rw [prev,show v.length-1 = w.length by simp [v],h]

end Relay
end CellularAutomata.Chunks.Replay
