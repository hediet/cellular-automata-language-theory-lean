import CellularAutomata.proofs.advice_theory.chunks.replay.deque
import CellularAutomata.proofs.advice_theory.chunks.replay.relay

/-!
# Copyable word registers with prefix tests

For each ordered pair of registers store the part of the first word
after their common prefix. The extra index `none` always denotes the
empty word, so we can also read the last letter of a whole register.
Only the origin chooses the instruction. A simultaneous copy redirects
both indices, even when many registers share a source.
-/

namespace CellularAutomata.Chunks.Replay

open Deque MenuTests

variable {α β I Q : Type}

inductive Edit (β : Type) where
  | snoc (b : β)
  | pop
  deriving DecidableEq, Fintype, Inhabited

def Edit.apply : Edit β → Word β → Word β
  | .snoc b,x => x ++ [b]
  | .pop,x => x.dropLast

inductive Command (I β : Type) where
  | copy (source : I → I)
  | edit (index : I) (action : Edit β)

variable [DecidableEq β]

private def rest : Word β → Word β → Word β
  | x,[] => x
  | [],_ => []
  | a :: x,b :: y => if a = b then rest x y else a :: x

private theorem empty_iff (x y : Word β) : rest x y = [] ↔ x <+: y := by
  induction x generalizing y with
  | nil => cases y <;> simp [rest]
  | cons a x ih =>
    cases y with
    | nil => simp [rest]
    | cons b y => by_cases eq : a = b <;> simp [rest,eq,ih]

@[simp] private theorem empty_rest (y : Word β) : rest [] y = [] :=
  (empty_iff ..).mpr List.nil_prefix

private def actions (last u v : Option β) : Edit β → Op β × Op β
  | .snoc b => if u = none ∧ v = some b then (.stay,.tail) else (.snoc b,.stay)
  | .pop => (.dropLast,if u = none then last.elim .stay .cons else .stay)

private theorem actions_spec (e : Edit β) (x y : Word β) :
    let u := rest x y
    let v := rest y x
    let a := actions x.getLast? u.head? v.head? e
    rest (e.apply x) y = a.1.apply u ∧ rest y (e.apply x) = a.2.apply v := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => cases e <;> exact ⟨rfl,rfl⟩
    | cons b y =>
      cases e with
      | pop => exact ⟨rfl,rfl⟩
      | snoc a =>
        by_cases eq : a = b
        · simp [Edit.apply,rest,eq,actions,Op.apply]
        simp [Edit.apply,rest,eq,Ne.symm eq,actions,Op.apply]
  | cons a x ih =>
    cases y with
    | nil => cases e <;> simp [rest,Edit.apply,actions,Op.apply]
    | cons b y =>
      by_cases eq : a = b
      · subst b
        cases e with
        | snoc c => simpa [Edit.apply,rest,actions] using ih y
        | pop =>
          by_cases nil : x = []
          · simp [nil,rest,Edit.apply,actions,Op.apply]
          simpa only [Edit.apply,List.dropLast_cons_of_ne_nil nil,List.getLast?_cons_of_ne_nil nil,
            rest,ite_true] using ih y
      cases e with
      | snoc c => simp [Edit.apply,rest,eq,Ne.symm eq,actions,Op.apply]
      | pop =>
        by_cases nil : x = []
        · simp [nil,Edit.apply,rest,eq,Ne.symm eq,actions,Op.apply]
        simp [Edit.apply,List.dropLast_cons_of_ne_nil nil,rest,eq,Ne.symm eq,actions,Op.apply]

variable [DecidableEq I]

def Command.apply (u : I → Word β) : Command I β → I → Word β
  | .copy f => u ∘ f
  | .edit k e => fun i => if i = k then e.apply (u i) else u i

def compare (u : I → Word β) := fun i j => decide (u i <+: u j)

private abbrev Store (I β : Type) := Option I → Option I → Layer β

private def word (u : I → Word β) (i : Option I) := i.elim [] u

private def encode (u : I → Word β) (p : ℕ) : Store I β :=
  fun i j => layer (rest (word u i) (word u j)) p

private def observe (r : Store I β) (i j : I) := (r (some i) (some j)).first.isNone

omit [DecidableEq I] in
private theorem observation (u : I → Word β) : observe (encode u 0) = compare u := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [observe,encode,compare,word,empty_iff]

private def effect (k : I) (e : Edit β) (r : Store I β) (j : Option I) :=
  actions (r (some k) none).last (r (some k) j).first (r j (some k)).first e

private def operation (k : I) (e : Edit β) (r : Store I β) (i j : Option I) : Op β :=
  if i = j then .stay
  else if i = some k then (effect k e r j).1
  else if j = some k then (effect k e r i).2
  else .stay

omit [DecidableEq β] in
private theorem edit_word (u : I → Word β) (k : I) (e : Edit β) (i : Option I) :
    word (Command.apply u (.edit k e)) i =
      if i = some k then e.apply (u k) else word u i := by
  cases i <;> simp [word,Command.apply]
  split <;> simp_all

private theorem edit_spec (u : I → Word β) (k : I) (e : Edit β) (i j : Option I) :
    let v := Command.apply u (.edit k e)
    rest (word v i) (word v j) =
      (operation k e (encode u 0) i j).apply (rest (word u i) (word u j)) := by
  have arm (x : Option I) : effect k e (encode u 0) x =
      actions (u k).getLast? (rest (u k) (word u x)).head? (rest (word u x) (u k)).head? e := by
    simp [effect,encode,word,rest]
  dsimp only
  by_cases same : i = j
  · subst j
    rw [operation,ite_eq_left rfl,Op.apply,(empty_iff ..).mpr List.prefix_rfl,
      (empty_iff ..).mpr List.prefix_rfl]
  rw [edit_word,edit_word,operation,ite_eq_right same]
  by_cases l : i = some k
  · have r : j ≠ some k := fun eq => same (l.trans eq.symm)
    rw [ite_eq_left l,ite_eq_right r,ite_eq_left l,arm,l]
    exact (actions_spec e (u k) (word u j)).1
  by_cases r : j = some k
  · rw [ite_eq_right l,ite_eq_left r,ite_eq_right l,ite_eq_left r,arm,r]
    exact (actions_spec e (u k) (word u i)).2
  simp [l,r,Op.apply]

private def change (r : Store I β) (l : Option (Store I β)) (c d : Store I β) :
    Command I β → Store I β
  | .copy f => fun i j => c (i.map f) (j.map f)
  | .edit k e => fun i j =>
    (operation k e r i j).localStep (l.map fun m => m i j) (c i j) (d i j)

private theorem change_spec (u : I → Word β) (a : Command I β) (p : ℕ)
    (l : Option (Store I β))
    (prev : ∀ i j, l.map (fun m => m i j) = left (rest (word u i) (word u j)) p) :
    encode (a.apply u) p = change (encode u 0) l (encode u p) (encode u (p+1)) a := by
  funext i j
  cases a with
  | copy f => cases i <;> cases j <;> rfl
  | edit k e =>
    simp only [change,prev]
    unfold encode
    rw [edit_spec,Op.spec]
    rfl

structure Program (α I β Q : Type) where
  start : Q
  next : Q → α → (I → I → Bool) → Q × Command I β

namespace Program

variable (P : Program α I β Q)

def step (z : Q × (I → Word β)) (a : α) :=
  let d := P.next z.1 a (compare z.2)
  (d.1,d.2.apply z.2)

def run (w : Word α) := w.foldl P.step (P.start,fun _ => [])

theorem snoc (w : Word α) (a : α) : P.run (w ++ [a]) = P.step (P.run w) a := by
  simp [run,List.foldl_append]

private def row (w : Word α) (p : ℕ) : Q × Store I β := ((P.run w).1,encode (P.run w).2 p)

private def relay : Relay α (Q × Store I β) where
  seed := (P.start,fun _ _ => blank)
  step x root l c r :=
    let d := P.next root.1 x (observe root.2)
    (d.1,change root.2 (l.map Prod.snd) c.2 r.2 d.2)

private theorem runs : P.relay.Runs P.row := by
  constructor
  · intro p
    refine Prod.ext rfl ?_
    funext i j
    cases i <;> cases j <;> exact empty p
  · intro w a
    simp only [row,snoc,step,relay,observation]
    exact Prod.ext rfl (change_spec _ _ 0 none fun _ _ => rfl)
  · intro w a p
    simp only [row,snoc,step,relay,observation,Option.map_some]
    exact Prod.ext rfl (change_spec _ _ (p+1) (some (encode (P.run w).2 p)) fun _ _ => rfl)

set_option synthInstance.maxSize 1024 in
theorem test [Alphabet α] [Alphabet I] [Alphabet β] [Alphabet Q]
    (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) (accept : Q → (I → I → Bool) → Bool) :
    Test fun w => accept (P.run w).1 (compare (P.run w).2) = true := by
  refine (P.runs.test (fun z => accept z.1 (observe z.2)) collapse).congr fun w => ?_
  simp only [row,observation]

end Program
end CellularAutomata.Chunks.Replay
