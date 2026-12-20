import CellularAutomata.proofs.advice_theory.chunks.indexed.stream
import CellularAutomata.proofs.advice_theory.chunks.replay.linker
import CellularAutomata.proofs.advice_theory.chunks.smoothing.menu

/-!
# An indexed block of register commands

Copy all the chosen parents simultaneously, then make one edit per
slot per tick, leaving finished slots untouched. An append reads the
letter at the old length plus the local tick; no simulation is needed
to look up a command.
-/

namespace CellularAutomata.Indexed

open Chunks.Replay MenuTests Advice

set_option linter.concreteInstances false
set_option synthInstance.maxSize 2048

variable {J β X : Type} [Alphabet J] [Alphabet X] [Alphabet β]

theorem Letter.select {P : Word X → J → Prop} (t : ∀ i, Test fun w => P w i) :
    Letter fun w => Classical.epsilon (P w) := by
  classical
  have g : Letter (fun w i => decide (P w i)) := Letter.pi fun i => Letter.bit (t i)
  exact (g.map fun b => Classical.epsilon fun i => b i = true).congr fun w => by simp

theorem Row.choose [Collapsed] {i : Word X → J} (h : Letter i)
    {v : Word X → J → Word β} (g : ∀ j, Row fun w => v w j) :
    Row fun w => v w (i w) := by
  have bound := Qty.sum Finset.univ (fun w j => (v w j).length) fun j => (g j).length
  refine Row.build bound (fun w => Finset.single_le_sum (f := fun j => (v w j).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i w))) ?_
  intro Y _ k π hk
  exact (h.lift π).choose (f := fun w j => (v (w.map π) j)[k w]?) fun j =>
    ((g j).lift π).get hk

namespace Commands

def change (x y : Word β) (k : ℕ) : Option (Edit β) :=
  if y.length+k < x.length then some .pop else y[x.length+k]?.map Edit.snoc

private def play (x y : Word β) (k : ℕ) :=
  (List.range k).foldl (fun z i => (change x y i).elim z fun e => e.apply z) x

omit [Alphabet β] in
private theorem advance (x y : Word β) (k : ℕ) :
    play x y (k+1) = (change x y k).elim (play x y k) fun e => e.apply (play x y k) := by
  simp [play,List.range_succ]

omit [Alphabet β] in
private theorem edits {x y : Word β} {d : ℕ} (ok : Smoothing.Edit d x y) :
    play x y d = y := by
  rcases ok with ⟨pre,len⟩|⟨pre,len⟩
  · have grow (k : ℕ) : play x y k = y.take (x.length+k) := by
      induction k with
      | zero => exact List.prefix_iff_eq_take.mp pre
      | succ k ih =>
        rw [advance,ih,change,ite_eq_right (by have := pre.length_le;omega),
          ← Nat.add_assoc,List.take_add_one (i := x.length+k)]
        cases y[x.length+k]? <;> simp [Edit.apply]
    rw [grow,List.take_of_length_le len]
  have shrink (k : ℕ) : play x y k = x.take (max y.length (x.length-k)) := by
    have le := pre.length_le
    induction k with
    | zero => simp [play,max_eq_right le]
    | succ k ih =>
      rw [advance,ih,change]
      split
      · rw [Option.elim_some,Edit.apply,List.dropLast_take (by omega)]
        congr 1
        omega
      rw [List.getElem?_eq_none (by omega : y.length ≤ x.length+k)]
      simp only [Option.map_none,Option.elim_none]
      congr 1
      omega
  rw [shrink,max_eq_left (by omega)]
  exact (List.prefix_iff_eq_take.mp pre).symm

noncomputable def parent (d : ℕ) (u : J → Word β) (y : Word β) :=
  Classical.epsilon fun j => Smoothing.Edit d (u j) y

private def update (x y : J → Word β) (k : ℕ) : Action J β :=
  .inr fun j => change (x j) (y j) k

noncomputable def steps (d : ℕ) (u v : J → Word β) : List (Action J β) :=
  let f := fun j => parent d u (v j)
  .inl f :: (List.range d).map (update (u ∘ f) v)

omit [Alphabet β] in
theorem perform {d : ℕ} {u v : J → Word β}
    (ready : ∀ i, ∃ j, Smoothing.Edit d (u j) (v i)) :
    (steps d u v).foldl act u = v := by
  have run (x : J → Word β) (n : ℕ) (i : J) :
      ((List.range n).map (update x v)).foldl act x i = play (x i) (v i) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.foldl_append,List.map_singleton,
        List.foldl_cons,List.foldl_nil,advance]
      simp only [update,act,ih]
  let f := fun j => parent d u (v j)
  funext i
  exact (run (u ∘ f) d i).trans (edits (Classical.epsilon_spec (ready i)))

noncomputable def block (d : ℕ) (u v : J → Word β) :=
  (steps d u v).map some ++ [none]

omit [Alphabet β] in
@[simp] theorem length (d : ℕ) (u v : J → Word β) : (block d u v).length = d+2 := by
  simp [block,steps]

variable {x y : Word X → Word β} {d : Word X → ℕ} {u v : Word X → J → Word β}

private theorem test (k : Qty d) (a : Row x) (b : Row y) :
    Test fun w => Smoothing.Edit (d w) (x w) (y w) :=
  ((a.pre b).conj (b.length.le (a.length.add k))).disj
    ((b.pre a).conj (a.length.le (b.length.add k)))

private theorem edit (a : Row x) (b : Row y) (k : Qty d) :
    Letter fun w => change (x w) (y w) (d w) :=
  Letter.branch ((b.length.add k).lt a.length) (Letter.const (some Edit.pop))
    ((b.get (a.length.add k)).map (Option.map Edit.snoc))

theorem row [Collapsed] (k : Qty d)
    (a : ∀ j, Row fun w => u w j) (b : ∀ j, Row fun w => v w j) :
    Row fun w => block (d w) (u w) (v w) := by
  let f := fun w i => parent (d w) (u w) (v w i)
  have copy (i) : Letter fun w => f w i := Letter.select fun j => test k (a j) (b i)
  have sources (i) := Row.choose (v := u) (copy i) a
  have first : Letter (fun w => some (.inl (f w) : Action J β)) :=
    (Letter.pi copy).map fun g => some (.inl g : Action J β)
  have rest := Row.range k (fun w n => some (update (u w ∘ f w) (v w) n))
    fun {Y} _ {t} π n => by
      have edits : Letter fun w i =>
          change (u (w.map π) (f (w.map π) i)) (v (w.map π) i) (t w) :=
        Letter.pi fun i => edit ((sources i).lift π) ((b i).lift π) n
      exact edits.map fun g => some (.inr g : Action J β)
  refine ((first.asRow.append rest).append (Letter.const none).asRow).congr fun w _ => ?_
  simp [block,steps,List.map_map,Function.comp_def,f]

end Commands
end CellularAutomata.Indexed
