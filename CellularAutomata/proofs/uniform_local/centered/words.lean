import CellularAutomata.proofs.uniform_local.centered.composition
import CellularAutomata.proofs.uniform_local.prefixes

/-!
# Reading a word from an opaque computation

Run the table symbolically in the proof. Agreement for all *finite*
Boolean targets forces the selected term to be the exact target cone.
Read the last leaf of each right branch along its middle chain. Within
one local step the result is a single register reference (or none)
followed by a short word determined just by the rightmost letters.
-/

namespace CellularAutomata.UniformLocal

variable {α β Γ R : Type}

namespace Term

def close : Term (β ⊕ Empty) → Term β
  | .leaf (.inl a) => .leaf a
  | .leaf (.inr i) => i.elim
  | .node l m r => .node l.close m.close r.close

theorem eval_close (C : CellAutomaton β Bool) (t : Term (β ⊕ Empty)) :
    t.close.eval C = t.plug C Empty.elim := by
  induction t with
  | leaf a => cases a with
    | inl => rfl
    | inr i => exact i.elim
  | node l m r hl hm hr => rw [close,eval,hl,hm,hr,plug]

def spine : Term (Option Γ) → Word Γ
  | .leaf a => a.toList
  | .node _ m r => m.spine ++ r.last.toList

private theorem spine_tip (t : ℕ) (w : Word Γ) (len : w.length = t+1) :
    (tip t w).spine = w := by
  induction t generalizing w with
  | zero =>
    change w.getLast?.toList = w
    simpa only [len,Nat.sub_self,List.take_zero,List.nil_append] using List.take_append_getLast? w
  | succ t ih =>
    rw [tip,spine,tip_last,ih _ (by simp [len]),List.dropLast_eq_take,List.take_append_getLast?]

theorem spine_root (w : Word Γ) (ne : w ≠ []) : (root w).spine = w :=
  spine_tip _ _ (by have := List.length_pos_of_ne_nil ne;omega)

def edge (v : R → β) (t : Term (β ⊕ R)) := Sum.elim id v t.last

theorem edge_fill (f : R → Term (β ⊕ Empty)) (t : Term (β ⊕ R)) :
    (t.fill f).close.last = t.edge (fun i => (f i).close.last) := by
  induction t with
  | leaf a => cases a <;> rfl
  | node _ _ _ _ _ h => exact h

def command (v : R → Option Γ) : Term (Option Γ ⊕ R) → Option R × Word Γ
  | .leaf (.inl a) => (none,a.toList)
  | .leaf (.inr i) => (some i,[])
  | .node _ m r =>
    let old := command v m
    (old.1,old.2 ++ (r.edge v).toList)

theorem parent {P : R → Prop} {t : Term (Option Γ ⊕ R)} (h : t.follows P)
    (v : R → Option Γ) {i} (hi : (t.command v).1 = some i) : P i := by
  induction t with
  | leaf a => cases a with
    | inl => contradiction
    | inr j => exact Option.some.inj hi ▸ (show P j from h)
  | node _ _ _ _ ih _ => exact ih h hi

theorem spine_fill (f : R → Term (Option Γ ⊕ Empty)) (t : Term (Option Γ ⊕ R)) :
    let cmd := t.command fun i => (f i).close.last
    (t.fill f).close.spine =
      (cmd.1.elim [] fun i => (f i).close.spine) ++ cmd.2 := by
  induction t with
  | leaf a => cases a <;> simp [command,fill,close,spine]
  | node l m r _ ih _ =>
    simp only [command,fill,close,spine,edge_fill,ih,List.append_assoc]

end Term

namespace Table

open Flat (near)

variable (T : Table (Option α) (Option Γ)) (w : Word α)

def run : ℕ → Config (T.Symbolic Empty)
  | 0 => fun p => T.beginCell (word_to_config w p)
  | t+1 => fun p => T.advance (near (run t (p-1)) (run t p) (run t (p+1)))

theorem interpret_run (C : CellAutomaton (Option Γ) β) (t : ℕ) (p : ℤ) :
    T.interpret C Empty.elim (T.run w t p) = (T.compile C).nextt w t p := by
  induction t generalizing p with
  | zero => exact T.interpret_begin C Empty.elim _
  | succ t ih =>
    rw [run,interpret_advance,CellAutomaton.nextt_succ,CellAutomaton.next_apply,
      ← ih (p-1),← ih p,← ih (p+1)]
    change _ = T.update C (near _ _ _)
    rw [near_map (T.interpret C (S := Empty) Empty.elim)];rfl

theorem exact_term {A : Advice α Γ}
    (ok : CellAutomaton.PreservesRtEndpointOn A (fun _ => True) (T.compile (β := Bool)))
    (ne : w ≠ []) :
    (T.finish (T.run w (w.length-1) 0)).close = root (A w) := by
  classical
  have nonempty : A w ≠ [] :=
    List.ne_nil_of_length_pos (by simpa using List.length_pos_of_ne_nil ne)
  apply Probe.identify
  intro C
  rw [Term.eval_close,interpret_finish,eval_root C _ nonempty,advice_len,← ok C w trivial ne,
    CellAutomaton.trace_eq_comp,CellAutomaton.comp_apply,← interpret_run]
  rfl

end Table
end CellularAutomata.UniformLocal
