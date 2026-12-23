import CellularAutomata.proofs.advice_theory.chunks.roll
import CellularAutomata.proofs.uniform_local.packing.outputs

/-!
# Executing a printed endpoint layout

The time for a tap is bounded by twice the number of instructions:
one for delivery past each earlier site and one per row of the cone.
Filter out the non-taps only after the last real row has arrived.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

namespace Endpoints

variable {α β I : Type} [Alphabet α] [Alphabet β] [Alphabet I] (C : CArtTransducer α β)

def answer (w : Word α) :=
  if w = [] then default else C.trace w (w.length-1)

private def read (a : Pipe.Op α I) (u : I → Word α) : Option β :=
  match a with
  | .copy i j => if i = j then some (answer C (u i)) else none
  | .add .. => none

private def answers : Word (Pipe.Op α I) → (I → Word α) → Word (Option β)
  | [],_ => []
  | a :: w,u => read C a u :: answers w (Pipe.Op.act u a)

omit [Alphabet α] in
private theorem compact (w : Word (Pipe.Op α I)) (u : I → Word α) :
    (answers C w u).filterMap id = (Script.log w u).map (answer C) := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | add => simp [answers,read,Script.log]; exact ih _
    | copy i j => by_cases eq : i = j <;> simp [answers,read,Script.log,eq] <;> exact ih _

omit [Alphabet α] in
private theorem size (w : Word (Pipe.Op α I)) (u : I → Word α) :
    (answers C w u).length = w.length := by
  induction w generalizing u <;> simp_all [answers]

omit [Alphabet α] in
private theorem atSite (l r : Word (Pipe.Op α I)) (a : Pipe.Op α I) (u : I → Word α) :
    (answers C (l ++ a :: r) u)[l.length]? = some (read C a (l.foldl Pipe.Op.act u)) := by
  induction l generalizing u <;> simp_all [answers]

omit [Alphabet α] in
private theorem small (w : Word (Pipe.Op α I)) (i : I) : (Pipe.tapes w i).length ≤ w.length := by
  induction w using List.reverseRecOn generalizing i with
  | nil => exact le_rfl
  | append_singleton w a ih =>
    rw [Pipe.tapes_snoc,List.length_append,List.length_singleton]
    cases a with
    | add j =>
      by_cases eq : i = j
      · simpa [Pipe.Op.act,eq] using ih j
      simpa [Pipe.Op.act,eq] using (ih i).trans (Nat.le_succ _)
    | copy j k =>
      by_cases eq : i = k
      · simpa [Pipe.Op.act,eq] using (ih j).trans (Nat.le_succ _)
      simpa [Pipe.Op.act,eq] using (ih i).trans (Nat.le_succ _)

private abbrev Cell (I : Type) :=
  Option (Pipe.Op α I) × Pipe.Site (Column.Memory C.Q) (Column.Bus Unit C.Q) I

private abbrev alphabet (A S B I : Type) [Alphabet A] [Alphabet S] [Alphabet B] [Alphabet I] :
    Alphabet (Option A × Pipe.Site S B I) := inferInstance

private def update : Rule (Cell C I) (Cell C I) :=
  fun _ l a _ =>
    let input := l.elim (some fun _ => Column.empty (fun _ => ()) 0) fun s => s.2.2
    (a.1,(Column.ordinary C).pipe.step (a.1.getD default) input a.2)

private def showAt (q : Cell C I) : Option (Option β) :=
  q.1.map fun a => match a with
    | .copy i j => if i = j then
        some (((q.2.2.bind fun x => (x i).2.2.2).map C.project).getD default) else none
    | .add .. => none

private theorem run (w : Word (Pipe.Op α I)) (t : ℕ) (enough : 2*w.length ≤ t) :
    showAt C ∘ (line (update C))^[t] ((fun a => (a,(Column.ordinary C).pipe.idle)) ∘ tape w) =
      tape (answers C w (fun _ => [])) := by
  let P := (Column.ordinary C).pipe
  let input : Trace (Column.Bus Unit C.Q) := Column.empty (fun _ => ())
  let code := fun p => (tape w p).getD default
  have sim (k p) :
      (line (update C))^[k] ((fun a => (a,P.idle)) ∘ tape w) p =
        (tape w p,P.line input code k p) := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      cases p <;> simp only [line,ih,update,Pipe.line,Option.elim_none,Option.elim_some] <;> rfl
  funext p
  rw [Function.comp_apply,sim,showAt]
  by_cases l : p < w.length
  · have split : ∃ u a r, w = u ++ a :: r ∧ p = u.length :=
      ⟨w.take p,w[p],w.drop (p+1),by rw [← List.drop_eq_getElem_cons l,List.take_append_drop],
        (List.length_take_of_le l.le).symm⟩
    obtain ⟨u,a,r,eq,len⟩ := split
    subst w p
    have load : Pipe.Loaded code u := by
      intro j lt
      simp [code,tape,List.getElem?_append_left lt,lt]
    have here : tape (u ++ a :: r) u.length = some a := by simp [tape]
    rw [here,Option.map_some,tape,atSite]
    cases a with
    | add => rfl
    | copy i j =>
      by_cases same : i = j
      · subst j
        have atOp : code u.length = .copy i i := by simp [code,tape]
        have past : u.length < t := by simp at enough; omega
        obtain ⟨k,whenAt⟩ := Nat.exists_eq_add_of_le (show u.length+1 ≤ t from past)
        rw [show t = u.length+k+1 by omega,Pipe.output _ _ _ load _ atOp]
        let y := Pipe.tapes u i
        have le : y.length ≤ k+1 := by
          have := small u i
          simp at enough
          unfold y; omega
        change some (if i = i then some (((P.scan input
          (Pipe.tapes (u ++ [.copy i i]) i) k).2.2.2.map C.project).getD default)
          else none) = some (read C (.copy i i) (Pipe.tapes u))
        rw [Pipe.tapes_snoc,show Pipe.Op.act (Pipe.tapes u) (.copy i i) i = y by
          simp [Pipe.Op.act,y],Column.scan (Column.exact C y)]
        change _ = some (if i = i then some (answer C y) else none)
        by_cases z : y = []
        · simp [answer,z,Column.bus,Column.latch]
        have pos := List.length_pos_of_ne_nil z
        simp [answer,z,Column.bus,Column.latch,pos,le]
        rfl
      simp [read,same]
  · simp [tape,List.getElem?_eq_none (le_of_not_gt l),List.getElem?_eq_none
      (show (answers C w (fun _ => [])).length ≤ p by rw [size]; omega)]

theorem execute {w : ℕ → Word (Pipe.Op α I)} (h : Printable w) :
    Printable fun b => (Script.log (w b) (fun _ => [])).map (answer C) := by
  obtain ⟨k,ok⟩ := h.short
  let _ : Alphabet (Column.Row C.Q) := inferInstance
  let _ : Alphabet (Column.Memory C.Q) := inferInstance
  let _ : Alphabet (Column.Bus Unit C.Q) := inferInstance
  have all : Printable fun b => answers C (w b) (fun _ => []) := by
    refine Built.thenRun h ⟨2*k,Cell C I,alphabet (Pipe.Op α I) (Column.Memory C.Q)
      (Column.Bus Unit C.Q) I,fun a => (a,(Column.ordinary C).pipe.idle),
      update C,showAt C,fun b t time => run C (w b) t ?_⟩
    rw [Nat.mul_assoc] at time
    exact (Nat.mul_le_mul_left 2 (ok b)).trans time
  exact (all.filterMap id).congr fun _ => compact C _ _

end Endpoints
end CellularAutomata.Advice.Unary
