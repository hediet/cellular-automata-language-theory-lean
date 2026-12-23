import CellularAutomata.proofs.advice_theory.chunks.panel

/-!
# Retaining the spacers of a compiled script

The tap log fixes the successive inputs, not their physical spacing.
The second invariant below is a mask with one bit per instruction.
Together they characterize the input at every site, including gaps.
-/

namespace CellularAutomata.Advice.Unary.Taps

open UniformLocal.Pace.Packing

variable {α I S X : Type} [DecidableEq I]

def index : Pipe.Op α I → Option I
  | .copy i j => if i = j then some i else none
  | .add .. => none

def record : Word (Pipe.Op α I) → (I → Word α) → Word (Option (Word α))
  | [],_ => []
  | a :: w,u => (index a).map u :: record w (Pipe.Op.act u a)

@[simp] theorem size (w : Word (Pipe.Op α I)) (u : I → Word α) :
    (record w u).length = w.length := by induction w generalizing u <;> simp_all [record]

theorem mask (w : Word (Pipe.Op α I)) (u : I → Word α) :
    (record w u).map Option.isSome = w.map (Option.isSome ∘ index) := by
  induction w generalizing u <;> simp_all [record]

theorem contents (w : Word (Pipe.Op α I)) (u : I → Word α) :
    (record w u).filterMap id = Script.log w u := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | add => simp [record,index,Script.log]; exact ih _
    | copy i j => by_cases e : i = j <;> simp [record,index,e,Script.log] <;> exact ih _

omit [DecidableEq I] in
theorem eq {u v : Word (Option α)} (shape : u.map Option.isSome = v.map Option.isSome)
    (data : u.filterMap id = v.filterMap id) : u = v := by
  induction u generalizing v with
  | nil => simpa using shape.symm
  | cons a u ih =>
    cases v with
    | nil => simp at shape
    | cons b v => cases a <;> cases b <;> simp_all <;> apply ih rfl <;> simp_all

private theorem atOp (l r : Word (Pipe.Op α I)) (a : Pipe.Op α I) (u : I → Word α) :
    (record (l ++ a :: r) u)[l.length]? = some ((index a).map (l.foldl Pipe.Op.act u)) := by
  induction l generalizing u <;> simp_all [record]

def read (a : Pipe.Op α I) (s : Pipe.Site S X I) :=
  (index a).bind fun i => s.2.map (· i)

omit [DecidableEq I] in
def showRow (P : Pipe α S X) (d : Trace X) (w : Word (Option (Word α))) (t : ℕ) :=
  w.map fun z => z.map fun u => P.scan d u t

variable (P : Pipe α S X) (d : Trace X) [Inhabited I]

def code (w : Word (Pipe.Op α I)) (i : ℕ) := w[i]?.getD (.copy default default)

def state (w : Word (Pipe.Op α I)) (t i : ℕ) := P.line d (code w) (i+t) i

theorem initial (w : Word (Pipe.Op α I)) (i : ℕ) : state P d w 0 i = P.idle := by
  unfold state
  rw [Nat.add_zero]
  induction i with
  | zero => rfl
  | succ i ih => rw [Pipe.line,ih]; rfl

theorem received (w : Word (Pipe.Op α I)) (t i : ℕ)
    (lt : i < (showRow P d (record w fun _ => []) t).length) :
    read (code w i) (state P d w (t+1) i) = (showRow P d (record w fun _ => []) t)[i] := by
  have hi : i < w.length := by simpa [showRow] using lt
  suffices some (read (code w i) (state P d w (t+1) i)) =
      (showRow P d (record w fun _ => []) t)[i]? by
    rwa [List.getElem?_eq_getElem lt,Option.some.injEq] at this
  obtain ⟨l,a,r,rfl,rfl⟩ : ∃ l a r, w = l ++ a :: r ∧ i = l.length :=
    ⟨w.take i,w[i],w.drop (i+1),by rw [← List.drop_eq_getElem_cons hi,List.take_append_drop],
      (List.length_take_of_le hi.le).symm⟩
  have load : Pipe.Loaded (code (l ++ a :: r)) l :=
    fun j hj => by simp [code,List.getElem?_append_left hj,hj]
  have here : code (l ++ a :: r) l.length = a := by simp [code]
  rw [showRow,List.getElem?_map,atOp,here,state,← Nat.add_assoc,read,
    Pipe.output _ _ _ load a here]
  cases a with
  | add => rfl
  | copy i j =>
    by_cases e : i = j
    · subst j; simp [index,Pipe.Op.act,Pipe.tapes]
    simp [index,e]

end CellularAutomata.Advice.Unary.Taps
