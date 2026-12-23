import CellularAutomata.proofs.advice_theory.chunks.fabric
import CellularAutomata.proofs.advice_theory.chunks.fans

/-!
# Physical footprints of scripts with shared trunks

Unlike the log, a footprint includes every fork and every column.
The proof separates spacing (which does not depend on the logical
input) from the identities and order of the probes.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Script

variable {α I X : Type}

def footprint : Script α → Word α → Word (Option (Word α))
  | .write w,_ => List.replicate w.length none
  | .probe,x => [some x]
  | .seq u v,x => footprint u x ++ footprint v (u.visit x).1
  | .branch u,x => none :: footprint u x

theorem footprint_each (l : List X) (f : X → Script α) (x : Word α) :
    footprint (each l f) x = l.flatMap fun i => none :: footprint (f i) x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change footprint (.seq (.branch (f i)) (each l f)) x = _
    rw [footprint,footprint,visit,ih,List.flatMap_cons]

private theorem readings (p : Script α) (x : Word α) :
    (footprint p x).filterMap id = (p.visit x).2 := by
  induction p generalizing x with
  | write w =>
    simp only [footprint,visit]
    induction w.length with
    | zero => rfl
    | succ _ ih => rw [List.replicate_succ,List.filterMap_cons]; exact ih
  | probe => rfl
  | seq u v l r => rw [footprint,List.filterMap_append,l,r];rfl
  | branch u ih => rw [footprint,List.filterMap_cons];exact ih _

private theorem spacing (p : Script α) (x : Word α) (m i : ℕ) (fit : i+p.depth ≤ m) :
    (Script.code m p i).map (Option.isSome ∘ Taps.index) = (footprint p x).map Option.isSome := by
  induction p generalizing x i with
  | write w => simp [Script.code,Taps.index,footprint,Function.comp_def,List.map_const']
  | probe => simp [Script.code,Taps.index,footprint]
  | seq a b l r =>
    rw [depth] at fit
    rw [Script.code,footprint,List.map_append,List.map_append,l x i (by omega),r _ i (by omega)]
  | branch p ih =>
    rw [depth] at fit
    rw [Script.code,footprint,List.map_cons,List.map_cons,ih x (i+1) (by omega)]
    congr 1
    let a : Fin (m+1) := ⟨min m i,by omega⟩
    let b : Fin (m+1) := ⟨min m (i+1),by omega⟩
    have ne : a ≠ b := by unfold a b;intro h;have := congrArg Fin.val h;dsimp at this;omega
    change (Taps.index (.copy a b : Pipe.Op α _)).isSome = false
    simp [Taps.index,ne]

def base (a : α) {β : Type} (e : Edges I β) (t : ℕ) :=
  List.replicate (e.stem (t+1)).length a

namespace Edges

variable {β : Type} [Alphabet I] (a : α) (m : ℕ) {e : Edges I β} {p : ℕ → Script α}

def planRow (t : ℕ) (e : Edges I β) (p : ℕ → Script α) :=
  List.replicate (e.advanceBy (t+1)+1) none ++ footprint (p t) (base a e t)

private theorem mask (t : ℕ) (h : (p t).depth ≤ m) :
    (e.bundle a m p t).map (Option.isSome ∘ Taps.index) =
      (planRow a t e p).map Option.isSome := by
  simp only [bundle,planRow,List.map_append,List.map_cons,List.map_replicate,
    List.map_map,List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]
  congr 1
  congr 1
  rw [← spacing (p t) (base a e t) m 0 (by simpa)]
  apply List.map_congr_left
  intro d _
  cases d with
  | add => rfl
  | copy i j =>
    change (Taps.index (.copy (.inr i) (.inr j) : Pipe.Op α (I ⊕ Fin (m+1)))).isSome = _
    by_cases eq : i = j <;> simp [Taps.index,eq]

theorem packed (order : e.Forward) (h : ∀ t, (p t).depth ≤ m) (N : ℕ) :
    Taps.record ((List.range N).flatMap (e.bundle a m p)) (fun _ => []) =
      (List.range N).flatMap (fun t => planRow a t e p) := by
  apply Taps.eq
  · rw [Taps.mask,List.map_flatMap,List.map_flatMap]
    exact List.flatMap_congr fun t _ => mask a m t (h t)
  rw [Taps.contents,(loaded a m order h N).2,List.filterMap_flatMap]
  symm
  refine List.flatMap_congr fun t _ => ?_
  rw [planRow,List.filterMap_append,readings]
  have off (n : ℕ) : (List.replicate n (none : Option (Word α))).filterMap id = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.filterMap_cons];exact ih
  rw [off];rfl

variable [Alphabet α] {S Y Q O : Type} [Alphabet S] [Alphabet X] [Alphabet Y] [Alphabet Q]
    [Alphabet O]

theorem Ledger.panels (h : e.Ledger) (pr : Printed series p) (depth : ∀ t, (p t).depth ≤ m)
    (P : Pipe α S X) (d : Trace X) (sig : Signal d) (M : Panel (Option X) Y Q O)
    {init : ℕ → Word Q} (q : Frames series init) {out : ℕ → Word O} (k : ℕ)
    (ok : ∀ b t, t ∈ series b → M.Runs (Taps.showRow P d (planRow a t e p)) (init t)
      (k*(b+1)) (out t)) : Printable fun b => (series b).flatMap out := by
  refine Panel.execute P d M sig (h.loadable a m pr).flat q.flat k ?_
  intro b
  rw [series,packed a m h.forward depth]
  unfold Taps.showRow
  simpa only [Taps.showRow,List.map_flatMap,series] using Panel.Runs.many (series b) (ok b)

end Edges
end CellularAutomata.Advice.Unary
