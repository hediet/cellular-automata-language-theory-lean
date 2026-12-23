import CellularAutomata.proofs.uniform_local.packing.line

/-!
# Compiling a branching layout

There is one track for each simultaneously open branch. A branch
copies its parent's stream on entry and can leave its own track dirty.
Read sites are self-copies. The sequence of their logical inputs is
preserved, including repetitions.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

inductive Script (α : Type)
  | write (w : Word α)
  | probe
  | seq (u v : Script α)
  | branch (u : Script α)

namespace Script

variable {α β I : Type}

def depth : Script α → ℕ
  | .write _ | .probe => 0
  | .seq u v => max u.depth v.depth
  | .branch u => u.depth+1

def size : Script α → ℕ
  | .write w => w.length
  | .probe => 1
  | .seq u v => u.size+v.size
  | .branch u => u.size+1

def visit : Script α → Word α → Word α × List (Word α)
  | .write w,x => (x ++ w,[])
  | .probe,x => (x,[x])
  | .seq u v,x =>
    let a := u.visit x
    let b := v.visit a.1
    (b.1,a.2 ++ b.2)
  | .branch u,x => (x,(u.visit x).2)

def each (l : List β) (f : β → Script α) :=
  l.foldr (fun i q => seq (branch (f i)) q) (write [])

theorem visit_each (l : List β) (f : β → Script α) (x : Word α) :
    (each l f).visit x = (x,l.flatMap (fun i => ((f i).visit x).2)) := by
  induction l <;> simp_all [each,visit]

theorem size_each (l : List β) (f : β → Script α) :
    (each l f).size = (l.map (fun i => (f i).size+1)).sum := by
  induction l <;> simp_all [each,size]

theorem depth_each {l : List β} {f : β → Script α} {d : ℕ}
    (le : ∀ x ∈ l, (f x).depth ≤ d) : (each l f).depth ≤ d+1 := by
  induction l with
  | nil => simp [each,depth]
  | cons x l ih =>
    change (seq (branch (f x)) (each l f)).depth ≤ _
    exact max_le (Nat.succ_le_succ (le x (by simp))) (ih fun i hi => le i (by simp [hi]))

private def reg (m i : ℕ) : Fin (m+1) := ⟨min m i,by omega⟩

def code (m : ℕ) : Script α → ℕ → Word (Pipe.Op α (Fin (m+1)))
  | .write w,i => w.map (Pipe.Op.add (reg m i))
  | .probe,i => [.copy (reg m i) (reg m i)]
  | .seq u v,i => code m u i ++ code m v i
  | .branch u,i => .copy (reg m i) (reg m (i+1)) :: code m u (i+1)

@[simp] theorem code_size (m : ℕ) (p : Script α) (i : ℕ) :
    (code m p i).length = p.size := by
  induction p generalizing i <;> simp_all [code,size]

variable [DecidableEq I]

def log : Word (Pipe.Op α I) → (I → Word α) → List (Word α)
  | [],_ => []
  | a :: l,u =>
    let rest := log l (Pipe.Op.act u a)
    match a with
    | .copy i j => if i = j then u i :: rest else rest
    | .add _ _ => rest

theorem log_append (l r : Word (Pipe.Op α I)) (u : I → Word α) :
    log (l ++ r) u = log l u ++ log r (l.foldl Pipe.Op.act u) := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | add i x => simp [log,ih]
    | copy i j => by_cases e : i = j <;> simp [log,ih,e]

theorem chain (i : I) (w : Word α) (u : I → Word α) :
    let l := w.map (Pipe.Op.add i)
    l.foldl Pipe.Op.act u = Function.update u i (u i ++ w) ∧ log l u = [] := by
  induction w generalizing u with
  | nil => simp [log]
  | cons a w ih =>
    obtain ⟨done,off⟩ := ih (Pipe.Op.act u (.add i a))
    simp only [List.map_cons,List.foldl_cons,log,done,off]
    simp [Pipe.Op.act]

private theorem compiled (m : ℕ) (p : Script α) (i : ℕ) (fits : i+p.depth ≤ m)
    (u : Fin (m+1) → Word α) :
    let l := code m p i
    let v := l.foldl Pipe.Op.act u
    let out := p.visit (u (reg m i))
    (∀ j, j < i → v (reg m j) = u (reg m j)) ∧
    v (reg m i) = out.1 ∧ log l u = out.2 := by
  have lower (j k : ℕ) (lt : j < k) (le : k ≤ m) : reg m j ≠ reg m k := by
    intro eq
    have val := congrArg Fin.val eq
    simp only [reg] at val
    omega
  induction p generalizing i u with
  | write w =>
    obtain ⟨run,off⟩ := chain (reg m i) w u
    simp only [code,visit,run,off,Function.update_self,and_self,and_true]
    exact fun j lt => Function.update_of_ne (lower j i lt (by omega)) ..
  | probe =>
    simp [code,visit,log,Pipe.Op.act]
  | seq a b ha hb =>
    simp only [depth] at fits
    let v := (code m a i).foldl Pipe.Op.act u
    obtain ⟨la,ra,oa⟩ := ha i (by omega) u
    obtain ⟨lb,rb,ob⟩ := hb i (by omega) v
    change v (reg m i) = _ at ra
    simp only [code,visit,List.foldl_append,log_append,oa]
    refine ⟨fun j lt => (lb _ lt).trans (la _ lt),?_,?_⟩
    · rw [← ra]; exact rb
    · rw [← ra]; exact congrArg (_ ++ ·) ob
  | branch a ih =>
    simp only [depth] at fits
    have ne := lower i (i+1) (by omega) (by omega)
    let v := Function.update u (reg m (i+1)) (u (reg m i))
    obtain ⟨l,_,out⟩ := ih (i+1) (by omega) v
    have keep (j : ℕ) (le : j ≤ i) :
        (code m a (i+1)).foldl Pipe.Op.act v (reg m j) = u (reg m j) :=
      (l _ (by omega)).trans (Function.update_of_ne (lower _ _ (by omega) (by omega)) ..)
    simp only [code,visit,List.foldl_cons,log,ite_eq_right ne,Pipe.Op.act]
    refine ⟨fun j lt => keep j lt.le,keep i le_rfl,?_⟩
    simpa only [v,Function.update_self] using out

theorem deploy (p : Script α) {m : ℕ} (fits : p.depth ≤ m) :
    log (code m p 0) (fun _ => []) = (p.visit []).2 :=
  (compiled m p 0 (by omega) (fun _ => [])).2.2

theorem resume (p : Script α) {m : ℕ} (fits : p.depth ≤ m) (u : Fin (m+1) → Word α) :
    log (code m p 0) u = (p.visit (u 0)).2 := by
  have first : reg m 0 = 0 := Fin.ext (Nat.min_zero _)
  simpa only [first] using (compiled m p 0 (by omega) u).2.2

end Script
end CellularAutomata.UniformLocal.Pace.Packing
