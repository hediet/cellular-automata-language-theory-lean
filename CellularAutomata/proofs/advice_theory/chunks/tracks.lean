import CellularAutomata.proofs.advice_theory.chunks.ledger
import CellularAutomata.proofs.advice_theory.chunks.endpoints

/-!
# Shared endpoint queries in deadline order

Keep the unary trunks on the left summand. At each deadline copy
one of them to register zero on the right. A compiled script there
can reuse all its scratch registers, even if its predecessor used
a different trunk.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {A B I X : Type} [Alphabet A] [Alphabet B] [Alphabet I]

theorem Items.repeat {J : ℕ → List X} {u : X → A} {d : X → ℕ}
    (h : Items J u) (count : Meter J d) : Frames J fun x => List.replicate (d x) (u x) := by
  refine (h.frame.copies count (by simpa using count.fits)).congr fun x => ?_
  induction d x with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,ih,List.singleton_append,
      List.replicate_succ]

def Printed (J : ℕ → List X) (s : X → Script A) :=
  ∀ m i : ℕ, Frames J fun x => Script.code m (s x) i

namespace Printed

variable {J : ℕ → List X} {p q : X → Script A}

omit [Alphabet A] in
theorem write {w : X → Word A} (h : Frames J w) : Printed J (fun x => .write (w x)) :=
  fun _ _ => h.map _

theorem seq (a : Printed J p) (b : Printed J q) : Printed J (fun x => .seq (p x) (q x)) :=
  fun m i => (a m i).append (b m i)

theorem probe {w : X → Word A} (h : Frames J w) : Printed J (fun _ => .probe (α := A)) :=
  fun m i => h.const (Script.code m .probe i)

theorem branch (a : Printed J p) : Printed J fun x => .branch (p x) := by
  intro m i
  have body := a m (i+1)
  exact (body.const (Script.code m (.branch (.write [])) i)).append body

end Printed

namespace Edges

open Script

variable {β : Type} (e : Edges I β)

private def scratch {R : Type} : Pipe.Op A R → Pipe.Op A (I ⊕ R)
  | .copy a b => .copy (.inr a) (.inr b)
  | .add a x => .add (.inr a) x

omit [Alphabet A] in
private theorem run_scratch {R : Type} [DecidableEq R] (ops : Word (Pipe.Op A R))
    (u : I ⊕ R → Word A) :
    let w := ops.map scratch
    (∀ i, w.foldl Pipe.Op.act u (.inl i) = u (.inl i)) ∧
      log w u = log ops (u ∘ Sum.inr) := by
  induction ops generalizing u with
  | nil => exact ⟨fun _ => rfl,rfl⟩
  | cons a l ih =>
    have eq : Pipe.Op.act u (scratch a) ∘ Sum.inr = Pipe.Op.act (u ∘ Sum.inr) a := by
      funext i
      cases a <;> simp [Function.comp_def,Pipe.Op.act,scratch,Function.update_apply]
    obtain ⟨off,done⟩ := ih (Pipe.Op.act u (scratch a))
    rw [eq] at done
    constructor
    · intro i
      rw [List.map_cons,List.foldl_cons,off]
      cases a <;> simp [scratch,Pipe.Op.act]
    cases a <;> simp only [List.map_cons,scratch,log,Sum.inr.injEq,Function.comp_apply] at done ⊢ <;>
      rw [done]

variable (a : A) (m : ℕ) (p : ℕ → Script A)

def bundle (t : ℕ) : Word (Pipe.Op A (I ⊕ Fin (m+1))) :=
  let i := e.parent (t+1)
  (List.replicate (e.advanceBy (t+1)) a).map (Pipe.Op.add (.inl i)) ++
    .copy (.inl i) (.inr 0) :: (code m (p t) 0).map scratch

def queries (t : ℕ) :=
  ((p t).visit (List.replicate (e.stem (t+1)).length a)).2

variable {e p}

theorem Ledger.loadable (h : e.Ledger) (pr : Printed series p) : Frames series (e.bundle a m p) := by
  have first := (h.parent.repeat h.offsets).map
    fun i => Pipe.Op.add (.inl i : I ⊕ Fin (m+1)) a
  have fork := (h.parent.map fun i => Pipe.Op.copy (α := A) (.inl i : I ⊕ Fin (m+1)) (.inr 0)).frame
  refine (first.append (fork.append ((pr m 0).map scratch))).congr fun t => ?_
  simp [bundle]

omit [Alphabet A] in
theorem loaded (ord : e.Forward) (depth : ∀ t, (p t).depth ≤ m) (N : ℕ) :
    let w := (List.range N).flatMap (e.bundle a m p)
    (∀ i, Pipe.tapes w (.inl i) = List.replicate (e.front N i) a) ∧
      log w (fun _ => []) = (List.range N).flatMap (e.queries a p) := by
  induction N with
  | zero => exact ⟨fun _ => rfl,rfl⟩
  | succ t ih =>
    let b := (List.range t).flatMap (e.bundle a m p)
    let u := Pipe.tapes b
    let i := e.parent (t+1)
    let pre := List.replicate (e.advanceBy (t+1)) a
    let move := pre.map (Pipe.Op.add (.inl i : I ⊕ Fin (m+1)))
    let v := Function.update u (.inl i) (u (.inl i) ++ pre)
    let z := Pipe.Op.act v (.copy (.inl i) (.inr 0))
    have state (j) : v (.inl j) = List.replicate (e.front (t+1) j) a := by
      by_cases eq : i = j
      · subst j
        rw [front,ite_eq_left (rfl : i = i)]
        simp only [v,Function.update_self,u,b,ih.1,pre,← List.replicate_add,i,arrive ord]
      rw [front,ite_eq_right eq]
      exact (Function.update_of_ne (show (Sum.inl j : I ⊕ Fin (m+1)) ≠ .inl i by
        simp [Ne.symm eq]) _ _).trans (ih.1 j)
    obtain ⟨keep,out⟩ := run_scratch (code m (p t) 0) z
    have seed : (z ∘ Sum.inr) 0 = List.replicate (e.stem (t+1)).length a := by
      simp [z,Pipe.Op.act,state,front,i]
    rw [resume _ (depth t),seed] at out
    obtain ⟨go,silent⟩ := chain (.inl i) pre u
    change move.foldl Pipe.Op.act u = v at go
    change log move u = [] at silent
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    change (∀ j, Pipe.tapes (b ++ (move ++ .copy (.inl i) (.inr 0) ::
      (code m (p t) 0).map scratch)) (.inl j) = _) ∧ _
    constructor
    · intro j
      rw [Pipe.tapes,List.foldl_append,List.foldl_append]
      change (.copy (.inl i) (.inr 0) :: (code m (p t) 0).map scratch).foldl
        Pipe.Op.act (move.foldl Pipe.Op.act u) (.inl j) = _
      rw [go,List.foldl_cons,keep]
      simpa [z,Pipe.Op.act] using state j
    rw [log_append,ih.2]
    change _ ++ log (move ++ .copy (.inl i) (.inr 0) :: (code m (p t) 0).map scratch) u = _
    rw [log_append,silent,go,List.nil_append,log,ite_eq_right (by simp),out]
    rfl

theorem Ledger.probe (h : e.Ledger) (pr : Printed series p) (depth : ∀ t, (p t).depth ≤ m)
    (C : CArtTransducer A B) :
    Printable fun b => (series b).flatMap fun t => (e.queries a p t).map (Endpoints.answer C) := by
  refine (Endpoints.execute C (h.loadable a m pr).flat).congr fun b => ?_
  rw [series,(loaded a m h.forward depth (4*b-1)).2,List.map_flatMap]

end Edges
end CellularAutomata.Advice.Unary
