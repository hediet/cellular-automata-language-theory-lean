import CellularAutomata.proofs.advice_theory.chunks.horizon

/-!
# Finite circuits on the planner line

`From` pays for every physical step. `Local` allows a fixed number of
steps, `Built` a linear number starting from the unary segment. The
argument `x` in the specification is not an input to the local rule.
All the cells, including the part past the data, must stabilize.
-/

namespace CellularAutomata.Advice.Unary

abbrev Rule (A B : Type) := A → Option A → A → A → B

variable {X A B C D I : Type}

def line (r : Rule A B) (w : ℕ → A) : ℕ → B
  | 0 => r (w 0) none (w 0) (w 1)
  | p+1 => r (w 0) (some (w p)) (w (p+1)) (w (p+2))

def From (size : X → ℕ) (v : X → ℕ → A) (w : X → ℕ → B) :=
  ∃ (K : ℕ) (Q : Type) (_ : Alphabet Q) (load : A → Q) (step : Rule Q Q) (read : Q → B),
    ∀ x t, K*(size x+1) ≤ t → read ∘ (line step)^[t] (load ∘ v x) = w x

abbrev Local (v : X → ℕ → A) (w : X → ℕ → B) := From (fun _ => 0) v w

def segment (b p : ℕ) := decide (p < b)

abbrev Built (w : ℕ → ℕ → B) := From id segment w

namespace From

variable {s : X → ℕ} {v : X → ℕ → A} {w : X → ℕ → B} {y : X → ℕ → C}

theorem input (s : X → ℕ) (v : X → ℕ → A) [Alphabet A] : From s v v := by
  refine ⟨0,A,inferInstance,id,fun _ _ c _ => c,id,fun x t _ => ?_⟩
  rw [Function.iterate_fixed (show line (fun _ _ c _ => c) (id ∘ v x) = _ from
    show _ = id ∘ v x by funext p; cases p <;> rfl)]
  rfl

theorem const (b : B) : From s v (fun _ _ => b) :=
  ⟨0,Unit,inferInstance,fun _ => (),fun _ _ _ _ => (),fun _ => b,fun _ _ _ => rfl⟩

theorem map (h : From s v w) (f : B → C) : From s v (fun x p => f (w x p)) := by
  obtain ⟨k,Q,_,a,d,r,ok⟩ := h
  refine ⟨k,Q,inferInstance,a,d,f ∘ r,fun x t le => ?_⟩
  exact congrArg (f ∘ ·) (ok x t le)

theorem congr {z : X → ℕ → B} (h : From s v w) (e : ∀ x p, w x p = z x p) : From s v z := by
  rwa [show z = w from (funext fun x => funext (e x)).symm]

theorem pair (h : From s v w) (g : From s v y) :
    From s v (fun x p => (w x p,y x p)) := by
  obtain ⟨k,Q,_,a,d,r,ok⟩ := h
  obtain ⟨l,R,_,b,e,u,good⟩ := g
  let load (z) := (a z,b z)
  let step : Rule (Q × R) (Q × R) := fun root left c right =>
    (d root.1 (left.map Prod.fst) c.1 right.1,e root.2 (left.map Prod.snd) c.2 right.2)
  refine ⟨k+l,Q × R,inferInstance,load,step,fun z => (r z.1,u z.2),fun x t le => ?_⟩
  have sim (n p : ℕ) : (line step)^[n] (load ∘ v x) p =
      ((line d)^[n] (a ∘ v x) p,(line e)^[n] (b ∘ v x) p) := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      cases p <;> simp only [Function.iterate_succ_apply',line,ih,step,Option.map_some,Option.map_none]
  rw [Nat.add_mul] at le
  funext p
  simp only [Function.comp_apply,sim]
  exact Prod.ext (congrFun (ok x t (by omega)) p) (congrFun (good x t (by omega)) p)

theorem combine (h : From s v w) (g : From s v y) (f : B → C → D) :
    From s v (fun x p => f (w x p) (y x p)) :=
  (h.pair g).map (Function.uncurry f)

theorem pi [Fintype I] [Inhabited B] {u : X → ℕ → I → B}
    (h : ∀ i, From s v (fun x p => u x p i)) : From s v u := by
  classical
  have tab (t : Finset I) :
      From s v (fun x p i => if i ∈ t then u x p i else default) := by
    induction t using Finset.induction_on with
    | empty => simpa using (const (s := s) (v := v) (fun _ : I => (default : B)))
    | @insert i t _ ih =>
      refine ((h i).combine ih (fun b f j => if j = i then b else f j)).congr ?_
      intro x p
      funext j
      by_cases eq : j = i <;> simp [eq]
  simpa using tab Finset.univ

theorem gate [Alphabet C] (h : From s v w) (f : Rule B C) :
    From s v (fun x => line f (w x)) := by
  obtain ⟨k,Q,_,a,d,r,ok⟩ := h
  let load (z) := (a z,(default : C))
  let step : Rule (Q × C) (Q × C) := fun root left c right =>
    (d root.1 (left.map Prod.fst) c.1 right.1,
      f (r root.1) (left.map (r ∘ Prod.fst)) (r c.1) (r right.1))
  refine ⟨k+1,Q × C,inferInstance,load,step,Prod.snd,fun x t le => ?_⟩
  have sim (n p : ℕ) : ((line step)^[n] (load ∘ v x) p).1 = (line d)^[n] (a ∘ v x) p := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      cases p <;> simp only [Function.iterate_succ_apply',line,step,Option.map_some,Option.map_none,ih]
  rw [Nat.succ_mul] at le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  dsimp only
  rw [← ok x n (by omega),Function.iterate_succ_apply']
  funext p
  cases p <;> simp only [Function.comp_apply,line,step,Option.map_some,Option.map_none,sim]

theorem root [Alphabet B] (h : From s v w) : From s v (fun x _ => w x 0) :=
  (h.gate fun a _ _ _ => a).congr fun _ p => by cases p <;> rfl

theorem right [Alphabet B] (h : From s v w) : From s v (fun x p => w x (p+1)) :=
  (h.gate fun _ _ _ r => r).congr fun _ p => by cases p <;> rfl

theorem branch {b : X → Bool} {z : X → ℕ → B} (test : From s v (fun x _ => b x))
    (h : From s v w) (g : From s v z) :
    From s v (fun x p => if b x then w x p else z x p) :=
  test.combine (h.pair g) (fun a r => if a then r.1 else r.2)

end From

namespace Built

theorem plannable [Alphabet A] {plan : ℕ → ℕ → A} {out : ℕ → ℕ → Option A}
    (done : Built out)
    (ok : ∀ b, 0 < b → ∀ i, i+1 < 4*b → out b i = some (plan (2*b) (i+1))) :
    Plannable plan := by
  obtain ⟨k,Q,_,a,d,r,h⟩ := done
  let M : Planner Q A := ⟨a,d,fun q => (r q).getD default⟩
  refine ⟨Q,inferInstance,M,k+k,fun b pos i hi => ?_⟩
  have eq (t) : M.run b t = (line d)^[t] (a ∘ segment b) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',← ih]
      funext p; cases p <;> rfl
  have le : k*(id b+1) ≤ (k+k)*b := by
    have := Nat.mul_le_mul_left k pos
    simp only [id,Nat.add_mul,Nat.mul_succ] at *
    omega
  rw [eq]
  exact congrArg (fun z => Option.getD z default) ((congrFun (h b _ le) i).trans (ok b pos i hi))

end Built
end CellularAutomata.Advice.Unary
