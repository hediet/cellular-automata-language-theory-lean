import CellularAutomata.defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Function.Iterate

/-!
# Finite programs on unary counters

A step can test zeros and assign copies, successors and predecessors in
parallel. This instruction set has a local implementation on one-hot tracks.
No clock bound is built into the model.
-/

namespace CellularAutomata.Fuel

abbrev Row (I : Type) := I → ℕ

inductive Op (I : Type)
  | zero
  | copy (i : I)
  | inc (i : I)
  | dec (i : I)

variable {I J K : Type}

def Op.eval (x : Row I) : Op I → ℕ
  | .zero => 0
  | .copy i => x i
  | .inc i => x i + 1
  | .dec i => x i - 1

def Op.map (f : I → J) : Op I → Op J
  | .zero => .zero
  | .copy i => .copy (f i)
  | .inc i => .inc (f i)
  | .dec i => .dec (f i)

@[simp] theorem Op.eval_map (f : I → J) (x : Row J) (a : Op I) :
    (a.map f).eval x = a.eval (x ∘ f) := by cases a <;> rfl

structure Net (I J : Type) where
  R : Type
  [finite : Fintype R]
  [dec : DecidableEq R]
  Q : Type
  [control : Alphabet Q]
  load : R → Option I
  start : Q
  done : Q → Bool
  step : Q → (R → Bool) → Q × (R → Op R)
  out : J → R

attribute [instance] Net.finite Net.dec Net.control

def zeros (x : Row I) (i : I) := decide (x i = 0)

namespace Net

variable (P : Net I J)

abbrev Cfg := P.Q × Row P.R

def initial (x : Row I) : P.Cfg :=
  (P.start, fun r => ((P.load r).map x).getD 0)

def command (s : P.Q) (z : P.R → Bool) :=
  if P.done s then (s,Op.copy) else P.step s z

def next (s : P.Cfg) : P.Cfg :=
  let c := P.command s.1 (zeros s.2)
  (c.1, fun i => (c.2 i).eval s.2)

theorem fixed (s : P.Cfg) (h : P.done s.1) : P.next s = s := by
  simp [next,command,h,Op.eval]

def Reaches (s t : P.Cfg) : Prop := ∃ k : ℕ, P.next^[k] s = t

def Runs (x : Row I) (y : Row J) : Prop :=
  ∃ t, P.Reaches (P.initial x) t ∧ P.done t.1 ∧ t.2 ∘ P.out = y

variable {P}

theorem Reaches.trans {s t u : P.Cfg} (a : P.Reaches s t) (b : P.Reaches t u) :
    P.Reaches s u := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨j+i,Function.iterate_add_apply ..⟩

theorem Reaches.one {s t : P.Cfg} (h : P.next s = t) : P.Reaches s t := ⟨1,h⟩

theorem Reaches.map {A B : Type} (M : Net A B) (f : P.Cfg → M.Cfg)
    (step : ∀ s, P.done s.1 = false → M.next (f s) = f (P.next s))
    {s t : P.Cfg} (h : P.Reaches s t) : M.Reaches (f s) (f t) := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases e : P.done (P.next^[k] s).1 with
    | true => rw [P.fixed _ e]; exact ih
    | false => exact ih.trans (.one (step _ e))

variable (P) (M : Net J K)

def seq : Net I K where
  R := P.R ⊕ M.R
  Q := P.Q ⊕ M.Q
  load := Sum.elim P.load (fun _ => none)
  start := .inl P.start
  done := Sum.elim (fun _ => false) M.done
  step s z := match s with
    | .inl p =>
      if P.done p then
        (.inr M.start, Sum.elim (fun _ => .zero) fun r =>
          ((M.load r).map fun i => Op.copy (.inl (P.out i))).getD .zero)
      else
        let a := P.step p (z ∘ Sum.inl)
        (.inl a.1, Sum.elim (fun r => (a.2 r).map Sum.inl) (fun _ => .zero))
    | .inr m =>
      let a := M.step m (z ∘ Sum.inr)
      (.inr a.1, Sum.elim (fun _ => .zero) (fun r => (a.2 r).map Sum.inr))
  out j := .inr (M.out j)

theorem seq_runs {x y z} (hp : P.Runs x y) (hm : M.Runs y z) : (P.seq M).Runs x z := by
  let L : P.Cfg → (P.seq M).Cfg := fun s => (.inl s.1,Sum.elim s.2 (fun _ => 0))
  let R : M.Cfg → (P.seq M).Cfg := fun s => (.inr s.1,Sum.elim (fun _ => 0) s.2)
  have init : (P.seq M).initial x = L (P.initial x) := by
    refine Prod.ext rfl ?_
    funext i; cases i <;> rfl
  obtain ⟨u,pu,du,rfl⟩ := hp
  obtain ⟨v,mv,dv,rfl⟩ := hm
  refine ⟨R v,?_,dv,rfl⟩
  rw [init]
  apply (pu.map (P.seq M) L ?_).trans
  · apply Reaches.trans _ (mv.map (P.seq M) R ?_)
    · apply Reaches.one
      simp only [L,R,seq,next,command,Sum.elim_inl,Bool.false_eq_true,ite_false,du,ite_true]
      refine Prod.ext rfl ?_
      funext i
      cases i with
      | inl => rfl
      | inr r => simp [initial]; cases M.load r <;> rfl
    · intro s h
      simp only [R,seq,next,command,Sum.elim_inr,h,Bool.false_eq_true,ite_false]
      refine Prod.ext rfl ?_
      funext i; cases i <;> simp <;> rfl
  · intro s h
    simp only [L,seq,next,command,Sum.elim_inl,h,Bool.false_eq_true,ite_false]
    refine Prod.ext rfl ?_
    funext i; cases i <;> simp <;> rfl

section Parallel

variable [Fintype J] [DecidableEq J] (A : J → Net I Unit)

def parallel : Net I J where
  R := Σ j, (A j).R
  Q := ∀ j, (A j).Q
  load i := (A i.1).load i.2
  start j := (A j).start
  done s := decide (∀ j, (A j).done (s j) = true)
  step s z :=
    let a := fun j => (A j).command (s j) (fun i => z ⟨j,i⟩)
    (fun j => (a j).1, fun i => ((a i.1).2 i.2).map (Sigma.mk i.1))
  out j := ⟨j,(A j).out ()⟩

private def part (s : (parallel A).Cfg) (j : J) : (A j).Cfg :=
  (s.1 j, fun i => s.2 ⟨j,i⟩)

private theorem part_next (s : (parallel A).Cfg) (j : J) :
    part A ((parallel A).next s) j = (A j).next (part A s j) := by
  by_cases h : ∀ i, (A i).done (s.1 i) = true
  · rw [fixed _ _ (by simpa [parallel] using h), fixed _ _ (h j)]
  simp only [part,next,command,parallel,decide_eq_true_eq,ite_eq_right h]
  refine Prod.ext rfl ?_
  funext i
  simp only [Op.eval_map]
  rfl

theorem parallel_runs (x : Row I) (y : Row J) (h : ∀ j, (A j).Runs x (fun _ => y j)) :
    (parallel A).Runs x y := by
  have each (j : J) : ∃ k, ∀ n ≥ k,
      let s := (A j).next^[n] ((A j).initial x)
      (A j).done s.1 ∧ s.2 ((A j).out ()) = y j := by
    obtain ⟨s,⟨k,hs⟩,d,o⟩ := h j
    refine ⟨k,fun n hn => ?_⟩
    rw [← Nat.sub_add_cancel hn,Function.iterate_add_apply,hs,
      Function.iterate_fixed ((A j).fixed s d)]
    exact ⟨d,congrFun o ()⟩
  choose k hk using each
  have sim (j : J) (n : ℕ) : part A ((parallel A).next^[n] ((parallel A).initial x)) j =
      (A j).next^[n] ((A j).initial x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',part_next,ih,Function.iterate_succ_apply']
  let N := Finset.univ.sup k
  have done (j : J) := hk j N (Finset.le_sup (Finset.mem_univ j))
  simp only [← sim] at done
  exact ⟨_,⟨N,rfl⟩,decide_eq_true (fun j => (done j).1),funext (fun j => (done j).2)⟩

end Parallel
end Net

def Computes (f : Row I → Row J) : Prop :=
  ∃ P : Net I J, ∀ x, P.Runs x (f x)

theorem Computes.seq {f : Row I → Row J} {g : Row J → Row K}
    (a : Computes f) (b : Computes g) : Computes (fun x => g (f x)) := by
  obtain ⟨P,hp⟩ := a
  obtain ⟨M,hm⟩ := b
  exact ⟨P.seq M,fun x => P.seq_runs M (hp x) (hm _)⟩

theorem Computes.parallel [Fintype J] [DecidableEq J] {f : Row I → Row J}
    (h : ∀ j, Computes (fun x _ => f x j : Row I → Row Unit)) : Computes f := by
  unfold Computes at h
  choose A ha using h
  exact ⟨Net.parallel A,fun x => Net.parallel_runs A x (f x) (fun j => ha j x)⟩

theorem Computes.atom [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : J → Op I) : Computes (fun x j => (a j).eval x) := by
  let P : Net I J := {
    R := I ⊕ J, Q := Bool
    load := Sum.elim some (fun _ => none)
    start := false, done := id
    step := fun _ _ => (true,Sum.elim (fun _ => .zero) (fun j => (a j).map Sum.inl))
    out := Sum.inr }
  refine ⟨P,fun x => ⟨_,⟨1,rfl⟩,rfl,?_⟩⟩
  funext j
  change ((a j).map Sum.inl).eval (P.initial x).2 = _
  rw [Op.eval_map]
  rfl

end CellularAutomata.Fuel
