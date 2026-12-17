import CellularAutomata.proofs.advice_theory.fuel.counters

namespace CellularAutomata.Fuel

variable {I J : Type}

namespace Net

theorem Runs.unique {P : Net I J} {x y z} (hy : P.Runs x y) (hz : P.Runs x z) : y = z := by
  obtain ⟨a,⟨k,ha⟩,da,rfl⟩ := hy
  obtain ⟨b,⟨m,hb⟩,db,rfl⟩ := hz
  have eq : a = b := calc
    a = P.next^[m+k] (P.initial x) := by
      rw [Function.iterate_add_apply,ha,Function.iterate_fixed (P.fixed _ da)]
    _ = b := by rw [Nat.add_comm,Function.iterate_add_apply,hb,Function.iterate_fixed (P.fixed _ db)]
  rw [eq]

variable [Fintype I] [DecidableEq I] (P : Net I I) (go : (I → Bool) → Bool)

/-- Keep the loop variables on the left while running a fresh copy of the
body on the right. Only a completed iteration updates the variables. -/
def loop : Net I I where
  R := I ⊕ P.R
  Q := Bool ⊕ P.Q
  load := Sum.elim some (fun _ => none)
  start := .inl false
  done := Sum.elim id (fun _ => false)
  step s z := match s with
    | .inl _ =>
      if go (z ∘ Sum.inl) then
        (.inr P.start,Sum.elim (fun i => .copy (.inl i)) fun r =>
          ((P.load r).map fun i => Op.copy (.inl i)).getD .zero)
      else (.inl true,Op.copy)
    | .inr q =>
      if P.done q then
        (.inl false,Sum.elim (fun i => .copy (.inr (P.out i))) (fun _ => .zero))
      else
        let a := P.step q (z ∘ Sum.inr)
        (.inr a.1,Sum.elim (fun i => .copy (.inl i)) (fun r => (a.2 r).map Sum.inr))
  out := Sum.inl

private def body (x : Row I) (s : P.Cfg) : (P.loop go).Cfg :=
  (.inr s.1,Sum.elim x s.2)

private theorem enter (x : Row I) (h : go (zeros x)) :
    (P.loop go).next ((P.loop go).initial x) = P.body go x (P.initial x) := by
  change go (zeros ((P.loop go).initial x).2 ∘ Sum.inl) = true at h
  simp only [loop,initial] at h
  simp only [next,command,body,loop,initial,Sum.elim_inl,id_eq,Bool.false_eq_true,ite_false,h,ite_true]
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | inl => rfl
  | inr r => simp; cases P.load r <;> rfl

private theorem cycle_body {x y : Row I} (run : P.Runs x y) :
    (P.loop go).Reaches (P.body go x (P.initial x)) ((P.loop go).initial y) := by
  obtain ⟨s,reach,d,rfl⟩ := run
  apply (reach.map (P.loop go) (P.body go x) ?_).trans
  · apply Reaches.one
    simp only [next,command,body,loop,Sum.elim_inr,d,ite_true,Bool.false_eq_true,ite_false]
    refine Prod.ext rfl ?_
    funext i; cases i <;> rfl
  · intro t h
    simp only [next,command,body,loop,Sum.elim_inr,h,Bool.false_eq_true,ite_false]
    refine Prod.ext rfl ?_
    funext i; cases i <;> simp <;> rfl

private theorem leave (x : Row I) (h : go (zeros x) = false) : (P.loop go).Runs x x := by
  change go (zeros ((P.loop go).initial x).2 ∘ Sum.inl) = false at h
  simp only [loop,initial] at h
  refine ⟨_,⟨1,rfl⟩,?_,?_⟩ <;>
    simp only [Function.iterate_one,loop,next,command,initial,Sum.elim_inl,id_eq,h,
      Bool.false_eq_true,ite_false]
  rfl

/-- The test occurs before each iteration. Totality of the body suffices
for an iff, even if the loop as a whole does not terminate. -/
theorem loop_runs {f : Row I → Row I} (total : ∀ x, P.Runs x (f x)) (x y : Row I) :
    (P.loop go).Runs x y ↔ ∃ n : ℕ, (∀ i < n, go (zeros (f^[i] x))) ∧
      go (zeros (f^[n] x)) = false ∧ f^[n] x = y := by
  let L := P.loop go
  have progress (n : ℕ) (h : ∀ i < n, go (zeros (f^[i] x))) :
      ∃ m ≥ n, L.next^[m] (L.initial x) = L.initial (f^[n] x) := by
    induction n with
    | zero => exact ⟨0,le_rfl,rfl⟩
    | succ n ih =>
      obtain ⟨m,hm,eq⟩ := ih fun i hi => h i (by omega)
      obtain ⟨k,hk⟩ := P.cycle_body go (total (f^[n] x))
      refine ⟨k+(m+1),by omega,?_⟩
      rw [Function.iterate_add_apply,Function.iterate_succ_apply',eq,
        P.enter go _ (h n (by omega)),hk,Function.iterate_succ_apply']
  have stop (n : ℕ) (h : ∀ i < n, go (zeros (f^[i] x))) (e : go (zeros (f^[n] x)) = false) :
      L.Runs x (f^[n] x) := by
    obtain ⟨m,_,hm⟩ := progress n h
    obtain ⟨s,r,d,o⟩ := P.leave go _ e
    exact ⟨s,Reaches.trans ⟨m,hm⟩ r,d,o⟩
  constructor
  · intro run
    classical
    have exists_stop : ∃ n, go (zeros (f^[n] x)) = false := by
      by_contra! forever
      obtain ⟨s,⟨k,hk⟩,d,_⟩ := run
      obtain ⟨m,hm,eq⟩ := progress k fun i _ => Bool.eq_true_of_not_eq_false (forever i)
      rw [← Nat.sub_add_cancel hm,Function.iterate_add_apply,hk,
        Function.iterate_fixed (L.fixed _ d)] at eq
      rw [eq] at d
      contradiction
    have h : ∀ i < Nat.find exists_stop, go (zeros (f^[i] x)) :=
      fun i hi => Bool.eq_true_of_not_eq_false (Nat.find_min exists_stop hi)
    exact ⟨_,h,Nat.find_spec exists_stop,(stop _ h (Nat.find_spec exists_stop)).unique run⟩
  · rintro ⟨n,h,e,rfl⟩
    exact stop n h e

end Net

theorem Computes.loop [Fintype I] [DecidableEq I] {f : Row I → Row I} {g : Row I → Row I}
    (hf : Computes f) (go : (I → Bool) → Bool)
    (h : ∀ x, ∃ n : ℕ, (∀ i < n, go (zeros (f^[i] x))) ∧
      go (zeros (f^[n] x)) = false ∧ f^[n] x = g x) : Computes g := by
  obtain ⟨P,hp⟩ := hf
  exact ⟨P.loop go,fun x => (P.loop_runs go hp x _).mpr (h x)⟩

end CellularAutomata.Fuel
