import CellularAutomata.proofs.advice_theory.chunks.agenda

/-!
# Maintaining the lengths of archived words without storing their letters

Age means current time minus length. Copying adds one to the old age.
Saving assigns exactly the number of letters omitted from the suffix.
-/

namespace CellularAutomata.Advice.Unary

variable {Q B : Type}

structure Clock (v : ℕ → ℕ → Q) : Prop where
  start : Built (fun _ => v 0)
  tick : Local v (fun n => v (n+1))

namespace Clock

open CellAutomaton

theorem unary (C : CArtTransducer Unit B) :
    ∃ (Q : Type) (_ : Alphabet Q) (v : ℕ → ℕ → Q), Clock v ∧
      Local v (fun n _ => C.trace ray n) := by
  let v (n p : ℕ) := (C.nextt ⦋ray⦌ n p,C.nextt ⦋ray⦌ n (-(p : ℤ)-1))
  have input := From.input (fun _ => 0) v
  refine ⟨_,inferInstance,v,⟨?_,?_⟩,?_⟩
  · refine (From.const (C.embed (some ()),C.embed none)).congr ?_
    intro b p
    simp only [v,nextt_zero,embed_config_apply,ray,ite_eq_right (by omega : ¬(p : ℤ) < 0),
      ite_eq_left (by omega : -(p : ℤ)-1 < 0)]
  · refine (input.gate (fun _ l c r =>
      (C.δ (l.elim c.2 Prod.fst) c.1 r.1,C.δ r.2 c.2 (l.elim c.1 Prod.snd)))).congr ?_
    intro n p
    cases p with
    | zero => simp [v,line,next]
    | succ p =>
      simp [v,line,next]
      ring_nf
      trivial
  exact input.root.map (fun c => C.project c.1)

theorem observe {u : ℕ → B}
    (C : CArtTransducer Unit B) (ok : ∀ w : Word Unit, C.trace w (w.length-1) = u w.length) :
    ∃ (Q : Type) (_ : Alphabet Q) (v : ℕ → ℕ → Q), Clock v ∧
      Local v (fun n _ => u (n+1)) := by
  obtain ⟨Q,inst,v,h,obs⟩ := unary C
  refine ⟨Q,inst,v,h,obs.congr ?_⟩
  intro n _
  have h := ok (List.replicate (n+1) ())
  rw [List.length_replicate,Nat.add_sub_cancel,on_ray _ _ _ (by simp)] at h
  exact h

end Clock

namespace Edges

variable {I β : Type} (e : Edges I β)

def age (t : ℕ) (i : I) := t-(e.archive t i).length

def omission (n : ℕ) (i : I) := (e.bill n).2 (some i)

variable {e} (ok : e.Valid)
include ok

private theorem short (t : ℕ) (i : I) : (e.archive t i).length ≤ t := by
  induction t generalizing i with
  | zero => simp [archive]
  | succ t ih =>
    have due := ok.length (t+1) (by omega)
    rw [answer,stem,Nat.add_sub_cancel,List.length_append] at due
    rw [archive]
    cases e.save (t+1) i with
    | inl j => exact (ih j).trans (Nat.le_succ t)
    | inr l => rw [List.length_append,List.length_take]; omega

theorem demand (t : ℕ) : (e.bill (t+1)).1 = e.age t (e.header (t+1)).1 + 1 := by
  have due := ok.length (t+1) (by omega)
  rw [answer,stem,Nat.add_sub_cancel,List.length_append] at due
  have := short ok t (e.parent (t+1))
  simp only [age,header,bill,debt]
  omega

private theorem age_next (t : ℕ) (i : I) :
    e.age (t+1) i = ((e.header (t+1)).2 i).elim (e.omission (t+1) i) (fun j => e.age t j+1) := by
  simp only [header,age,omission,bill,debt,limit,archive]
  cases h : e.save (t+1) i with
  | inl j =>
    have := short ok t j
    simp only [Sum.elim_inl,Option.elim_some]
    omega
  | inr l =>
    have due := ok.length (t+1) (by omega)
    rw [answer,stem,Nat.add_sub_cancel,List.length_append] at due
    have := (ok.proper _ (Nat.succ_pos t) i l h).2
    simp only [Sum.elim_inr,Option.elim_none,id_eq,List.length_append,List.length_take]
    omega

theorem watch [Alphabet I] [Alphabet Q] {v : ℕ → ℕ → Q} (clk : Clock v)
    (headers : Local v (fun t _ => e.header (t+1)))
    (skip : ∀ i, Local v (fun t => Unary.segment (e.omission (t+1) i))) :
    ∃ (S : Type) (_ : Alphabet S) (obs : ℕ → ℕ → S), Agenda e obs := by
  let u (t p : ℕ) (i : I) := Unary.segment (e.age t i) p
  let obs (t p : ℕ) := (v t p,u t p)
  have input := From.input (fun _ => 0) obs
  have first : Local obs v := input.map Prod.fst
  have ages (i : I) : Local obs (fun t => Unary.segment (e.age t i)) :=
    input.map fun c => c.2 i
  have seen := Local.trans first headers
  have miss (i) := Local.trans first (skip i)
  have up : Local obs (fun t p i => Unary.segment (e.age t i+1) p) :=
    From.pi fun i => (ages i).increase 1
  refine ⟨_,inferInstance,obs,?_,?_,seen,?_⟩
  · refine clk.start.pair (From.pi fun i => (Built.fixed 0).congr ?_)
    intro b p
    simp [u,age]
  · refine (Local.trans first clk.tick).pair (From.pi fun i => ?_)
    refine (seen.combine ((miss i).pair up) (fun h a => (h.2 i).elim a.1 a.2)).congr ?_
    intro t p
    change _ = Unary.segment (e.age (t+1) i) p
    rw [age_next ok]
    cases (e.header (t+1)).2 i <;> rfl
  · have len : Local obs (fun t => Unary.segment (e.bill (t+1)).1) := by
      refine (seen.combine up (fun h a => a h.1)).congr ?_
      intro t p
      rw [demand ok]
    refine len.pair (From.pi fun i => ?_)
    cases i with
    | some i => exact miss i
    | none =>
      exact (From.const false).congr fun t p => by simp [bill,debt,limit,Unary.segment]

end Edges
end CellularAutomata.Advice.Unary
