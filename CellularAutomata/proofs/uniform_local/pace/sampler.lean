import Mathlib.Data.Set.Finite.List
import CellularAutomata.proofs.uniform_local.pace.transport

/-!
# Finite nonadaptive endpoint lists

For each base word most retained tracks put an exact tip in the list.
The list is chosen before any target. Even the *index* of a successful
entry works simultaneously for all target algebras. This does not give a
finite-state test for selecting the index or removing the extra track.
-/

namespace CellularAutomata.UniformLocal.Pace

open CellAutomaton Visibility

variable {α β σ γ : Type}

def endpoint (T : Table (Option σ) (Option γ)) (w : Word σ) :=
  (T.finish (T.run w (w.length-1) 0)).close

theorem endpoint_eval (T : Table (Option σ) (Option γ)) (w : Word σ)
    (C : CArtTransducer γ Bool) :
    C.project ((endpoint T w).eval C) = (T.compile C).trace w (w.length-1) := by
  rw [endpoint,Term.eval_close,Table.interpret_finish,trace_eq_comp,comp_apply,
    ← Table.interpret_run];rfl

namespace Mesh

private def selectSlot (U : Table (Option σ) (Option γ)) (i : U.Slot) :=
  { U with read := fun _ => .leaf (.inr i) }

private theorem selected (U : Table (Option σ) (Option γ)) (i : U.Slot)
    (C : CArtTransducer γ Bool) (w : Word σ) (t : ℕ) (p : ℤ) :
    ((selectSlot U i).compile C).comp w t p =
      C.project (((U.run w t p).2 i).close.eval C) := by
  have same : (selectSlot U i).run w t p = U.run w t p := by
    induction t generalizing p with
    | zero => rfl
    | succ t ih =>
      simp only [Table.run,ih]
      rfl
  rw [comp_apply,← Table.interpret_run,same,Term.eval_close]
  rfl

private def constant (σ : Type) (v : Word γ) : Table (Option σ) (Option γ) where
  Control := Unit
  Slot := Unit
  start _ := ((),fun _ => .leaf (.inl none))
  step _ := ((),fun _ => .leaf (.inl none))
  read _ := (root v).literal

private theorem fixed [Alphabet γ] (w : Word σ) (v : Word γ) :
    endpoint (constant σ v) w = root v := by
  apply Probe.identify
  intro C
  rw [endpoint_eval,trace_eq_comp,comp_apply]
  exact congrArg C.project (Term.plug_literal C _ (root v))

variable [Alphabet α] [Alphabet β] {A : Advice α β}

theorem sampler (uniform : A.IsUniformlyLocallySimulatable) (rate c : ℕ) :
    ∃ (I : Type) (_ : Alphabet I) (F : I → Machine α β), ∀ w : Word α,
      ∃ bad : Finset (Word Bool), bad.card*c < 2^w.length ∧
        ∀ x : Word Bool, x.length = w.length → x ∉ bad →
          ∃ i h, h ≤ w.length-1 ∧ rate*(w.length-1-h) ≤ w.length-1 ∧
            endpoint (F i) (w ⨂ x) = tip h (word A w x) ∧
            (endpoint (F i) (w ⨂ x)).payload = word A w x := by
  classical
  obtain ⟨U,_,mesh⟩ := of_uniform uniform
  obtain ⟨L,pos,scale⟩ := mesh (rate+2)
  obtain ⟨K,N,works⟩ := scale c
  let _ : NeZero L := ⟨by omega⟩
  choose P ok using fun (s : Site L K) (r : Fin L) => read (α := Input α) pos s r
  let Short := {v : Word (Output α β) // v.length ≤ N}
  let _ : Fintype Short := (List.finite_length_le (Output α β) N).fintype
  let _ : Inhabited Short := ⟨⟨[],by simp⟩⟩
  let I := Short ⊕ Site L K × Fin L × U.Slot
  let F : I → Machine α β := Sum.elim (fun v => constant _ v.val)
    (fun e => (P e.1 e.2.1).comp (selectSlot U e.2.2))
  refine ⟨I,inferInstance,F,fun w => ?_⟩
  by_cases long : N ≤ w.length
  · obtain ⟨bad,size,hit⟩ := works w long
    refine ⟨bad,size,fun x len good => ?_⟩
    obtain ⟨s,j,h,upper,close,inside,found⟩ := hit x len good
    let m := (w.length-1)/L
    let r : Fin L := ⟨(w.length-1)%L,Nat.mod_lt _ pos⟩
    let i : I := .inr (s,r,j)
    have eq : endpoint (F i) (w ⨂ x) = tip h (word A w x) := by
      apply Probe.identify
      intro C
      have size : (w ⨂ x).length = w.length := by simp [len]
      have ne : w ⨂ x ≠ [] := List.ne_nil_of_length_pos (by rw [size];omega)
      have endAt : (w ⨂ x).length-1 = L*m+r.val := by rw [size];exact (Nat.div_add_mod ..).symm
      rw [endpoint_eval]
      change (((P s r).comp (selectSlot U j)).compile C).trace (w ⨂ x) _ = _
      rw [← (Table.comp_hom (selectSlot U j) C (P s r)).some.trace_eq,
        ok _ _ _ _ _ ne m endAt,selected]
      exact congrArg (fun t => C.project (Term.eval C t)) found
    rw [Nat.add_mul] at close
    refine ⟨i,h,upper,by omega,eq,?_⟩
    rw [eq,tip_payload _ _ (by rw [length_word A w len];omega)]
  · refine ⟨∅,by simp,fun x len _ => ?_⟩
    let v : Short := ⟨word A w x,by rw [length_word A w len];omega⟩
    refine ⟨.inl v,w.length-1,le_rfl,by simp,?_⟩
    change endpoint (constant _ (word A w x)) _ = _ ∧ (endpoint (constant _ (word A w x)) _).payload = _
    rw [fixed,root,length_word A w len,tip_payload _ _ (by rw [length_word A w len];omega)]
    exact ⟨rfl,rfl⟩

end Mesh
end CellularAutomata.UniformLocal.Pace
