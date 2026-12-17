import CellularAutomata.proofs.advice_theory.fuel.loop
import Mathlib.Computability.Primrec.List

/-!
# Compiling primitive recursion

Use Mathlib's vector presentation of primitive recursion, so the compiler
does not need built-in pairing or arithmetic instructions.
-/

namespace CellularAutomata.Fuel.Computes

open List.Vector

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem wire (a : J → I) : Computes (fun x => x ∘ a) :=
  atom (fun j => .copy (a j))

private theorem repeatN {f : Row (Option I) → Row (Option I)} (h : Computes f)
    (dec : ∀ x, f x none = x none - 1) :
    Computes (fun x => f^[x none] x) := by
  apply h.loop (fun z => !(z none))
  intro x
  have counter (n : ℕ) : f^[n] x none = x none - n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',dec,ih]; omega
  refine ⟨x none,?_,?_,rfl⟩
  · intro i hi
    simp [zeros,counter]; omega
  · simp [zeros,counter]

private def frame {n : ℕ} (left i a : ℕ) (v : List.Vector ℕ n) :
    Row (Option (Fin (n+2))) :=
  fun j => j.elim left (i ::ᵥ a ::ᵥ v).get

private theorem prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Computes (fun x (_ : Unit) => f (ofFn x)))
    (hg : Computes (fun x (_ : Unit) => g (ofFn x))) :
    Computes (fun x (_ : Unit) => (ofFn x : List.Vector ℕ (n+1)).head.rec
      (f (ofFn x).tail) fun i a => g (i ::ᵥ a ::ᵥ (ofFn x).tail)) := by
  let init := fun x : Row (Fin (n+1)) =>
    frame (x 0) 0 (f (ofFn x).tail) (ofFn x).tail
  let step := fun x : Row (Option (Fin (n+2))) =>
    let v := ofFn (x ∘ some)
    frame (x none - 1) (v.head+1) (g v) v.tail.tail
  have initC : Computes init := by
    apply parallel
    intro j
    cases j with
    | none => exact wire (fun _ => 0)
    | some j =>
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => ?_) k) j
      · simp only [init,frame,Option.elim_some,get_cons_zero]
        exact atom (fun _ => .zero)
      · simp only [init,frame,Option.elim_some,get_cons_succ,get_cons_zero,tail_ofFn]
        exact (wire Fin.succ).seq hf
      · simp only [init,frame,Option.elim_some,get_cons_succ,tail_ofFn,get_ofFn]
        exact wire (fun _ => i.succ)
  have stepC : Computes step := by
    apply parallel
    intro j
    cases j with
    | none => exact atom (fun _ => .dec none)
    | some j =>
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => ?_) k) j
      · simp only [step,frame,Option.elim_some,get_cons_zero,head_ofFn,Function.comp_apply]
        exact atom (fun _ => .inc (some 0))
      · simp only [step,frame,Option.elim_some,get_cons_succ,get_cons_zero]
        exact (wire some).seq hg
      · simp only [step,frame,Option.elim_some,get_cons_succ,tail_ofFn,get_ofFn]
        exact wire (fun _ => some i.succ.succ)
  have C := (initC.seq (stepC.repeatN (fun _ => rfl))).seq
    (wire (fun (_ : Unit) => some (Fin.succ 0)))
  convert C using 1
  funext x u
  let v := (ofFn x).tail
  let a : ℕ → ℕ := Nat.rec (f v) (fun i a => g (i ::ᵥ a ::ᵥ v))
  have sim (k : ℕ) : step^[k] (init x) = frame (x 0 - k) k (a k) v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      have eq : (frame (x 0-k) k (a k) v ∘ some) = (k ::ᵥ a k ::ᵥ v).get := rfl
      simp only [step,eq,ofFn_get,head_cons,tail_cons,Nat.sub_sub,frame,Option.elim_none]
      rfl
  rw [head_ofFn]
  change a (x 0) = step^[x 0] (init x) (some (Fin.succ 0))
  simp only [sim,frame,Option.elim_some,get_cons_succ,get_cons_zero]

theorem vector {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) :
    Computes (fun x (_ : Unit) => f (ofFn x)) := by
  induction h with
  | zero => exact atom (fun _ => .zero)
  | succ => simp only [head_ofFn]; exact atom (fun _ => .inc 0)
  | get i => simp only [get_ofFn]; exact wire (fun _ => i)
  | comp g _ _ hf hg =>
    exact (parallel (f := fun x i => g i (ofFn x)) hg).seq hf
  | prec _ _ hf hg => exact prec hf hg

theorem primrec {n : ℕ} {f : Row (Fin n) → ℕ} (hf : Primrec f) :
    Computes (fun x (_ : Unit) => f x) := by
  have C := vector (Nat.Primrec'.of_prim (hf.comp Primrec.vector_get'))
  convert C using 1
  funext x _
  exact congrArg f (funext (get_ofFn x)).symm

end CellularAutomata.Fuel.Computes
