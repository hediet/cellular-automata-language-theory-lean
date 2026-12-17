import CellularAutomata.proofs.basic
import Mathlib.Computability.Primrec.List

/-!
# Effective evaluation of a finite trace

At time `k` slot `i` of the table represents position `i+k-t`. The
relevant triangle shrinks by two entries per step. Its two initial wings
use `embed none` and subsequently evolve by the same rule as every cell.
-/

namespace CellularAutomata

open CellAutomaton

variable {α β : Type} (C : CArtTransducer α β)

namespace Fuel

private def base (w : Word α) (t : ℕ) : List C.Q :=
  (List.range (2*t+1)).map fun i => C.embed (if i < t then none else w[i-t]?)

private def step (t : ℕ) (s : List C.Q) : List C.Q :=
  (List.range (2*t+1)).map fun i =>
    C.δ (s.getD i default) (s.getD (i+1) default) (s.getD (i+2) default)

private theorem table (w : Word α) (t k i : ℕ) (h : i+2*k ≤ 2*t) :
    ((step C t)^[k] (base C w t))[i]? = some (C.nextt w k (i+k-t : ℤ)) := by
  induction k generalizing i with
  | zero =>
    rw [Function.iterate_zero_apply,base,List.getElem?_map,List.getElem?_range (by omega)]
    simp only [Option.map_some,nextt_zero,embed_config_apply,Nat.cast_zero,add_zero]
    by_cases ht : i < t
    · simp [word_to_config,ht,ht.not_ge]
    rw [ite_eq_right ht,show (i:ℤ)-t = ↑(i-t:ℕ) by omega]
    by_cases hin : i-t < w.length
    · rw [word_to_config_natcast_eq hin,List.getElem?_eq_getElem hin]
    simp [word_to_config,hin]
  | succ k ih =>
    rw [Function.iterate_succ_apply',step,List.getElem?_map,List.getElem?_range (by omega)]
    simp only [Option.map_some,List.getD_eq_getElem?_getD,ih i (by omega),ih (i+1) (by omega),
      ih (i+2) (by omega),Option.getD_some,nextt_succ,next_apply]
    congr 3 <;> omega

private theorem primrec_range : Primrec (fun t : ℕ => List.range (2*t+1)) :=
  Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))

private theorem primrec_base [Alphabet α] [Primcodable α] [Primcodable C.Q] :
    Primrec₂ (base C) := by
  apply Primrec.list_map (primrec_range.comp .snd)
  unfold Primrec₂
  exact (Primrec.dom_finite C.embed).comp (Primrec.ite
    (Primrec.nat_lt.comp .snd (Primrec.snd.comp .fst)) (.const none)
    (Primrec.list_getElem?.comp (Primrec.fst.comp .fst) (Primrec.nat_sub.comp .snd (Primrec.snd.comp .fst))))

private theorem primrec_step [Primcodable C.Q] : Primrec₂ (step C) := by
  apply Primrec.list_map (primrec_range.comp .fst)
  unfold Primrec₂
  have read (j : ℕ) : Primrec (fun x : (ℕ × List C.Q) × ℕ => x.1.2.getD (x.2+j) default) :=
    (Primrec.list_getD _).comp (Primrec.snd.comp .fst) (Primrec.nat_add.comp .snd (.const j))
  exact (Primrec.dom_finite (fun q : C.Q × C.Q × C.Q => C.δ q.1 q.2.1 q.2.2)).comp
    ((read 0).pair ((read 1).pair (read 2)))

theorem zeros_primrec : Primrec (fun r => List.replicate r false) := by
  simpa using Primrec.list_map Primrec.list_range (Primrec₂.const false)

def query (r : ℕ) (tail : Word Bool) := List.replicate r false ++ true :: tail

theorem query_primrec : Primrec₂ query :=
  Primrec.list_append.comp (zeros_primrec.comp .fst) (Primrec.list_cons.comp (.const true) .snd)

@[simp] theorem query_length (r : ℕ) (tail : Word Bool) :
    (query r tail).length = r+1+tail.length := by simp [query]; omega

@[simp] theorem query_start (r : ℕ) (tail : Word Bool) :
    (query r tail).idxOf true = r := by
  rw [query,List.idxOf_append_of_notMem (by simp)]
  simp

end Fuel

open Fuel

/-- This works for a CA over any finite state space, with arbitrary transition
and projection tables. We choose a finite coding only inside the proof. -/
theorem CArtTransducer.primrec_trace [Alphabet α] [Primcodable α] [Primcodable β] :
    Primrec₂ fun w : Word α => C.trace w := by
  let _ : Primcodable C.Q := Primcodable.ofEquiv _ (Fintype.equivFin C.Q)
  have rows : Primrec (fun x : Word α × ℕ => (step C x.2)^[x.2] (base C x.1 x.2)) :=
    Primrec.nat_iterate .snd (primrec_base C) ((primrec_step C).comp (Primrec.snd.comp .fst) .snd).to₂
  refine ((Primrec.dom_finite C.project).comp ((Primrec.list_getD default).comp rows (.const 0))).of_eq ?_
  rintro ⟨w,t⟩
  simp only [List.getD_eq_getElem?_getD,table C w t t 0 (by omega),Option.getD_some,
    Nat.cast_zero,zero_add,sub_self]
  rfl

theorem CA_rt.primrec_accepts [Alphabet α] [Primcodable α] (D : CA_rt α) :
    Primrec D.accepts :=
  (CArtTransducer.primrec_trace D.toCellAutomaton).comp .id
    (Primrec.nat_sub.comp .list_length (.const 1))

end CellularAutomata
