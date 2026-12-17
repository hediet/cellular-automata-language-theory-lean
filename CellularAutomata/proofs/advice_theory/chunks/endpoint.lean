import CellularAutomata.proofs.advice_theory.chunks.serial
import CellularAutomata.proofs.advice_theory.chunks.readout

/-!
# Removing the extra trace ticks

Only the last position needs accelerated copies of the trace. The
ordinary copy supplies all earlier positions. A right scan identifies
the last position, including when the entire input has length one.
-/

namespace CellularAutomata
namespace Chunks

open CellAutomaton UniformLocal FiniteStateTransducer

variable {α Γ X Y : Type} [Alphabet α] [Alphabet X] [Alphabet Y]

private def tag (Y : Type) [Alphabet Y] : FiniteStateTransducer Y (Y × Bool) where
  Q := Option (Y × Bool)
  q0 := none
  δ s a := some (a,s.isNone)
  f s := s.getD default

private theorem tagged (v : Word Y) (a : Y) :
    (tag Y).scanr (v ++ [a]) = v.map (fun x => (x,false)) ++ [(a,true)] := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [List.cons_append,scanr_cons,ih,List.map_cons,List.cons_append]
    cases v <;> rfl

variable (K : ℕ) (C : CArtTransducer α X)

private def window : CArtTransducer α (Fin (K+1) → X) :=
  ProdCA fun i => (speedup α X i.val).compile C

omit [Alphabet α] in
private theorem base (w : Word α) (t : ℕ) :
    (window K C).trace w t 0 = C.trace w t := by
  rw [trace_eq_comp,window,ProdCA.comp];rfl

omit [Alphabet α] in
private theorem final (w : Word α) (t : ℕ) (ht : w.length = t+1) :
    List.ofFn ((window K C).trace w t) =
      (List.range (K+1)).map fun i => C.trace w (t+i) := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_range]
  change (window K C).trace w t ⟨i,by simpa using hi⟩ = _
  rw [trace_eq_comp (window K C),window,ProdCA.comp]
  exact speedup_trace C w i t ht.le

def endTrace : TwoStageAdvice α ((Fin (K+1) → X) × Bool) :=
  ⟨_,window K C,tag _⟩

def endBlock (a : (Fin (K+1) → X) × Bool) :=
  if a.2 then List.ofFn a.1 else [a.1 0]

theorem endTrace_spec (w : Word α) (ne : w ≠ []) :
    ((endTrace K C).advice w).flatMap (endBlock K) =
      (List.range (w.length+K)).map (C.trace w) := by
  obtain ⟨t,len⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil ne).ne'
  change ((tag _).scanr ((List.range w.length).map ((window K C).trace w))).flatMap _ = _
  rw [len,List.range_succ,List.map_append,List.map_singleton,tagged,List.flatMap_append,
    List.flatMap_singleton,List.flatMap_map,List.flatMap_map,show t.succ+K = t+(K+1) by omega,
    List.range_add,List.map_append,List.map_map]
  simp only [Function.comp_def,endBlock,Bool.false_eq_true,ite_false,ite_true,base,
    final K C w t len,← List.map_eq_flatMap]

end Chunks

open Chunks

theorem Advice.PreparedPacket.chunked {α Γ : Type} [Alphabet α] [Alphabet Γ]
    {A : Advice α Γ} (h : A.PreparedPacket) : A.IsChunked := by
  obtain ⟨X,inst,T,B,read,rfl⟩ := h
  obtain ⟨Y,alphabet,C,f,K,run⟩ := serialized read
  refine ⟨_,inferInstance,compose_two_stage (endTrace K C) T,
    fun x => (endBlock K x).flatMap f,?_⟩
  intro w
  rw [compose_two_stage_spec,Function.comp_apply,← List.flatMap_assoc]
  by_cases ne : T.advice w = []
  · change _ = B (T.advice w)
    rw [ne]
    simp
  rw [endTrace_spec _ _ _ ne,run _ ⟨w,rfl⟩ ne]
  rfl

end CellularAutomata
