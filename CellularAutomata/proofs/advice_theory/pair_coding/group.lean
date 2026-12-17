import CellularAutomata.proofs.advice_theory.pair_coding.packed
import CellularAutomata.proofs.advice_theory.local_horizon.prefix_stability
import CellularAutomata.proofs.finite_state_transducers

/-!
# Grouping an advice pipeline into adjacent pairs

All intermediate words have even length. A temporal pair is available
one tick late in the packed machine; save this tick separately on every
prefix, so that the backward scan sees the entire trace.
-/

namespace CellularAutomata.PairCoding

open CellAutomaton Separation.Blocks UniformLocal

variable {α β γ : Type}

def grouped (A : Advice α β) : Advice (α × α) (β × β) where
  f w := (pairs (A (expand w))).map (padded id)
  len w := by
    have h := size (A (expand w))
    rw [advice_len,length] at h
    rw [List.length_map]
    omega

private theorem expand_even (w : Word β) (h : ∃ n, w.length = 2*n) :
    expand ((pairs w).map (padded id)) = w := by
  induction w using pairs.induct with
  | case1 => rfl
  | case2 =>
    obtain ⟨_,len⟩ := h
    simp only [List.length_singleton] at len
    omega
  | case3 a b w ih =>
    obtain ⟨n,len⟩ := h
    simp only [List.length_cons] at len
    exact congrArg (fun v => a :: b :: v) (ih ⟨n-1,by omega⟩)

theorem expand_grouped (A : Advice α β) (w : Word (α × α)) :
    expand (grouped A w) = A (expand w) :=
  expand_even _ ⟨w.length,by rw [advice_len,length]⟩

theorem grouped_comp (A : Advice α β) (B : Advice β γ) :
    grouped (A.compose B) = (grouped A).compose (grouped B) := by
  apply advice_eq_iff
  funext w
  apply expand_injective
  change expand (grouped (A.compose B) w) = expand (grouped B (grouped A w))
  rw [expand_grouped,expand_grouped,expand_grouped]
  rfl

private def clock (C : CArtTransducer α β) :=
  (saveOne _ _).compile (sample C 2 3)

private theorem clock_trace (C : CArtTransducer α β) (w : Word (α × α)) (t : ℕ) :
    (clock C).trace w t = (C.trace (expand w) (2*t),C.trace (expand w) (2*t+1)) := by
  have take (n : ℕ) : expand (w.take n) = (expand w).take (2*n) := by
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ]
      match w with
      | [] => rfl
      | a::v => exact congrArg (fun x => a.1 :: a.2 :: x) (ih v)
  refine (LocalHorizon.comp_eq_take_of_cone (clock C) w t 0 (t+1) (by omega)).trans ?_
  change ((saveOne _ _).compile (sample C 2 3)).trace (w.take (t+1)) t = _
  rw [saveOne_trace _ _ _ (by simp),time,take]
  exact Prod.ext (LocalHorizon.comp_eq_take_of_cone C (expand w) (2*t) 0 (2*(t+1)) (by omega)).symm
    (LocalHorizon.comp_eq_take_of_cone C (expand w) (2*t+1) 0 (2*(t+1)) (by omega)).symm

private theorem clock_word (C : CArtTransducer α β) (w : Word (α × α)) :
    expand ((clock C).trace_rt w) = C.trace_rt (expand w) := by
  apply List.ext_getElem (by simp [length])
  intro i hi _
  obtain ⟨t,ht⟩ : ∃ t, i = 2*t ∨ i = 2*t+1 := ⟨i/2,by omega⟩
  rw [length] at hi
  have valid : t < ((clock C).trace_rt w).length := by omega
  have h := pair ((clock C).trace_rt w) t
  rw [word_to_config_natcast_eq valid] at h
  rcases ht with rfl|rfl
  · rw [show (2:ℤ)*t = ↑(2*t) by omega,word_to_config_natcast_eq (by rw [length];omega)] at h
    simpa only [trace_rt,List.getElem_map,List.getElem_range,clock_trace,Option.map_some,
      Option.some.injEq] using h.1
  · rw [show (2:ℤ)*t+1 = ↑(2*t+1) by omega,word_to_config_natcast_eq (by rw [length];omega)] at h
    simpa only [trace_rt,List.getElem_map,List.getElem_range,clock_trace,Option.map_some,
      Option.some.injEq] using h.2

private def scan (M : FiniteStateTransducer β γ) :
    FiniteStateTransducer (β × β) (γ × γ) where
  Q := M.Q × M.Q
  q0 := (M.q0,M.q0)
  δ q a := (M.δ (M.δ q.1 a.2) a.1,M.δ q.1 a.2)
  f q := (M.f q.1,M.f q.2)

private theorem scan_word (M : FiniteStateTransducer β γ) (w : Word (β × β)) :
    expand ((scan M).scanr w) = M.scanr (expand w) := by
  have state (v : Word (β × β)) :
      ((scan M).scanr_reduce v).1 = M.scanr_reduce (expand v) := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      change M.δ (M.δ ((scan M).scanr_reduce v).1 a.2) a.1 = _
      rw [ih];rfl
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [FiniteStateTransducer.scanr_cons,show expand (a::w) = a.1 :: a.2 :: expand w from rfl,
      FiniteStateTransducer.scanr_cons,FiniteStateTransducer.scanr_cons]
    change M.f (M.δ (M.δ ((scan M).scanr_reduce w).1 a.2) a.1) ::
      M.f (M.δ ((scan M).scanr_reduce w).1 a.2) :: expand ((scan M).scanr w) = _
    rw [ih,state];rfl

def grouped_twoStage [Alphabet α] [Alphabet β] {A : Advice α β} (h : A.IsTwoStageAdvice) :
    (grouped A).IsTwoStageAdvice := by
  obtain ⟨T,rfl⟩ := h
  refine ⟨{ β := T.β × T.β, C := clock T.C, M := scan T.M },advice_eq_iff ?_⟩
  funext w
  apply expand_injective
  change expand ((scan T.M).scanr ((clock T.C).trace_rt w)) = expand (grouped T.advice w)
  rw [scan_word,clock_word,expand_grouped]
  rfl

end CellularAutomata.PairCoding
