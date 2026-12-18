import CellularAutomata.proofs.uniform_local.pace.pins
import CellularAutomata.proofs.uniform_local.unit.strip

/-! # Supplying the two pins on the original, unlabelled input -/

namespace CellularAutomata.UniformLocal.Pace.Pins

open Visibility
open UnitRate (cap clock clock_at clock_two)
open FiniteStateTransducer MarkedPrefix

variable {α β : Type} {g : ℕ}

theorem extend (w s : Word α) (a : ℕ) (z : Pair g) :
    paint w a z <+: paint (w ++ s) a z := by
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem (by simp)
  intro i hi _
  have lt : i < w.length := by simpa using hi
  simp [paint,List.getElem_append_left lt]

private def dist (g : ℕ) : FiniteStateTransducer Bool (Fin (g+1)) where
  Q := Fin (g+1)
  q0 := Fin.last g
  δ d b := if b then 0 else cap g (d.val+1)
  f := id

private def count (g a i : ℕ) := if i < a then cap g (a-1-i) else Fin.last g

private theorem dist_at (g : ℕ) (l : BoundedSelector) (w : Word α) (i : ℕ) (hi : i < w.length) :
    ((Fractional.endpoint l α).compose (dist g).advice w)[i]'(by simpa) =
      count g (l w.length) i := by
  let marks := Fractional.endpoint l α w
  have suffix (j : ℕ) (le : j ≤ w.length) :
      (dist g).scanr_reduce (marks.drop j) = count g (l w.length) j := by
    induction le using Nat.decreasingInduction with
    | self =>
      rw [List.drop_eq_nil_of_le (by simp [marks]),count,ite_eq_right (Nat.not_lt_of_ge (l.bound _))]
      rfl
    | of_succ j le ih =>
      rw [List.drop_eq_getElem_cons (show j < marks.length by simpa [marks]),
        scanr_reduce_cons,ih]
      change (if (Fractional.endpoint l α w)[j]'(by simpa) then 0
        else cap g ((count g (l w.length) (j+1)).val+1)) = _
      rw [Fractional.endpoint_get _ _ _ le]
      by_cases now : j < l w.length <;> by_cases next : j+1 < l w.length <;>
        by_cases atMark : j+1 = l w.length <;>
        simp only [count,cap,now,next,decide_eq_true_eq,atMark,ite_true,ite_false] <;>
        apply Fin.ext <;> simp only [Fin.val_zero,Fin.val_last] <;> omega
  exact (scanr_get'_eq2 (M := dist g) marks ⟨i,by simpa [marks]⟩).trans (suffix i hi.le)

def colors (α : Type) (l : BoundedSelector) (z : Pair g) : Advice α (Input α) :=
  ⟨fun w => paint w (l w.length) z,by simp⟩

private theorem clip (x : Ink g) (i : ℕ) : tone x (cap g i).val = tone x i := by
  by_cases le : i ≤ g
  · simp [cap,min_eq_left le]
  simp [tone,cap,min_eq_right (le_of_not_ge le),show ¬i < g by omega]

theorem colors_two [Alphabet α] {l : BoundedSelector} (marker : (Fractional.endpoint l α).IsTwoStageAdvice)
    (z : Pair g) : Nonempty (colors α l z).IsTwoStageAdvice := by
  let raw := CArtTransducer.advice (ca_trace_id_word α)
  have raw_two : Advice.HasPacketStages 0 raw := .twoStage ⟨_,ca_to_two_stage_advice_eq _⟩
  have marked : Advice.HasPacketStages 0 (Fractional.endpoint l α) := .twoStage marker
  let right := (Fractional.endpoint l α).compose (dist g).advice
  let B := raw.zip ((clock g α).advice.zip right)
  let encode := fun y : α × Fin (g+1) × Fin (g+1) =>
    (y.1,if y.2.1.val < g then tone z.1 y.2.1.val else tone z.2 y.2.2.val)
  have same : B.map encode = colors α l z := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro i hi _
    have hw : i < w.length := by simpa using hi
    have original : raw w = w := congrFun ca_trace_id_scan_temporal _
    simp only [B,right,Advice.map_apply,Advice.zip_apply,List.getElem_map,List.getElem_zip,
      encode,original,clock_at g w i hw,dist_at g l w i hw,colors,paint,List.getElem_ofFn,
      Fin.getElem_fin,clip,show (cap g i).val < g ↔ i < g by unfold cap;dsimp;omega]
    rw [count]
    by_cases right : i < l w.length
    · rw [ite_eq_left right,ite_eq_left right,clip]
    rw [ite_eq_right right,ite_eq_right right]
    simp [tone]
  rw [← same,← Advice.hasPacketStages_zero_iff]
  exact (raw_two.zip ((clock_two _ _).zip (marked.post (Fractional.scanAsTwoStage _)))).map _

def eraseBit (x : Output α β) := (x.1.1,x.2)

theorem erase_answer [Alphabet α] (A : Advice α β) (w : Word α) (a : ℕ) (z : Pair g) :
    ((A.lift (Prod.fst : Input α → α)).retainInput (paint w a z)).map eraseBit = A.retainInput w := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [Advice.retainInput,Advice.annotate,Advice.lift,erase,List.getElem_map,List.getElem_zip]
  simp [eraseBit,paint]

end CellularAutomata.UniformLocal.Pace.Pins
