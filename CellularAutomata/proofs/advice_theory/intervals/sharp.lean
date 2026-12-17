import CellularAutomata.proofs.advice_theory.intervals.schedule
import CellularAutomata.proofs.advice_theory.rt_closed.with_left_neighbor
import CellularAutomata.proofs.uniform_local.fan

/-!
# An exact test for independent interval schedules

One binary spatial RT job suffices. On constant data tracks it recovers
the finite schedule tags. On varying data, a long job with too little
tail would transport too many choices from its end to its beginning,
violating the local fan bound. Only this latter step uses opacity.
-/

namespace CellularAutomata.Intervals.Schedule

open UniformLocal

variable {σ : Type} [Alphabet σ] (S : Schedule σ)

/-- Forcing the last output to one makes two constant queries reveal
the occupancy and end flags respectively, including singleton jobs. -/
private def status : Advice σ (Bool × Bool) :=
  let ask := fun b => (S.run markedReverse false).lift (fun a => (a,b))
  (ask true).zip (ask false)

private theorem status_bit (w : Word σ) (i : ℕ) (hi : i < w.length) :
    (S.status w)[i]! =
      match S.job w i with
      | none => (false,false)
      | some (l,m) => (true,decide (i+1=l+m)) := by
  let x := fun b : Bool => w.map (fun a => (a,b))
  have control (b) : (x b).map Prod.fst = w := by simp [x,Function.comp_def]
  rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hi])]
  simp only [status,Advice.zip_apply,List.getElem_zip,Advice.lift,Option.getD_some]
  cases h : S.job w i with
  | none =>
    have eq (b) := S.inactive markedReverse false (x := x b) (i := i)
      (by simp [x,hi]) (by rw [control,h])
    exact Prod.ext (List.getElem?_eq_some_iff.mp (eq true)).choose_spec
      (List.getElem?_eq_some_iff.mp (eq false)).choose_spec
  | some j =>
    obtain ⟨l,m⟩ := j
    have eq (b) := S.marked_bit (x := x b) (i := i) (l := l) (m := m) (by rw [control,h])
    simp only [x,List.getElem_map] at eq
    exact Prod.ext (List.getElem?_eq_some_iff.mp (eq true)).choose_spec
      (List.getElem?_eq_some_iff.mp (eq false)).choose_spec

private def decode (x : (Bool × Bool) × Option (Bool × Bool)) : Option (Bool × Bool) :=
  if x.1.1 then some (!(x.2.any fun a => a.1 && !a.2),x.1.2) else none

private theorem recover :
    (S.status.compose (Advice.with_left_neighbor (Bool × Bool))).map decode = S.tags := by
  apply advice_eq_iff
  funext w
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hin : i < w.length := by simpa using hi
  simp only [Advice.map_apply,Advice.compose,Function.comp_apply,Advice.with_left_neighbor,
    List.getElem_map,List.getElem_range,tags,List.getElem_ofFn,S.status_bit w i hin]
  cases h : S.job w i with
  | none => rfl
  | some j =>
    obtain ⟨l,m⟩ := j
    obtain ⟨lo,up,_,same⟩ := S.valid h
    by_cases zero : i = 0
    · simp [decode,zero,show l=0 by omega]
    rw [ite_eq_left (by omega : i > 0),S.status_bit w (i-1) (by omega)]
    by_cases start : i = l
    · cases prev : S.job w (i-1) with
      | none => simp [decode,start]
      | some j =>
        obtain ⟨a,b⟩ := j
        obtain ⟨ha,hb,_,before⟩ := S.valid prev
        have last : i-1+1 = a+b := by
          by_contra ne
          have eq := before i (by omega) (by omega)
          rw [h,Option.some.injEq,Prod.mk.injEq] at eq
          omega
        simp [decode,start]
        omega
    · rw [same (i-1) (by omega) (by omega)]
      simp [decode,start,show i-1+1 ≠ l+m by omega]

theorem tags_of_marked (h : (S.run markedReverse false).IsUniformlyLocallySimulatable) :
    S.tags.IsUniformlyLocallySimulatable := by
  have ask (b : Bool) :
      ((S.run markedReverse false).lift (fun a : σ => (a,b))).IsUniformlyLocallySimulatable :=
    (letterwise_simulatable (fun a : σ => (a,b))).comp h
  have observe : S.status.IsUniformlyLocallySimulatable := (ask true).zip (ask false)
  have neighbor := (with_left_neighbor_is_cart_advice (Bool × Bool)).is_two_stage.simulatable
  have eq : (S.status.compose (Advice.with_left_neighbor (Bool × Bool))).compose
      ⟨List.map decode,by simp⟩ = S.tags := by
    rw [← S.recover]
    exact advice_eq_iff rfl
  rw [← eq]
  exact (observe.comp neighbor).comp (letterwise_simulatable decode)

theorem tags_closed_of_marked (h : (S.run markedReverse false).rt_closed) :
    Nonempty S.tags.rt_closed := by
  have ask (b : Bool) := Advice.rt_closed_compose_rt_closed _ _
    (letterwise_simulatable (fun a => (a,b))).toRtClosed h
  have observe : S.status.rt_closed := Advice.rt_closed_zip _ _ (ask true) (ask false)
  rw [← S.recover]
  exact ⟨Advice.rt_closed_compose_rt_closed _ _
    (Advice.rt_closed_compose_rt_closed _ _ observe (Advice.with_left_neighbor_rt_closed _))
    (letterwise_simulatable decode).toRtClosed⟩

/-- The geometric part needs only the lifted prefix-tree test, not a
particular implementation of the simulation. -/
theorem slack_of_marked (h : StableExpansion (S.run markedReverse false)) : S.Slack := by
  obtain ⟨K,bound⟩ := h.local_fan
  let D := (K+1)*K
  refine ⟨D,D*(K+1)+K+(K+1),?_⟩
  intro w i l m hit
  obtain ⟨_,_,fit,same⟩ := S.valid hit
  by_cases short : m ≤ K+1
  · omega
  -- Move a single one among the final K+1 cells of the job.
  let f := fun j : Fin (K+1) => List.ofFn fun z : Fin w.length =>
    (w[z],decide (z.val+j.val+1 = l+m))
  have len (j) : (f j).length = w.length := List.length_ofFn
  have control (j) : (f j).map Prod.fst = w := by
    apply List.ext_getElem (by simp [len])
    intro z _ _
    simp [f]
  have shared (j) : (f j).take (l+m-(K+1)) = (f 0).take (l+m-(K+1)) := by
    apply List.ext_getElem (by simp [len])
    intro z hz _
    simp only [List.length_take,len,lt_min_iff] at hz
    simp [f,show z+j.val+1 ≠ l+m by omega,show z+1 ≠ l+m by omega]
  have read (j a : Fin (K+1)) :
      ((S.run markedReverse false (f j)).take (l+(K+1)))[l+a.val]? = some (decide (j=a)) := by
    have cell : S.job ((f j).map Prod.fst) (l+a.val) = some (l,m) := by
      rw [control]; exact same _ (by omega) (by omega)
    rw [List.getElem?_take_of_lt (by omega),S.marked_bit cell]
    simp [f,show l+a.val+1 ≠ l+m by omega]
    omega
  have distinct : Function.Injective (fun j =>
      (S.run markedReverse false (f j)).take (l+(K+1))) := by
    intro a b eq
    have sameBit := congrArg (fun v => v[l+b.val]?) eq
    simpa only [read,Option.some.injEq,decide_eq_true_eq,decide_true] using sameBit
  have cost := bound (r := l+(K+1)) (by omega) f len shared distinct
  rw [show w.length-(l+m-(K+1)) = (w.length-(l+m))+(K+1) by omega,Nat.mul_add] at cost
  unfold D
  omega

/-- Exactly the uniformly simulatable independent schedules. No assumption
is made about how their boundaries are obtained. -/
theorem marked_iff :
    (S.run markedReverse false).IsUniformlyLocallySimulatable ↔
      S.tags.IsUniformlyLocallySimulatable ∧ S.Slack :=
  ⟨fun h => ⟨S.tags_of_marked h,S.slack_of_marked (.of_uniform h)⟩,
    fun ⟨tags,room⟩ => S.uniform tags room markedReverse_rt.toLtAdvice false⟩

/-- A single fixed binary RT transformation tests the entire spatial LT
class, including arbitrary finite data and output alphabets. -/
theorem all_iff_marked :
    (∀ {α Γ : Type} [Alphabet α] [Alphabet Γ] (F : Advice α Γ), F.IsLtAdvice →
      ∀ b, (S.run F b).IsUniformlyLocallySimulatable) ↔
    (S.run markedReverse false).IsUniformlyLocallySimulatable := by
  refine ⟨fun all => all _ markedReverse_rt.toLtAdvice false,fun h => ?_⟩
  obtain ⟨tags,room⟩ := S.marked_iff.mp h
  exact fun _ hF => S.uniform tags room hF

/-- With tail slack already known, the one-test equivalence also holds
for semantic strong RT closure. No opaque compiler is required here. -/
theorem closed_iff_marked (room : S.Slack) :
    (∀ {α Γ : Type} [Alphabet α] [Alphabet Γ] (F : Advice α Γ), F.IsLtAdvice →
      ∀ b, Nonempty (S.run F b).rt_closed) ↔ Nonempty (S.run markedReverse false).rt_closed := by
  refine ⟨fun all => all _ markedReverse_rt.toLtAdvice false,?_⟩
  rintro ⟨h⟩
  obtain ⟨tags⟩ := S.tags_closed_of_marked h
  exact fun _ hF => S.closed tags room hF

end CellularAutomata.Intervals.Schedule
