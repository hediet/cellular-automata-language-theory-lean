import CellularAutomata.proofs.advice_theory.intervals.schedule
import CellularAutomata.proofs.advice_theory.rt_closed.with_left_neighbor
import CellularAutomata.proofs.advice_theory.chunks.samples
import CellularAutomata.proofs.uniform_local.fan

/-!
# An exact test for independent interval schedules

One binary spatial RT job suffices. On constant data tracks it recovers
the finite schedule tags. On varying data, a long job with too little
tail would transport too many choices from its end to its beginning,
violating the local fan bound. A prefix menu even bounds the length
of each job with the same slope as the menu.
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

theorem tags_chunked_of_marked (h : (S.run markedReverse false).IsChunked) :
    S.tags.IsChunked := by
  rw [← S.recover]
  apply Fractional.restartable_iff_chunked.mp
  have test := Fractional.restartable_iff_chunked.mpr h
  have observe : Fractional.WithRestarts S.status :=
    (test.lift (fun a => (a,true))).zip (test.lift (fun a => (a,false)))
  exact (observe.comp (.twoStage (with_left_neighbor_is_cart_advice _).is_two_stage)).map decode

theorem tags_menu_of_marked {K c : ℕ} (h : (S.run markedReverse false).HasPrefixMenu K c) :
    S.tags.HasPrefixMenu (K*K) c := by
  rw [← S.recover]
  have observe : S.status.HasPrefixMenu (K*K) c := by
    simpa only [max_self,status] using
      (h.lift (fun a => (a,true))).zip (h.lift (fun a => (a,false)))
  have neighbor : (Advice.with_left_neighbor (Bool × Bool)).HasPrefixMenu 1 0 := by
    rw [Advice.hasPrefixMenu_one_iff,← (with_left_neighbor_is_cart_advice _).spec]
    exact (with_left_neighbor_is_cart_advice _).witness.trace_rt_is_causal
  simpa using (observe.comp neighbor).map decode

omit [Alphabet σ] in
/-- Vary the last `d` data bits of a job, reading them at its start.
One further cell keeps the forced last bit outside the read window. -/
private theorem vary {w : Word σ} {i l m d : ℕ} (hit : S.job w i = some (l,m))
    (long : d < m) :
    ∃ f : (Fin d → Bool) → Word (σ × Bool), (∀ x, (f x).length = w.length) ∧
      (∀ x y, (f x).take (l+m-d) = (f y).take (l+m-d)) ∧
      ∀ x (j : Fin d), (S.run markedReverse false (f x))[l+j.val]? = some (x j) := by
  obtain ⟨_,_,fit,same⟩ := S.valid hit
  let f := fun x : Fin d → Bool => List.ofFn fun z : Fin w.length =>
    (w[z],if h : l+m-1-z.val < d then x ⟨_,h⟩ else false)
  refine ⟨f,fun _ => List.length_ofFn,?_,?_⟩
  · intro x y
    apply List.ext_getElem (by simp [f])
    intro z hz _
    simp only [List.length_take,f,List.length_ofFn,lt_min_iff] at hz
    simp [f,show ¬l+m-1-z < d by omega]
  intro x j
  have control : (f x).map Prod.fst = w := by
    apply List.ext_getElem (by simp [f])
    intro z _ _
    simp [f]
  have cell : S.job ((f x).map Prod.fst) (l+j.val) = some (l,m) := by
    rw [control];exact same _ (by omega) (by omega)
  rw [S.marked_bit cell]
  simp [f,show l+j.val+1 ≠ l+m by omega,
    show l+m-1-(l+(m-1-j.val)) = j.val by omega,j.isLt]

/-- The geometric part needs only the lifted prefix-tree test, not a
particular implementation of the simulation. -/
theorem slack_of_marked (h : StableExpansion (S.run markedReverse false)) : S.Slack := by
  obtain ⟨K,bound⟩ := h.local_fan
  let D := (K+1)*K
  refine ⟨D,D*(K+1)+K+(K+1),?_⟩
  intro w i l m hit
  obtain ⟨_,_,fit,_⟩ := S.valid hit
  by_cases short : m ≤ K+1
  · omega
  obtain ⟨bits,len,shared,bit⟩ := S.vary hit (not_le.mp short)
  let f := fun j : Fin (K+1) => bits fun a => decide (j=a)
  have read (j a : Fin (K+1)) :
      ((S.run markedReverse false (f j)).take (l+(K+1)))[l+a.val]? = some (decide (j=a)) := by
    rw [List.getElem?_take_of_lt (by omega)]
    exact bit _ _
  have distinct : Function.Injective (fun j =>
      (S.run markedReverse false (f j)).take (l+(K+1))) := by
    intro a b eq
    have sameBit := congrArg (fun v => v[l+b.val]?) eq
    simpa only [read,Option.some.injEq,decide_eq_true_eq,decide_true] using sameBit
  have cost := bound (r := l+(K+1)) (k := l+m-(K+1)) (by omega) f
    (fun _ => len _) (fun _ => shared _ _) distinct
  rw [show w.length-(l+m-(K+1)) = (w.length-(l+m))+(K+1) by omega,Nat.mul_add] at cost
  unfold D
  omega

omit [Alphabet σ] in
/-- If a menu of slope `c` sees the first `d` bits before the last
`d` input bits arrive, it must have at least `2^d` entries. -/
theorem job_bound {K c d : ℕ} (h : (S.run markedReverse false).HasPrefixMenu K c)
    (small : K < 2^d) (pos : 0 < d) {w : Word σ} {i l m : ℕ}
    (hit : S.job w i = some (l,m)) :
    m < c*(w.length-(l+m))+(c+2)*d := by
  by_contra! large
  rw [Nat.add_mul,show 2*d = d+d by omega] at large
  obtain ⟨_,_,fit,_⟩ := S.valid hit
  obtain ⟨f,len,shared,read⟩ := S.vary (d := d) hit (by omega)
  let p := (f (fun _ => false)).take (l+m-d)
  have size : p.length = l+m-d := by rw [List.length_take,len,min_eq_left (by omega)]
  obtain ⟨color,agree⟩ := h.colors (p := p) f
    (fun x => by unfold p;rw [shared _ x];exact List.take_prefix ..)
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by simpa using small)
  apply ne
  funext j
  have same := agree x y eq (l+j.val) (by
    rw [size,len,show w.length-(l+m-d) = w.length-(l+m)+d by omega,Nat.mul_add]
    omega)
  simpa only [read,Option.some.injEq] using same

omit [Alphabet σ] in
theorem slackAt_of_menu {K c : ℕ} (h : (S.run markedReverse false).HasPrefixMenu K c) :
    S.SlackAt c :=
  ⟨(c+2)*(K+1),fun _ _ _ _ hit =>
    (S.job_bound h ((Nat.lt_succ_self K).trans Nat.lt_two_pow_self) (Nat.succ_pos K) hit).le⟩

/-- Exactly the uniformly simulatable independent schedules. No assumption
is made about how their boundaries are obtained. -/
theorem marked_iff :
    (S.run markedReverse false).IsUniformlyLocallySimulatable ↔
      S.tags.IsUniformlyLocallySimulatable ∧ S.Slack :=
  ⟨fun h => ⟨S.tags_of_marked h,S.slack_of_marked (.of_uniform h)⟩,
    fun ⟨tags,room⟩ => S.uniform tags room markedReverse_rt.toLtAdvice false⟩

theorem marked_chunked_iff :
    (S.run markedReverse false).IsChunked ↔ S.tags.IsChunked ∧ S.Slack :=
  ⟨fun h => ⟨S.tags_chunked_of_marked h,(S.marked_iff.mp h.uniform).2⟩,
    fun ⟨tags,room⟩ => S.chunked tags room markedReverse_rt.toLtAdvice false⟩

theorem all_chunked_iff_marked :
    (∀ {α Γ : Type} [Alphabet α] [Alphabet Γ] (F : Advice α Γ), F.IsLtAdvice →
      ∀ b, (S.run F b).IsChunked) ↔ (S.run markedReverse false).IsChunked := by
  refine ⟨fun all => all _ markedReverse_rt.toLtAdvice false,fun h => ?_⟩
  obtain ⟨tags,room⟩ := S.marked_chunked_iff.mp h
  exact fun _ hF => S.chunked tags room hF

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
