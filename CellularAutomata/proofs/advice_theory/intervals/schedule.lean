import CellularAutomata.proofs.advice_theory.intervals.closure
import CellularAutomata.proofs.advice_theory.rev_is_rt_advice
import CellularAutomata.proofs.advice_theory.chunks.collapse

/-!
# Running arbitrary spatial jobs on an independent data track

The control word specifies disjoint intervals, independently of the data
on which the jobs run. The schedule is mathematical, not an input to the
machine. Only its finite boundary flags have to be prepared. There is no
computability or timing requirement in the definition of a schedule.
-/

namespace CellularAutomata.Intervals

open UniformLocal CellAutomaton

/-- Each active position names its containing job by `(start,length)`.
Consistency inside a job rules out overlaps, but permits gaps and abutment. -/
structure Schedule (σ : Type) where
  job : Word σ → ℕ → Option (ℕ × ℕ)
  valid : ∀ {w i l m}, job w i = some (l,m) →
    l ≤ i ∧ i < l+m ∧ l+m ≤ w.length ∧ ∀ j, l ≤ j → j < l+m → job w j = some (l,m)

namespace Schedule

variable {σ α Γ : Type} (S : Schedule σ)

def SlackAt (D : ℕ) : Prop :=
  ∃ K : ℕ, ∀ w i l m, S.job w i = some (l,m) → m ≤ D*(w.length-(l+m))+K

def Slack : Prop := ∃ D, S.SlackAt D

def tags : Advice σ (Option (Bool × Bool)) where
  f w := List.ofFn fun i : Fin w.length =>
    (S.job w i).map fun (l,m) => (decide (i.val = l),decide (i.val+1 = l+m))
  len _ := List.length_ofFn

def piece (x : Word (σ × α)) (l m : ℕ) := ((x.map Prod.snd).drop l).take m

theorem piece_length {x : Word (σ × α)} {l m : ℕ} (h : l+m ≤ x.length) :
    (piece x l m).length = m := by simp [piece]; omega

/-- Run `F` separately on each data interval, filling just the gaps with `blank`. -/
def run (F : Advice α Γ) (blank : Γ) : Advice (σ × α) Γ where
  f x := List.ofFn fun i : Fin x.length =>
    match S.job (x.map Prod.fst) i with
    | none => blank
    | some (l,m) => (F (piece x l m)).getD (i.val-l) blank
  len _ := List.length_ofFn

theorem inactive (F : Advice α Γ) (b : Γ) {x : Word (σ × α)} {i : ℕ} (hi : i < x.length)
    (h : S.job (x.map Prod.fst) i = none) : (S.run F b x)[i]? = some b := by
  simp [run,hi,h]

theorem active (F : Advice α Γ) (b : Γ) {x : Word (σ × α)} {i l m : ℕ}
    (h : S.job (x.map Prod.fst) i = some (l,m)) :
    (S.run F b x)[i]? = (F (piece x l m))[i-l]? := by
  obtain ⟨lo,hi,fit,_⟩ := S.valid h
  rw [List.length_map] at fit
  have ok : i-l < (F (piece x l m)).length := by rw [advice_len,piece_length fit]; omega
  simp [run,h,show i < x.length by omega,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ok]

private def attach (x : (σ × α) × Option (Bool × Bool)) : Letter α :=
  x.2.map fun flags => (x.1.2,flags)

variable [Alphabet σ] [Alphabet α]

private def prepare : Advice (σ × α) (Letter α) :=
  ((S.tags.lift Prod.fst).retainInput).map attach

private theorem plan (F : Advice α Γ) (b : Γ) {D K : ℕ}
    (slack : ∀ w i l m, S.job w i = some (l,m) → m ≤ D*(w.length-(l+m))+K)
    (x : Word (σ × α)) : Plan D K F b (S.prepare x) (S.run F b x) := by
  have entry (i : ℕ) (hi : i < x.length) :
      (S.prepare x)[i]? = some ((S.job (x.map Prod.fst) i).map fun (l,m) =>
        (x[i].2,decide (i=l),decide (i+1=l+m))) := by
    rw [List.getElem?_eq_getElem (by simp [hi])]
    simp [prepare,Advice.lift,tags,attach,Option.map_map,Function.comp_def]
  intro i hi
  rw [advice_len] at hi
  cases h : S.job (x.map Prod.fst) i with
  | none => exact .inl ⟨by rw [entry i hi,h]; rfl,S.inactive _ _ hi h⟩
  | some j =>
    obtain ⟨l,m⟩ := j
    obtain ⟨lo,up,fit,same⟩ := S.valid h
    rw [List.length_map] at fit
    have len := piece_length fit
    refine .inr ⟨l,piece x l m,?_,lo,by rwa [len],by rwa [len,advice_len],?_,S.active _ _ h⟩
    · intro j hj hj'
      rw [len] at hj'
      rw [entry j (by omega),same j hj hj',len]
      simp [piece,show l+(j-l) = j by omega]
    · simpa only [advice_len,len,List.length_map] using slack _ _ _ _ h

variable [Alphabet Γ]

theorem closed (tags : S.tags.rt_closed) (room : S.Slack)
    {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    Nonempty (S.run F blank).rt_closed := by
  obtain ⟨_,_,slack⟩ := room
  have lift : (S.tags.lift (Prod.fst : σ × α → σ)).rt_closed :=
    Advice.rt_closed_compose_rt_closed _ _ (letterwise_simulatable _).toRtClosed tags
  exact Intervals.closed hF (Advice.rt_closed_compose_rt_closed _ _
    (Advice.rt_closed_retainInput _ lift) (letterwise_simulatable attach).toRtClosed)
    (S.plan F blank slack)

theorem uniform (tags : S.tags.IsUniformlyLocallySimulatable) (room : S.Slack)
    {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    (S.run F blank).IsUniformlyLocallySimulatable := by
  obtain ⟨_,_,slack⟩ := room
  have lift : (S.tags.lift (Prod.fst : σ × α → σ)).IsUniformlyLocallySimulatable :=
    (letterwise_simulatable _).comp tags
  exact Intervals.uniform hF (lift.retainInput.comp (letterwise_simulatable attach))
    (S.plan F blank slack)

theorem chunked (tags : S.tags.IsChunked) (room : S.Slack)
    {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    (S.run F blank).IsChunked := by
  obtain ⟨D,K,slack⟩ := room
  obtain ⟨m,c,spec⟩ := packet hF blank D K
  have prep : Advice.HasPacketStages 1 (S.prepare (α := α)) :=
    (tags.prepared.one.retainLift Prod.fst).map attach
  have eq : S.run F blank = S.prepare.compose c.readout :=
    advice_eq_iff (funext fun x => (spec _ _ (by simp) (S.plan F blank slack x)).symm)
  rw [eq]
  exact (prep.advance ⟨m,c.restrict _ (by
    rintro _ ⟨x,rfl⟩;exact ⟨_,by simp,S.plan F blank slack x⟩),fun _ _ => rfl⟩).chunked

private def lastFlag : Advice Bool Bool where
  f w := List.ofFn fun i : Fin w.length => decide (i.val+1 = w.length)
  len _ := List.length_ofFn

/-- The single binary job used to test a schedule. The last bit is
forced to one; all other positions are read in reverse order. -/
def markedReverse : Advice Bool Bool :=
  ((Advice.rev Bool).zip lastFlag).map (fun a => a.1 || a.2)

def markedReverse_rt : markedReverse.IsRtAdvice := by
  let C : CArtTransducer Bool Bool :=
    { Q := Bool, embed := Option.isSome, δ := fun l _ _ => l, project := id }
  have rt : lastFlag.IsRtAdvice := by
    refine ⟨C,fun w => ?_⟩
    have shift (t : ℕ) (p : ℤ) :
        C.nextt (C.embed_config w) t p = (word_to_config w (p-t)).isSome := by
      induction t generalizing p with
      | zero => rw [Nat.cast_zero,sub_zero]; rfl
      | succ t ih =>
        rw [nextt_succ,next_apply]
        change C.nextt (C.embed_config w) t (p-1) = _
        rw [ih,show p-1-(t:ℤ) = p-↑(t+1:ℕ) by omega]
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hin : i < w.length := by simpa using hi
    simp only [lastFlag,List.getElem_ofFn,List.getElem_map,List.getElem_range,comp_apply,shift]
    change decide (i+1 = w.length) = (word_to_config w _).isSome
    rw [word_to_config_apply]
    split <;> simp <;> omega
  exact (Advice.rev_is_rt_advice.zip rt).map _

omit [Alphabet σ] in
theorem marked_bit {x : Word (σ × Bool)} {i l m : ℕ}
    (h : S.job (x.map Prod.fst) i = some (l,m)) :
    (S.run markedReverse false x)[i]? =
      some ((x[l+(m-1-(i-l))]'(by
        obtain ⟨_,_,fit,_⟩ := S.valid h
        rw [List.length_map] at fit
        omega)).2 || decide (i+1=l+m)) := by
  obtain ⟨lo,hi,fit,_⟩ := S.valid h
  rw [List.length_map] at fit
  rw [S.active _ _ h,List.getElem?_eq_getElem (by rw [advice_len,piece_length fit]; omega)]
  simp only [markedReverse,lastFlag,Advice.map_apply,Advice.zip_apply,Advice.rev,List.getElem_map,
    List.getElem_zip,List.getElem_reverse,List.getElem_ofFn,piece_length fit]
  simp [piece]
  congr 1
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

end Schedule
end CellularAutomata.Intervals
