import CellularAutomata.proofs.advice_theory.fractional.restarts

/-!
# Reading packets with a spatial real-time prefix job

Stop each cell of a producer just before its cone crosses the right edge of
the selected prefix. A slow shift unpacks the resulting row. In parallel, a
global readout samples the producer on the ordinary packet diagonal. Thus
every packet needs to meet just one of two deadlines, not a common barrier.
-/

namespace CellularAutomata.Fractional

open CellAutomaton LocalHorizon MarkedPrefix

/-- Only two-stage advice and *spatial RT* prefix jobs. The flag allows the
same prefix jobs to be run on independently flagged fields. -/
inductive CutPipeline (fields : Bool) :
    {α Γ : Type} → [Alphabet α] → [Alphabet Γ] → Advice α Γ → Prop
  | two {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}
      (h : A.IsTwoStageAdvice) : CutPipeline fields A
  | job {α Γ : Type} [Alphabet α] [Alphabet Γ] {F : Advice α Γ}
      (b : Band) (h : F.IsRtAdvice) (z : Γ) :
      CutPipeline fields (prefixTransform b.selector.lengths F z)
  | restart {α Γ : Type} [Alphabet α] [Alphabet Γ] {F : Advice α Γ}
      (allowed : fields = true) (b : Band) (h : F.IsRtAdvice) (z : Γ) :
      CutPipeline fields (Fields.each (prefixTransform b.selector.lengths F z))
  | comp {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]
      {A : Advice α β} {B : Advice β Γ} (a : CutPipeline fields A) (b : CutPipeline fields B) :
      CutPipeline fields (A.compose B)
  | zip {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]
      {A : Advice α β} {B : Advice α Γ} (a : CutPipeline fields A) (b : CutPipeline fields B) :
      CutPipeline fields (A.zip B)

variable {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]
  {A : Advice α Γ} {fields : Bool}

namespace CutPipeline

theorem map (h : CutPipeline fields A) (f : Γ → β) : CutPipeline fields (A.map f) := by
  let T : TwoStageAdvice Γ β := ⟨Γ,ca_trace_id_word Γ,FiniteStateTransducer.M_map f⟩
  have eq : A.map f = A.compose T.advice := by
    apply advice_eq_iff
    simp [Advice.compose,T,TwoStageAdvice.advice,Function.comp_def,Advice.map,
      FiniteStateTransducer.M_map_scanr]
  rw [eq]
  exact h.comp (.two ⟨_,rfl⟩)

theorem retain (h : CutPipeline fields A) : CutPipeline fields A.retainInput := by
  have raw : (Advice.identity α).is_cart_advice :=
    ⟨ca_trace_id_word α,advice_eq_iff ca_trace_id_scan_temporal⟩
  exact (CutPipeline.two raw.is_two_stage).zip h

/-- Short exceptions can be repaired inside the syntax, before restarting
the computation on any number of short and long fields. -/
theorem of_eventual {B : Advice α Γ} (h : CutPipeline fields B) (N : ℕ)
    (same : ∀ w : Word α, N ≤ w.length → B w = A w) : CutPipeline fields A := by
  let patch : Advice α (Option Γ) := ⟨fun w =>
    if w.length < N then (A w).map some else List.replicate w.length none, by intro; split <;> simp⟩
  have bounded : patch.BoundedAnticipation := by
    refine ⟨N,fun w i hi => ?_⟩
    by_cases short : w.length < N
    · rw [List.take_of_length_le (by omega : w.length ≤ i+N+1)]
    simp [patch,short,show ¬ min (i+N+1) w.length < N by omega,hi]
  have closed : patch.weak_rt_closed := by
    apply weakRtClosed_of_eventual_simulators patch N
      (fun C => C.map_embed (fun x : α => (x,none)))
    intro C w hn
    have eq : patch.annotate w = w.map (fun x => (x,none)) := by
      apply List.ext_getElem (by simp [Advice.annotate])
      intro i _ _
      simp [Advice.annotate,patch,not_lt.mpr hn]
    rw [eq]
    exact map_embed_L C (fun x : α => (x,none)) w
  let select := fun x : Option Γ × Γ => x.1.getD x.2
  have eq : (patch.zip B).map select = A := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro i _ _
    by_cases short : w.length < N
    · simp [select,patch,short]
    · simp [select,patch,short,same w (by omega)]
  rw [← eq]
  exact ((CutPipeline.two (bounded.weak_iff_twoStage.mp ⟨closed⟩).some).zip h).map select

end CutPipeline

namespace RTCut

/-- Freeze the last uncontaminated projection. The presence track moves one
cell left per tick, independently of the simulated exterior. -/
private def freeze (C : CArtTransducer α β) : CArtTransducer α β where
  Q := C.Q × Bool × β
  embed x := (C.embed x,x.isSome,C.project (C.embed x))
  δ l c r :=
    let next := C.δ l.1 c.1 r.1
    (next,r.2.1,if r.2.1 then C.project next else c.2.2)
  project s := s.2.2

omit [Alphabet α] in
private theorem freeze_state (C : CArtTransducer α β) (w : Word α) (t p : ℕ) :
    (freeze C).nextt w t p =
      (C.nextt w t p,decide (p+t < w.length),C.comp w (min t (w.length-1-p)) p) := by
  have tracks (t : ℕ) (z : ℤ) :
      ((freeze C).nextt w t z).1 = C.nextt w t z ∧
      ((freeze C).nextt w t z).2.1 = (word_to_config w (z+t)).isSome := by
    induction t generalizing z with
    | zero => rw [Nat.cast_zero,add_zero]; exact ⟨rfl,rfl⟩
    | succ t ih =>
      rw [nextt_succ,next_apply,nextt_succ,next_apply]
      refine ⟨?_,(ih (z+1)).2.trans (by rw [show z+1+t = z+↑(t+1:ℕ) by omega])⟩
      change C.δ _ _ _ = _
      rw [(ih (z-1)).1,(ih z).1,(ih (z+1)).1]
  have present (t : ℕ) : ((freeze C).nextt w t p).2.1 = decide (p+t < w.length) := by
    rw [(tracks _ _).2]
    unfold word_to_config
    split <;> simp <;> omega
  refine Prod.ext (tracks _ _).1 (Prod.ext (present t) ?_)
  change ((freeze C).nextt w t p).2.2 = C.comp w (min t (w.length-1-p)) p
  induction t with
  | zero => rfl
  | succ t ih =>
    have step : ((freeze C).nextt w (t+1) p).2.2 =
        if ((freeze C).nextt w (t+1) p).2.1 then
          C.project ((freeze C).nextt w (t+1) p).1 else ((freeze C).nextt w t p).2.2 := by
      rw [nextt_succ,next_apply]; rfl
    rw [step,present,(tracks _ _).1,ih]
    split
    next h =>
      simp only [decide_eq_true_eq] at h
      rw [min_eq_left (by omega)]; rfl
    next h =>
      simp only [decide_eq_true_eq] at h
      rw [min_eq_right (by omega),min_eq_right (by omega)]

private def row (C : CArtTransducer α β) : Advice α β where
  f w := (List.range w.length).map fun (p : ℕ) => (freeze C).comp w (w.length-1) (p : ℤ)
  len _ := by simp

omit [Alphabet α] in
private theorem row_at (C : CArtTransducer α β) (b : Band) (z : β) (w : Word α)
    (p : ℕ) (hp : p < b.selector.lengths w.length) :
    (prefixTransform b.selector.lengths (row C) z w)[p]'(by
      simpa only [advice_len] using hp.trans_le (b.selector.lengths.bound _)) =
      C.comp w (b.selector.lengths w.length-1-p) p := by
  let m := b.selector.lengths w.length
  have len : (w.take m).length = m := selectedPrefix_length _ _
  have eq := prefixTransform_getElem?_of_lt_selected b.selector.lengths (row C) z w p hp
  rw [List.getElem?_eq_getElem (by rw [advice_len]; exact hp.trans_le (b.selector.lengths.bound _)),
    List.getElem?_eq_getElem (by rw [advice_len,len]; exact hp)] at eq
  refine (Option.some.inj eq).trans ?_
  simp only [row,List.getElem_map,List.getElem_range,comp_apply,freeze_state]
  change C.comp (w.take m) (min ((w.take m).length-1) ((w.take m).length-1-p)) p = _
  rw [len,min_eq_right (Nat.sub_le _ _)]
  exact (comp_eq_take_of_cone C w _ p m (by omega)).symm

variable {q κ : ℕ} [NeZero q]

abbrev Block (q : ℕ) (Γ : Type) := Fin q → Option Γ

/-- Each packet is used for `q` consecutive ticks at the origin. -/
private def unpack (q : ℕ) [NeZero q] (Γ : Type) [Alphabet Γ] :
    CArtTransducer (Option (Block q Γ)) (Option Γ) where
  Q := Option (Block q Γ) × Fin q
  embed x := (x.join,0)
  δ _ c r := (if c.2+1 = 0 then r.1 else c.1,c.2+1)
  project c := c.1.bind (· c.2)

private theorem unpack_at (w : Word (Option (Block q Γ))) (i : ℕ) (hi : i < w.length) :
    ((unpack q Γ).advice w)[i]'(by simpa using hi) =
      (w[i/q]'((Nat.div_le_self _ _).trans_lt hi)).bind
        (· ⟨i%q,Nat.mod_lt _ (NeZero.pos _)⟩) := by
  let phase := fun t => (⟨t%q,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin q)
  have state (t : ℕ) (p : ℤ) : (unpack q Γ).nextt w t p =
      ((word_to_config w (p+↑(t/q))).join,phase t) := by
    induction t generalizing p with
    | zero => simp [nextt_zero,embed_config,unpack,phase]
    | succ t ih =>
      rw [nextt_succ,next_apply,ih,ih,ih]
      have next : phase t + 1 = phase (t+1) := Fin.ext (Nat.add_mod t 1 q).symm
      simp only [unpack,next]
      by_cases h : q ∣ t+1
      · have eq : phase (t+1) = 0 := Fin.ext (Nat.mod_eq_zero_of_dvd h)
        rw [ite_eq_left eq,Nat.succ_div_of_dvd h,
          show p+1+↑(t/q) = p+↑(t/q+1:ℕ) by omega]
      · have ne : phase (t+1) ≠ 0 :=
          fun eq => h (Nat.dvd_of_mod_eq_zero (congrArg Fin.val eq))
        rw [ite_eq_right ne,Nat.succ_div_of_not_dvd h]
  simp only [CArtTransducer.advice,trace_rt,List.getElem_map,List.getElem_range,
    trace_eq_comp,comp_apply,state,zero_add,word_to_config_natcast_eq
      ((Nat.div_le_self i q).trans_lt hi)]
  rfl

noncomputable def fromCut (b : Band) (C : CArtTransducer α (Option (Block q Γ))) :
    Advice α (Option Γ) :=
  (prefixTransform b.selector.lengths (row C) none).compose (unpack q Γ).advice

theorem fromCut_pipeline (b : Band) (C : CArtTransducer α (Option (Block q Γ))) :
    CutPipeline fields (fromCut b C) :=
  .comp (.job b ⟨freeze C,fun _ => rfl⟩ none)
    (.two ⟨_,ca_to_two_stage_advice_eq (unpack q Γ)⟩)

omit [Alphabet α] in
theorem fromCut_at (b : Band) (C : CArtTransducer α (Option (Block q Γ))) (w : Word α)
    (i : ℕ) (hi : i < w.length) :
    (fromCut b C w)[i]'(by simpa using hi) =
      if i/q < b.selector.lengths w.length then
        (C.comp w (b.selector.lengths w.length-1-i/q) (↑(i/q):ℤ)).bind
          (· ⟨i%q,Nat.mod_lt _ (NeZero.pos _)⟩)
      else none := by
  let v := prefixTransform b.selector.lengths (row C) none w
  change ((unpack q Γ).advice v)[i]'(by simpa only [v,advice_len] using hi) = _
  rw [unpack_at v i (by simpa only [v,advice_len] using hi)]
  split
  next hp => rw [row_at C b none w _ hp]
  next hp =>
    have h := prefixTransform_getElem?_spec b.selector.lengths (row C) none w (i/q)
      ((Nat.div_le_self _ _).trans_lt hi)
    rw [ite_eq_right hp,List.getElem?_eq_getElem
      (by rw [advice_len]; exact (Nat.div_le_self _ _).trans_lt hi)] at h
    rw [Option.some.inj h]
    rfl

def ray (q κ : ℕ) [NeZero q] (hq : 2 ≤ q) (hκ : q ≤ κ)
    (α : Type) [Alphabet α] : RealizableHorizon α (fun _ => True) where
  time _ p := κ+(q-1)*p
  clock := (Normalize.raw q κ hq α).map_project Option.isSome
  fires w _ hne t p := by
    rw [comp_of_map_project,Normalize.raw_spec κ hq hκ w hne]
    split <;> simp_all

theorem on_ray (hq : 2 ≤ q) (hκ : q ≤ κ) (C : CArtTransducer α (Fin q → Γ)) :
    Nonempty (readout q (ray q κ hq hκ α) C).IsTwoStageAdvice := by
  have global : (readout q (ray q κ hq hκ α) C).IsGlobalPacketReadout :=
    ⟨_,PacketReadoutMachine.contractOfHorizon q κ (ray q κ hq hκ α) C
      ⟨hq,hκ,fun _ _ _ _ hp => Nat.add_le_add_left (Nat.mul_le_mul_left _ hp.le) _⟩,
      fun _ _ => rfl⟩
  obtain ⟨bound,weak⟩ := Advice.isGlobalPacketReadout_iff_boundedAnticipation_and_weak_rt_closed.mp global
  exact bound.weak_iff_twoStage.mp weak

/-- A fixed decoder for every prepared input on which each packet either
meets the diagonal or fires strictly inside the selected prefix cone. -/
theorem decode (b : Band) (hq : 2 ≤ q) (hκ : q ≤ κ)
    (C : CArtTransducer α (Option (Block q Γ))) :
    ∃ B : Advice α Γ, CutPipeline fields B ∧
      ∀ (w : Word α) (y : Word Γ), y.length = w.length →
      (∀ i : ℕ, i < w.length → ∃ (τ : ℕ) (block : Block q Γ),
        (τ ≤ κ+(q-1)*(i/q) ∨ i/q+τ < b.selector.lengths w.length) ∧
        block ⟨i%q,Nat.mod_lt _ (NeZero.pos _)⟩ = y[i]? ∧
        ∀ t, C.comp w t (↑(i/q) : ℤ) = if t = τ then some block else none) →
      B w = y := by
  let held : CArtTransducer α (Option (Block q Γ)) :=
    { PacketJoin.C C C with project := fun s => s.latch1 }
  let live := readout q (ray q κ hq hκ α) (held.map_project (·.getD (fun _ => none)))
  let saved := fromCut b held
  let choose := fun x : Option Γ × Option Γ => x.1.getD (x.2.getD default)
  have left : CutPipeline fields live := .two (on_ray hq hκ _).some
  refine ⟨_,(left.zip (fromCut_pipeline b held)).map choose,?_⟩
  intro w y len emits
  apply List.ext_getElem (by simp [len])
  intro i _ hy
  have hi : i < w.length := by omega
  obtain ⟨τ,block,budget,entry,event⟩ := emits i hi
  rw [List.getElem?_eq_getElem hy] at entry
  let p := i/q
  have latched (t) : held.comp w t p = if τ ≤ t then some block else none :=
    PacketJoin.latch1_spec_at C C (word_to_config w) p τ block event t
  simp only [Advice.map_apply,Advice.zip_apply,List.getElem_map,List.getElem_zip,
    live,readout_getElem _ _ _ _ _ hi,comp_of_map_project]
  change choose (((held.comp w (κ+(q-1)*p) p).getD (fun _ => none))
    ⟨i%q,Nat.mod_lt _ (NeZero.pos _)⟩,(saved w)[i]'(by simp [hi])) = _
  rw [latched]
  split
  · simp [choose,entry]
  next late =>
    have early := budget.resolve_left late
    have hp : p < b.selector.lengths w.length := by dsimp [p]; omega
    rw [fromCut_at b held w i hi,ite_eq_left hp,latched,ite_eq_left (by omega)]
    simp [choose,entry]

def outer (D : ℕ) : Band := ⟨2*D,2*D+1,2*D+2,by omega,by omega⟩

theorem inside {D n i : ℕ} (hn : (outer D).grid.start ≤ n) (early : (D+1)*i ≤ D*n) :
    i < (outer D).selector.lengths n := by
  have cut := ((outer D).grid_contains hn).1
  change 2*D*n < (2*D+2)*((outer D).selector.lengths n) at cut
  apply Nat.lt_of_mul_lt_mul_left (a := 2*D+2)
  nlinarith only [cut,early]

end RTCut

/-- For late packets a constant diagonal delay is free. The remaining
packets may depend on any fixed proper fraction of the prepared word. -/
theorem CutPipeline.readout {prepare : Advice α β} (h : CutPipeline fields prepare)
    {machine : PacketReadoutMachine β Γ} {valid : Word β → Prop}
    (c : machine.RTContractOn valid) (D N : ℕ)
    (ok : ∀ w, N ≤ w.length → valid (prepare w))
    (margin : ∀ w, N ≤ w.length → ∀ p < packetCount machine.width w.length,
      c.time (prepare w) p ≤ c.startup+(machine.width-1)*p ∨
      (D+1)*(p+c.time (prepare w) p) ≤ D*w.length) :
    CutPipeline fields (prepare.compose c.readout) := by
  let b := RTCut.outer D
  let C := machine.events.map_project (Option.map fun block j => some (block j))
  obtain ⟨B,core,spec⟩ := RTCut.decode (fields := fields) b machine.width_ge_two
    c.startup_ge_width C
  apply (h.comp core).of_eventual (N+b.grid.start)
  intro w hn
  apply spec (prepare w) (c.readout (prepare w)) (advice_len ..)
  intro i hi
  have ne := List.ne_nil_of_length_pos (show 0 < (prepare w).length by omega)
  let p := i / machine.width
  have len := advice_len prepare w
  have inside : p < packetCount machine.width w.length := by
    rw [← len,Normalize.position_lt_count _ ne]
    exact (Nat.mul_div_le _ _).trans_lt hi
  refine ⟨c.time (prepare w) p,fun j => some
    (machine.data.comp (prepare w) (c.time (prepare w) p) (p : ℤ) j),?_,?_,?_⟩
  · rcases margin w (by omega) _ inside with fast | early
    · exact .inl fast
    right
    rw [len]
    exact RTCut.inside (show b.grid.start ≤ w.length by omega) early
  · rw [List.getElem?_eq_getElem (by simpa using hi),c.readout_getElem _ _ hi]
  · intro t
    rw [comp_of_map_project,c.events_spec _ (ok w (by omega)) ne]
    split <;> rfl

variable {f : Band} {s : Selector f}

omit [Alphabet α] [Alphabet Γ] in
/-- Above the diagonal, strict headroom bounds the *whole cone*, including
the packet position and both sources of additive rounding. -/
private theorem Bent.margin (e : Bent s A) :
    ∃ D N : ℕ, ∀ n ≥ N, ∀ p τ, τ ≤ e.cut n p →
      τ ≤ e.κ+(e.q-1)*p ∨ (D+1)*(p+τ) ≤ D*n := by
  obtain ⟨N,band⟩ := s.inBand
  let D := (e.q-1)*f.den
  let K := D*e.κ+f.den*e.d*e.q
  refine ⟨D,N+(D+1)*K,?_⟩
  intro n hn p τ le
  have hq := e.width
  have slack : e.d*f.upper+1 ≤ D := e.slack
  have pos : 0 < D := by omega
  let m := s.lengths n
  let U := e.d*packetCount e.q m
  change τ ≤ e.κ+max ((e.q-1)*p) U at le
  by_cases fast : τ ≤ e.κ+(e.q-1)*p
  · exact .inl fast
  right
  have round : e.q*packetCount e.q m ≤ m+e.q := by
    by_cases zero : m = 0
    · simp [packetCount,zero]
    rw [packetCount_of_pos _ _ (by omega),Nat.mul_add_one]
    have := Nat.mul_div_le (m-1) e.q
    omega
  have bound : f.den*(e.q*U) ≤ e.d*f.upper*n+f.den*e.d*e.q := by
    have top : f.den*m ≤ f.upper*n := (band n (by omega)).2.le
    dsimp only [U]
    nlinarith only [Nat.mul_le_mul_left (f.den*e.d) round,Nat.mul_le_mul_left e.d top]
  have reach : (e.q-1)*(p+τ) ≤ (e.q-1)*e.κ+e.q*U := by
    have wait : τ ≤ e.κ+U := by omega
    have early : (e.q-1)*p ≤ U := by omega
    have eq : e.q*U = (e.q-1)*U+U := by
      rw [← Nat.succ_mul,show (e.q-1).succ = e.q by omega]
    rw [eq,Nat.mul_add]
    have := Nat.mul_le_mul_left (e.q-1) wait
    rw [Nat.mul_add] at this
    omega
  have cost : D*(p+τ) ≤ K+e.d*f.upper*n := by
    dsimp only [K,D]
    nlinarith only [Nat.mul_le_mul_left f.den reach,bound]
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [Nat.mul_le_mul_left (D+1) cost,
    Nat.mul_le_mul_left (D+1) (Nat.mul_le_mul_right n slack),
    show (D+1)*K ≤ n by omega]

theorem Bent.cutPipeline (e : Bent s A)
    (marker : CutPipeline fields (endpoint s.lengths α)) : CutPipeline fields A := by
  obtain ⟨D,N,bound⟩ := e.margin
  let b := RTCut.outer D
  obtain ⟨B,core,spec⟩ := RTCut.decode (fields := fields) b e.width e.startup e.source
  apply (marker.retain.comp core).of_eventual (N+b.grid.start+e.cutoff+1)
  intro w hw
  have len : ((endpoint s.lengths α).annotate w).length = w.length := by simp [Advice.annotate]
  apply spec ((endpoint s.lengths α).annotate w) (A w) (by rw [advice_len,len])
  obtain ⟨release,window,emits⟩ := e.packets w (by omega)
    (List.ne_nil_of_length_pos (by omega))
  intro i hi
  let p := i/e.q
  refine ⟨release p,SpeedupKx.compress e.q (word_to_config (A w)) (p : ℤ),?_,?_,
    fun t => emits t p⟩
  · rw [len]
    exact (bound w.length (by omega) p (release p) (window p).2).imp_right
      (RTCut.inside (show b.grid.start ≤ w.length by omega))
  · change word_to_config (A w) ((p:ℤ)*e.q+↑(i%e.q)) = _
    have hin : i < (A w).length := by rw [advice_len]; omega
    rw [show (p:ℤ)*e.q+↑(i%e.q) = (i:ℤ) by exact_mod_cast Nat.div_add_mod' i e.q,
      word_to_config_natcast_eq hin,List.getElem?_eq_getElem hin]

theorem Stages.cutPipeline {k : ℕ} (h : Stages k A) : CutPipeline fields A := by
  induction h with
  | single layer =>
    cases layer with
    | @scan _ _ _ e M =>
      let T := TwoStageAdvice.mk _ (ca_trace_id_word _) M
      have eq : T.advice = M.advice := by
        apply advice_eq_iff
        simp [T,TwoStageAdvice.advice,FiniteStateTransducer.advice]
      exact (e.cutPipeline (.two (Grid.markerTwoStage _ _))).comp (.two ⟨T,eq⟩)
  | comp _ _ a b => exact a.comp b
  | zip _ _ a b => exact a.zip b

/-- Without fields, replacing every bent source by spatial RT prefix jobs
and two-stage transformations preserves exactly the finite pipeline class. -/
theorem finiteStage_iff_rtCuts : A ∈ finiteStageAdvices α Γ ↔ CutPipeline false A := by
  refine ⟨fun ⟨_,h⟩ => h.cutPipeline,fun h => ?_⟩
  induction h with
  | two h => exact ⟨1,.single (twoStage_subset_singleStageAt ⟨1,2,4,by decide,by decide⟩ ⟨h⟩)⟩
  | job b h z => exact ⟨1,.single (prefixLT b h.toLtAdvice z).singleStage⟩
  | restart no => contradiction
  | comp _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    exact ⟨_,.comp ha hb⟩
  | zip _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    exact ⟨_,.zip ha hb⟩

theorem CutPipeline.each (h : CutPipeline fields A) : CutPipeline true (Fields.each A) := by
  induction h with
  | two h =>
    rw [← h.spec]
    exact .two (Fields.each_twoStage _)
  | job b h z => exact .restart rfl b h z
  | @restart α _ _ _ _ _ b h z =>
    rw [Fields.each_each]
    have raw : (Advice.identity ((α × Bool) × Bool)).is_cart_advice :=
      ⟨ca_trace_id_word _,advice_eq_iff ca_trace_id_scan_temporal⟩
    exact ((CutPipeline.two raw.is_two_stage).map Fields.merge).comp (.restart rfl b h z)
  | comp _ _ a b =>
    rw [Fields.each_comp]
    exact (a.zip (.two (Fields.starts_cart _).is_two_stage)).comp b
  | zip _ _ a b => rw [Fields.each_zip]; exact a.zip b

/-- LT jobs, arbitrary bent sources and nested fields require no further
primitives beyond two-stage maps and restarted spatial RT cuts. -/
theorem restartable_iff_rtCuts : WithRestarts A ↔ CutPipeline true A := by
  constructor
  · intro h
    induction h with
    | old h => exact h.choose_spec.cutPipeline
    | @restart _ _ _ _ _ b h =>
      exact (finiteStage_iff_rtCuts.mp (prefixLT_subset_finiteStage b h)).each
    | comp _ _ a b => exact a.comp b
    | zip _ _ a b => exact a.zip b
  · intro h
    induction h with
    | two h => exact .twoStage h
    | job b h z => exact .old ⟨1,.single (prefixLT b h.toLtAdvice z).singleStage⟩
    | restart _ b h z => exact .restart (b := b) ⟨_,z,⟨h.toLtAdvice⟩,rfl⟩
    | comp _ _ a b => exact a.comp b
    | zip _ _ a b => exact a.zip b

/-- One can restart a *whole program*, including its cuts, scans,
compositions, parallel tracks and any existing field restarts. -/
theorem WithRestarts.each (h : WithRestarts A) : WithRestarts (Fields.each A) :=
  restartable_iff_rtCuts.mpr (restartable_iff_rtCuts.mp h).each

end CellularAutomata.Fractional
