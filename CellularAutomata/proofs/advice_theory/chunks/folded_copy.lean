import CellularAutomata.proofs.advice_theory.chunks.packed_iff
import CellularAutomata.proofs.advice_theory.chunks.binary_menu

/-!
# Two predictions with no slack

On checked copies, fold the first half of the answer backwards onto
the second. Until a padding slot is visible the answer is blank; after
that the packed prefix determines the entire valid word. This gives
at most two possible answers on *every* prefix, including invalid inputs.

To preserve strong closure we must fold without assuming a middle
marker. The last nonempty pair reflects the right-moving answer stream.
A full pair waits one tick, a half pair reflects immediately.
-/

namespace CellularAutomata.Chunks.PackedCopy

open CellAutomaton Fractional

variable {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}

private def foldRight (β : Type) : Advice β (Option (β × β)) where
  f w := w.mapIdx fun i x =>
    if 2*i+1 < w.length then none else w[w.length-1-i]?.map (x,·)

noncomputable def folded (A : Advice α β) := guard (A.compose (foldRight β))

omit [Alphabet α] in
theorem folded_menu (A : Advice α β) : (folded A).HasPrefixMenu 2 0 := by
  classical
  intro p
  let blank := List.replicate p.length (none : Option (β × β))
  let yes := (foldRight β (A (unpackPrefix p))).take p.length
  refine ⟨{blank,yes},(Finset.card_insert_le ..).trans (by simp),fun s => ?_⟩
  suffices (folded A (p ++ s)).take p.length ∈ ({blank,yes} : Finset _) from
    ⟨_,this,List.take_prefix ..,by simp⟩
  rw [Finset.mem_insert,Finset.mem_singleton]
  by_cases ok : Valid (p ++ s)
  · let w := (p ++ s).map Prod.fst
    simp only [folded,guard,ite_eq_left ok,Advice.compose,Function.comp_apply]
    change (foldRight β (A w)).take _ = _ ∨ (foldRight β (A w)).take _ = _
    by_cases full : 2*p.length ≤ w.length
    · left
      apply List.ext_getElem (by simp [blank,w])
      intro i _ hi
      have le : i < p.length := by simpa [blank] using hi
      simp only [List.getElem_take,foldRight,List.getElem_mapIdx,advice_len,
        ite_eq_left (show 2*i+1 < w.length by omega),blank,List.getElem_replicate]
    right
    unfold yes
    rw [unpackPrefix_eq ok,List.take_of_length_le (not_le.mp full).le]
  left
  simp [folded,guard,ok,blank,show (default : Option (β × β)) = none from rfl]

private abbrev Letter (α β : Type) := Tape α × Option β

private def source (x : Letter α β) : Option Bool :=
  x.1.2.1.map fun _ => x.1.2.2.isSome

private abbrev State (β : Type) := Option Bool × Option β × Option β × Option β

private def send (q : State β) :=
  q.2.2.2.or (q.1.bind fun wait => if wait then q.2.2.1 else q.2.1)

private def mirror (α β : Type) [Alphabet β] : CArtTransducer (Letter α β) (Option β) where
  Q := State β
  embed x := (x.bind source,x.bind Prod.snd,none,none)
  δ l m r := (m.1,l.2.1,m.2.1,send r)
  project := send

omit [Alphabet α] in
private theorem reflected (v : Word (Letter α β)) (p t : ℕ) (d : Bool) (b : β)
    (here : v[p]?.bind source = some d)
    (last : ∀ i, p < i → v[i]?.bind source = none)
    (le : t ≤ p) (value : v[p-t]?.bind Prod.snd = some b) :
    (mirror α β).trace v (t+d.toNat+p) = some b := by
  let C := mirror α β
  have flag (s i : ℕ) : (C.nextt v s i).1 = v[i]?.bind source := by
    induction s with
    | zero => rw [nextt_zero,embed_config_apply,config_at];rfl
    | succ s ih => rw [nextt_succ,next_apply];exact ih
  have data (s : ℕ) (i : ℤ) :
      (C.nextt v s i).2.1 = (word_to_config v (i-s)).bind Prod.snd := by
    induction s generalizing i with
    | zero => rw [Nat.cast_zero,sub_zero];rfl
    | succ s ih =>
      rw [nextt_succ,next_apply,show i-↑(s+1 : ℕ) = i-1-s by omega]
      exact ih (i-1)
  have quiet (s i : ℕ) (hi : p ≤ i) : (C.nextt v s i).2.2.2 = none := by
    induction s generalizing i with
    | zero => rfl
    | succ s ih =>
      rw [nextt_succ,next_apply]
      change send (C.nextt v s (↑i+1)) = none
      rw [← Nat.cast_succ,send,ih _ (by omega),flag,last _ (by omega)]
      rfl
  have signal : send (C.nextt v (t+d.toNat) p) = some b := by
    rw [send,quiet _ _ le_rfl,flag,here]
    have at_p := data t p
    rw [← Nat.cast_sub le,config_at,value] at at_p
    cases d with
    | false => exact at_p
    | true =>
      change (C.nextt v (t+1) p).2.2.1 = _
      rw [nextt_succ,next_apply]
      exact at_p
  have relay (k : ℕ) (hk : k ≤ p) : send (C.nextt v (t+d.toNat+k) (↑p-k)) = some b := by
    induction k with
    | zero => simpa using signal
    | succ k ih =>
      rw [← Nat.add_assoc,send,nextt_succ,next_apply]
      change (send (C.nextt v (t+d.toNat+k) (↑p-↑(k+1 : ℕ)+1))).or _ = _
      rw [show (↑p:ℤ)-↑(k+1 : ℕ)+1 = ↑p-k by omega,ih (by omega)]
      rfl
  change send (C.nextt v (t+d.toNat+p) 0) = _
  simpa only [sub_self] using relay p le_rfl

private def read (x : Letter α β × Option β) :=
  if x.1.1.2.2.isSome then none else x.1.2.bind fun b => x.2.map (b,·)

private def turn (α β : Type) [Alphabet α] [Alphabet β] :=
  (mirror α β).advice.retainInput.map read

private theorem turns : CutPipeline false (turn α β) :=
  (CutPipeline.two (A := (mirror α β).advice)
    ⟨_,ca_to_two_stage_advice_eq _⟩).retain.map read

private theorem turn_copy (w : Word α) (y : Word β) (len : y.length = w.length) :
    turn α β (copy α w ⨂ y.map some) = foldRight β y := by
  let v := copy α w ⨂ y.map some
  have size : v.length = w.length := by simp [v,len]
  have entry (j : ℕ) (hj : j < v.length) :
      v[j] = ((w[j]'(by omega),w[2*j]?,w[2*j+1]?),some (y[j]'(by omega))) := by
    simp [v,copy,Advice.compress2]
  have flag (j : ℕ) : v[j]?.bind source =
      if 2*j < w.length then some (decide (2*j+1 < w.length)) else none := by
    by_cases hj : j < v.length
    · rw [List.getElem?_eq_getElem hj,entry]
      by_cases h : 2*j < w.length
      · simp [source,h]
        apply Bool.eq_iff_iff.mpr
        simp
      simp [source,h]
    rw [List.getElem?_eq_none (by omega),ite_eq_right (by omega)]
    rfl
  change ((mirror α β).advice.retainInput v).map read = _
  apply List.ext_getElem (by simp [size,len])
  intro i hi _
  have inside : i < v.length := by simpa using hi
  simp only [List.getElem_map,Advice.retainInput_apply,List.getElem_zip,entry,
    foldRight,List.getElem_mapIdx,read,isSome_getElem?,len]
  by_cases early : 2*i+1 < w.length
  · simp [early]
  rw [ite_eq_right early,ite_eq_right early]
  let p := (w.length-1)/2
  let d := decide (2*p+1 < w.length)
  let t := i-p-d.toNat
  have parity : w.length = 2*p+1+d.toNat := by
    by_cases full : 2*p+1 < w.length <;> simp only [d,full,decide_true,decide_false,
      Bool.toNat_true,Bool.toNat_false] <;> unfold p at * <;> omega
  have hit : (mirror α β).trace v i = some (y[w.length-1-i]'(by omega)) := by
    have time : t+d.toNat+p = i := by unfold t;omega
    conv_lhs => rw [← time]
    apply reflected v p t d
    · rw [flag,ite_eq_left (by omega)]
    · intro j hj
      rw [flag,ite_eq_right (by omega)]
    · unfold t;omega
    · rw [show p-t = w.length-1-i by unfold t;omega,List.getElem?_eq_getElem (by omega),entry]
      rfl
  simp only [CArtTransducer.advice,trace_rt,List.getElem_map,List.getElem_range,hit,
    List.getElem?_eq_getElem (show w.length-1-i < y.length by omega)]
  rfl

private theorem folded_eq (A : Advice α β) :
    folded A = (guard (A.map some)).retainInput.compose (turn α β) := by
  classical
  apply advice_eq_iff
  funext v
  by_cases ok : Valid v
  · have good := turn_copy (v.map Prod.fst) (A (v.map Prod.fst)) (by simp)
    rw [valid_eq ok] at good
    simpa only [folded,guard,Advice.compose,Function.comp_apply,Advice.retainInput_apply,
      Advice.map_apply,ite_eq_left ok] using good.symm
  simp only [folded,guard,Advice.compose,Function.comp_apply,Advice.retainInput_apply,
    ite_eq_right ok,turn,Advice.map_apply]
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_replicate,List.getElem_map,List.getElem_zip,read]
  split <;> rfl

theorem folded_closed (h : A.rt_closed) : Nonempty (folded A).rt_closed := by
  rw [folded_eq]
  have marked : (A.map some).rt_closed :=
    Advice.rt_closed_compose_rt_closed _ _ h (UniformLocal.letterwise_simulatable some).toRtClosed
  exact ⟨Advice.rt_closed_compose_rt_closed _ _ (Advice.rt_closed_retainInput _ (closed marked).some)
    (finiteStage_subset_uniform (finiteStage_iff_rtCuts.mpr turns)).toRtClosed⟩

theorem folded_finite (a : A.IsLtAdvice) : folded A ∈ finiteStageAdvices (Tape α) (Option (β × β)) := by
  rw [folded_eq]
  have marked : (A.map some).IsLtAdvice := ⟨a.c,a.witness.map some⟩
  exact finiteStage_iff_rtCuts.mpr ((finiteStage_iff_rtCuts.mp (finite marked)).retain.comp turns)

private def restore (x : Option (β × β) × Option (β × β)) :=
  x.1.elim (x.2.elim default Prod.snd) Prod.fst

private def unfoldRight (β : Type) [Alphabet β] :=
  ((Advice.identity (Option (β × β))).zip (Advice.rev _)).map restore

omit [Alphabet α] in
private theorem unroll (A : Advice α β) :
    (A.compose (foldRight β)).compose (unfoldRight β) = A := by
  apply advice_eq_iff
  funext w
  change unfoldRight β (foldRight β (A w)) = _
  generalize A w = y
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [unfoldRight,Advice.map_apply,List.getElem_map,Advice.zip_apply,List.getElem_zip,
    Advice.identity_apply,Advice.rev,List.getElem_reverse,foldRight,List.length_mapIdx,
    List.getElem_mapIdx,restore]
  have rev : y.length-1-i < y.length := by omega
  simp only [show y.length-1-(y.length-1-i) = i by omega,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem rev]
  split_ifs <;> first | rfl | omega

private noncomputable def unfold_time {d : ℕ} (h : (folded A).IsTimeAdvice (fun n => d*n)) :
    A.IsTimeAdvice (fun n => (d+2)*n) := by
  have decode : (unfoldRight β).IsNTimeAdvice :=
    ((Advice.identity_isTimeAdvice _).zip Separation.reverseAtN).map restore
  have run := Spatial.sequence (recover_time h) decode
  rw [unroll,show (fun n : ℕ => (d+1)*n+n) = (fun n => (d+2)*n) by funext n;ring] at run
  exact run

theorem folded_spatial (h : (folded A).IsChunked) :
    Nonempty (A.IsTimeAdvice (fun n => 7*n)) :=
  ⟨unfold_time h.spatial.some⟩

theorem folded_chunked_iff_lt : (folded A).IsChunked ↔ Nonempty A.IsLtAdvice :=
  ⟨fun h => ⟨Spatial.linear (folded_spatial h).some⟩,
    fun ⟨a⟩ => restartable_iff_chunked.mp (.old (folded_finite a))⟩

theorem folded_lt_iff_lt : Nonempty (folded A).IsLtAdvice ↔ Nonempty A.IsLtAdvice :=
  ⟨fun ⟨h⟩ => ⟨Spatial.linear (unfold_time (Spatial.snapshot h le_rfl))⟩,
    fun h => (folded_chunked_iff_lt.mpr h).lt⟩

end CellularAutomata.Chunks.PackedCopy

namespace CellularAutomata.Advice

open Chunks.PackedCopy

/-- The two-entry binary case alone would solve the spatial LT question
on all finite alphabets. The conclusion of the hypothesis does not
prescribe any particular chunk width. -/
theorem spatial_of_binary_two_converse
    (claim : ∀ B : Advice Bool Bool, B.rt_closed → B.HasPrefixMenu 2 0 → B.IsChunked)
    {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β} (cl : A.rt_closed) :
    Nonempty (A.IsTimeAdvice (fun n => 7*n)) :=
  folded_spatial ((zero_slack_converse_iff_binary 2).mpr claim _ _ _
    (folded_closed cl).some (folded_menu A))

end CellularAutomata.Advice
