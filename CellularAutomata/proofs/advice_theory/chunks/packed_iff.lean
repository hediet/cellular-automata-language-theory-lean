import CellularAutomata.proofs.advice_theory.chunks.packed_copy
import CellularAutomata.proofs.advice_theory.pair_coding.words

/-!
# Spatial LT is exactly chunked advice on checked packed copies

Once a fractional cut passes halfway, its packed track contains the
entire input, even for odd lengths. Simulate the stable LT producer on
that prefix in groups of two. An ordinary two-stage readout can unpack
the result. Short exceptions and the validity check use no restarts.
-/

namespace CellularAutomata.Chunks.PackedCopy

open CellAutomaton Compress2Sim Fractional LocalHorizon MarkedPrefix LT

variable {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}

theorem valid_eq {v : Word (Tape α)} (h : Valid v) : copy α (v.map Prod.fst) = v := by
  let w := v.map Prod.fst
  have same : (copy α w).map Prod.fst = w := List.map_fst_zip (by simp)
  have pairs : (copy α w).map Prod.snd = v.map Prod.snd := by
    apply PairCoding.expand_injective
    rw [valid_copy,same,h,advice_len,show w.length = v.length from List.length_map _]
  have zip (u : Word (Tape α)) : u.map Prod.fst ⨂ u.map Prod.snd = u := by
    simpa only [List.unzip_eq_map] using List.zip_unzip u
  rw [← zip (copy α w),same,pairs]
  exact zip v

private theorem seed (w : Word α) (m : ℕ) (wide : w.length ≤ 2*m) (p : ℤ) :
    extract2 (word_to_config ((copy α w).take m) p) =
      SpeedupKx.compress 2 (word_to_config w) p := by
  by_cases before : p < (m:ℤ)
  · rw [← extract2_word_to_config_eq_compress2]
    change extract2 _ = extract2 (word_to_config (copy α w) p)
    by_cases pos : 0 ≤ p
    · lift p to ℕ using pos
      rw [config_at,config_at,List.getElem?_take_of_lt (by omega)]
    simp [word_to_config,pos]
  have len : ((copy α w).take m).length ≤ m := List.length_take_le ..
  rw [word_to_config_apply,dite_eq_right (by omega)]
  funext j
  change none = word_to_config w (p*2+j.val)
  rw [word_to_config_apply,dite_eq_right (by omega)]

private abbrev machine (a : A.IsLtAdvice) :=
  packedProducer 2 (StableTransform.C a)

private def run (a : A.IsLtAdvice) : CArtTransducer (Tape α) (Fin 2 → β) :=
  ((machine a).C.map_embed extract2).map_project (fun packet j => (packet j).getD default)

private def row (a : A.IsLtAdvice) : Advice (Tape α) (Fin 2 → β) :=
  ⟨fun v => (List.range v.length).map fun i : ℕ => (run a).comp v (a.c*v.length) i,by simp⟩

private theorem at_lane (a : A.IsLtAdvice) (w : Word α) (m : ℕ)
    (wide : w.length ≤ 2*m) (i : ℕ) (hi : i < w.length) :
    let v := (copy α w).take m
    (run a).comp v (a.c*m) (↑(i/2):ℤ) ⟨i%2,by omega⟩ = (A w)[i]'(by simpa using hi) := by
  let v := (copy α w).take m
  let j : Fin 2 := ⟨i%2,by omega⟩
  let S := machine a
  have initial : embed_config (C := S.C.map_embed extract2) (word_to_config v) =
      embed_config (C := S.C) (SpeedupKx.compress 2 (word_to_config w)) := by
    funext p
    exact congrArg S.C.embed (seed w m wide p)
  change ((S.C.comp (embed_config (C := S.C.map_embed extract2) (word_to_config v))
    (a.c*m) (↑(i/2):ℤ) j)).getD default = _
  rw [initial,S.spec]
  change ((StableTransform.C a).comp w (2*(a.c*m)) (↑(i/2:ℕ)*2+j.val)).getD default = _
  have enough := Nat.mul_le_mul_left a.c wide
  rw [Nat.mul_left_comm] at enough
  rw [Spatial.ready a w _ enough,show (↑(i/2:ℕ):ℤ)*2+j.val = i by dsimp [j];omega,
    word_to_config_natcast_eq (by simpa using hi)]
  rfl

private def reader (β : Type) [Alphabet β] : CArtTransducer (Fin 2 → β) (Fin 2 → β) :=
  (idCA _).map_project (·.getD default)

private def decode (β : Type) [Alphabet β] :=
  readout 2 (RTCut.ray 2 2 le_rfl le_rfl _) (reader β)

private def job (l : BoundedSelector) (a : A.IsLtAdvice) :=
  (prefixTransform l (row a) default).compose (decode β)

private theorem job_copy (l : BoundedSelector) (a : A.IsLtAdvice) (w : Word α)
    (wide : w.length ≤ 2*l w.length) : job l a (copy α w) = A w := by
  let y := prefixTransform l (row a) default (copy α w)
  have len : y.length = w.length := by simp only [y,advice_len]
  apply List.ext_getElem (by simp)
  intro i _ hi
  have inside : i < w.length := by simpa using hi
  have room : w.length ≤ 2*l (copy α w).length := by rwa [advice_len]
  change (decode β y)[i]'(by simp [len,inside]) = _
  rw [decode,readout_getElem _ _ _ _ _ (by omega),reader,comp_of_map_project,idCA.comp_spec]
  change (word_to_config y (↑(i/2):ℤ)).getD default ⟨i%2,by omega⟩ = _
  rw [word_to_config_natcast_eq (by omega)]
  change (y[i/2]'(by omega)) ⟨i%2,by omega⟩ = _
  simp only [y,prefixTransform_apply]
  rw [List.getElem_append_left (by rw [advice_len,selectedPrefix_length];omega)]
  simp only [row,List.getElem_map,List.getElem_range,selectedPrefix_length]
  exact at_lane a w _ room i inside

theorem finite (a : A.IsLtAdvice) : guard A ∈ finiteStageAdvices (Tape α) β := by
  classical
  let b : Band := ⟨2,3,4,by decide,by decide⟩
  obtain ⟨N,hn⟩ := b.selector.inBand
  let B := job b.selector.lengths a
  have lt : (row a).IsLtAdvice :=
    Spatial.linear (d := a.c) ⟨run a,fun _ => rfl⟩
  have stages : CutPipeline false B :=
    (finiteStage_iff_rtCuts.mp (prefixLT_subset_finiteStage b
      ⟨_,_,⟨lt⟩,rfl⟩)).comp (.two (RTCut.on_ray le_rfl le_rfl (reader β)).some)
  let L : Language (Tape α) := {v | Valid v}
  have check : CutPipeline false (Advice.broadcastLanguage L) :=
    .two (Advice.broadcastLanguage_two_stage_of_language_rt L (MenuTests.Test.iff_rt.mp valid_rt))
  let choose := fun x : Bool × β => if x.1 then x.2 else default
  apply finiteStage_iff_rtCuts.mpr
  apply ((check.zip stages).map choose).of_eventual N
  intro v large
  have iff : v ∈ L ↔ Valid v := Iff.rfl
  apply List.ext_getElem (by simp)
  intro i _ _
  by_cases ok : Valid v
  · have wide : v.length ≤ 2*b.selector.lengths v.length := by
      have : 2*v.length < 4*b.selector.lengths v.length := (hn _ large).1
      omega
    have eq : B v = A (v.map Prod.fst) := by
      have out := job_copy b.selector.lengths a (v.map Prod.fst) (by simpa using wide)
      rwa [valid_eq ok] at out
    simp [choose,Advice.broadcastLanguage,iff,ok,guard,eq]
  simp [choose,Advice.broadcastLanguage,iff,ok,guard]

theorem chunked_iff_lt : (guard A).IsChunked ↔ Nonempty A.IsLtAdvice :=
  ⟨fun h => ⟨Spatial.linear (spatial h).some⟩,
    fun ⟨a⟩ => restartable_iff_chunked.mp (.old (finite a))⟩

theorem finite_iff_lt :
    guard A ∈ finiteStageAdvices (Tape α) β ↔ Nonempty A.IsLtAdvice :=
  ⟨fun h => chunked_iff_lt.mp (restartable_iff_chunked.mp (.old h)),fun ⟨a⟩ => finite a⟩

theorem copy_closed (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) (α : Type) [Alphabet α] :
    Nonempty (copy α).rt_closed := by
  have comp : (Advice.compress2 α).rt_closed := fun σ _ f =>
    (Advice.weak_rt_closed_of_isNTimeAdvice _ (Advice.compress2_is_n_time_advice.lift f)
      (Separation.collapse_of_binary collapse σ)).some
  exact ⟨(Advice.compress2 α).rt_closed_retainInput comp⟩

end CellularAutomata.Chunks.PackedCopy

namespace CellularAutomata.Advice

open Chunks.PackedCopy

/-- Under language collapse the compressed input is eliminable, and
the checked transducer on that input is unconditionally chunked. -/
theorem IsLtAdvice.closed_of_collapse {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}
    (a : A.IsLtAdvice) (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) : Nonempty A.rt_closed := by
  have use := (chunked_iff_lt.mpr ⟨a⟩).closed_and_menu.1
  rw [← recover A]
  exact ⟨rt_closed_compose_rt_closed _ _ (copy_closed collapse α).some use.some⟩

end CellularAutomata.Advice
