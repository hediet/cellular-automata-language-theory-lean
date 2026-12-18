import CellularAutomata.proofs.advice_theory.chunks.effective_links
import CellularAutomata.proofs.advice_theory.fuel.diagonal

/-!
# Sharp binary bounds for prefix menus

For width `B ≥ 2`, each one emits `B` copies of the parity of the
preceding zeros. A zero changes the parity but emits nothing. Reject
unbalanced expansions by returning blanks. Moving one zero in a suffix
changes an arbitrarily early block, even with the number of ones fixed.

The converse with *matching* width fails at slope zero: the universal
one-shot marker has two predictions but needs more than unit width.
-/

namespace CellularAutomata.Chunks

open MenuTests

namespace Stretch

private def flipOnZero (b x : Bool) := if x then b else !b

private def run (B : ℕ) (b : Bool) : Word Bool → Word Bool
  | [] => []
  | false :: w => run B (!b) w
  | true :: w => List.replicate B b ++ run B b w

def advice (B : ℕ) : Advice Bool Bool where
  f w := if (run B false w).length = w.length then run B false w else List.replicate w.length false
  len w := by split <;> simp_all

private def emit (B : ℕ) (x : Bool × Bool) : Word Bool :=
  if x.1 then List.replicate B x.2 else []

private theorem code (B : ℕ) : ∃ T : TwoStageAdvice Bool (Bool × Bool),
    ∀ w, (T.advice w).flatMap (emit B) = run B false w := by
  obtain ⟨C,ok⟩ := Test.fold flipOnZero false (· = true)
  let flags := advice_prefix_mem_is_two_stage_advice C
  refine ⟨zip_two_stage (ca_to_two_stage (ca_trace_id_word Bool)) flags.witness,fun w => ?_⟩
  let row := fun (b : Bool) (v : Word Bool) =>
    (List.range v.length).map fun i => (v.take (i+1)).foldl flipOnZero b
  have scan (v : Word Bool) (b : Bool) : (v ⨂ row b v).flatMap (emit B) = run B b v := by
    induction v generalizing b with
    | nil => rfl
    | cons x v ih =>
      have step : row b (x :: v) = flipOnZero b x :: row (flipOnZero b x) v := by
        simp [row,List.range_succ_eq_map,List.map_map,Function.comp_def]
      rw [step,List.zip_cons_cons,List.flatMap_cons,ih]
      cases x <;> simp [emit,run,flipOnZero]
  have eq : Advice.prefix_mem C.L w = row false w := by
    simp [Advice.prefix_mem,row,ok]
  rw [zip_spec,ca_to_two_stage_spec,ca_trace_id_scan_temporal,flags.spec,eq]
  exact scan w false

theorem chunks (c : ℕ) : (advice (c+1)).IsChunkedAt c := by
  classical
  obtain ⟨T,runT⟩ := code (c+1)
  have yes : GuessAt (run (c+1) false) c :=
    ⟨_,_,T,emit _,by intro x;unfold emit;split <;> simp,runT⟩
  have no : GuessAt (fun w : Word Bool => List.replicate w.length false) c := by
    refine ⟨_,_,ca_to_two_stage (ca_trace_id_word Bool),fun _ => [false],by simp,?_⟩
    intro w
    rw [← List.map_eq_flatMap,List.map_const',advice_len]
  have check : Test fun w => (run (c+1) false w).length = w.length := by
    refine ((Test.iff_rt.mpr (Balance.length_rt (emit (c+1)))).read
      (two_stage_is_rt_closed T)).congr fun w => ?_
    rw [runT,advice_len]
  unfold Advice.IsChunkedAt
  convert yes.branch no (Test.iff_rt.mp check) using 1
  funext w
  exact if_congr Iff.rfl rfl rfl

private theorem size (B : ℕ) (w : Word Bool) (b : Bool) :
    (run B b w).length ≤ B*w.length := by
  induction w generalizing b with
  | nil => simp [run]
  | cons x w ih =>
    have := ih (!b)
    have := ih b
    cases x <;> simp only [run,List.length_append,List.length_replicate,List.length_cons,
      Nat.mul_succ] <;> omega

private theorem split (B : ℕ) (p s : Word Bool) (b : Bool) :
    run B b (p ++ s) = run B b p ++ run B (p.foldl flipOnZero b) s := by
  induction p generalizing b with
  | nil => rfl
  | cons x p ih => cases x <;> simp [run,ih,flipOnZero]

theorem menu (c : ℕ) : (advice (c+1)).HasPrefixMenu 2 c := by
  intro p
  let on := run (c+1) false p
  let off := List.replicate p.length false
  refine ⟨{on,off},(Finset.card_insert_le ..).trans (by simp),fun s => ?_⟩
  by_cases ok : (run (c+1) false (p ++ s)).length = (p ++ s).length
  · refine ⟨on,by simp,?_,?_⟩
    · simp only [advice,ite_eq_left ok]
      rw [split]
      exact List.prefix_append ..
    rw [split,List.length_append,List.length_append] at ok
    have h := size (c+1) s (p.foldl flipOnZero false)
    rw [Nat.succ_mul] at h
    unfold on
    omega
  refine ⟨off,by simp,?_,by simp [off]⟩
  simp only [advice,ite_eq_right ok]
  simp [off,List.prefix_replicate_iff]

private theorem zeros (B k : ℕ) :
    ∃ b, ∀ s, run B false (List.replicate k false ++ s) = run B b s := by
  have empty (a : Bool) : run B a (List.replicate k false) = [] := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,run,ih]
  exact ⟨(List.replicate k false).foldl flipOnZero false,fun s => by
    rw [split,empty,List.nil_append]⟩

private theorem ones (B i : ℕ) (b : Bool) (v : Word Bool) :
    run B b (List.replicate i true ++ v) = List.replicate (B*i) b ++ run B b v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,run,ih,← List.append_assoc,
      List.replicate_append_replicate,Nat.mul_succ,Nat.add_comm B]

theorem lower (c K : ℕ) : ¬ (advice (c+2)).HasPrefixMenu K c := by
  intro cover
  let B := c+2
  let N := B*K+c+2
  let k := (c+1)*N-1
  let p := List.replicate k false
  let tail := fun i : Fin (K+1) =>
    List.replicate i.val true ++ false :: List.replicate (N-i.val) true
  have pos : 0 < B := by unfold B;omega
  have room : K < N := by unfold N;have := Nat.le_mul_of_pos_left K pos;omega
  have len (i) : (tail i).length = N+1 := by simp [tail];omega
  have total : k+(N+1) = B*N := by
    unfold k B
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    omega
  obtain ⟨b,pass⟩ := zeros B k
  let out := fun i : Fin (K+1) => List.replicate (B*i.val) b ++ List.replicate (B*(N-i.val)) (!b)
  have shows (i) : advice (c+2) (p ++ tail i) = out i := by
    have eq : run B false (p ++ tail i) = out i := by
      unfold p tail
      rw [pass,ones,run]
      have last := ones B (N-i.val) (!b) []
      rw [List.append_nil,run,List.append_nil] at last
      rw [last]
    have balanced : (run B false (p ++ tail i)).length = (p ++ tail i).length := by
      rw [List.length_append,len,show p.length = k by simp [p],total,eq]
      simp only [out,List.length_append,List.length_replicate,← Nat.mul_add,
        Nat.add_sub_of_le (show i.val ≤ N by omega)]
    exact (ite_eq_left balanced).trans eq
  obtain ⟨m,card,hit⟩ := cover p
  choose u hu pre depth using fun i => hit (tail i)
  have long (i) : B*K < (u i).length := by
    have le := depth i
    rw [len,show p.length = k by simp [p],Nat.mul_succ] at le
    unfold k at le
    rw [Nat.succ_mul] at le
    unfold N at le
    omega
  have seen (i) : u i <+: out i := shows i ▸ pre i
  have diff (i j : Fin (K+1)) (lt : i < j) (eq : u i = u j) : False := by
    have inside := (Nat.mul_le_mul_left B (show i.val ≤ K by omega)).trans_lt (long i)
    have also : u i <+: out j := eq.symm ▸ seen j
    have conflict := ((seen i).getElem inside).symm.trans (also.getElem inside)
    have strict := Nat.mul_lt_mul_of_pos_left (show i.val < j.val from lt) pos
    unfold out at conflict
    rw [List.getElem_append_right (by simp),List.getElem_append_left (by simpa using strict),
      List.getElem_replicate,List.getElem_replicate] at conflict
    cases b <;> contradiction
  have inj : Function.Injective (fun i => (⟨u i,hu i⟩ : ↥m)) := by
    intro i j e
    have eq : u i = u j := congrArg Subtype.val e
    exact le_antisymm (not_lt.mp (fun lt => diff j i lt eq.symm))
      (not_lt.mp (fun lt => diff i j lt eq))
  have := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at this
  omega

end Stretch

theorem sharp (c : ℕ) :
    ∃ A : Advice Bool Bool, A.IsChunkedAt (c+1) ∧ A.HasPrefixMenu 2 (c+1) ∧
      (∀ K, ¬ A.HasPrefixMenu K c) ∧ ¬ A.IsChunkedAt c :=
  ⟨_,Stretch.chunks (c+1),Stretch.menu (c+1),Stretch.lower c,fun h =>
    let ⟨K,m⟩ := h.prefixMenu
    Stretch.lower c K m⟩

open Advice in
/-- The jump from zero slack to one in the effective linking theorem
is necessary, even if the separators have no time bound at all. -/
theorem zero_slack_not_computable :
    ∃ A : Advice Bool Bool, A.IsChunked ∧ Nonempty A.rt_closed ∧ A.HasPrefixMenu 2 0 ∧
      A.HasSeparatedCutsAt (primitiveTests Bool) 1 ∧
      ¬ A.HasSeparatedCutsAt (computableTests Bool) 0 := by
  obtain ⟨A,h,stage,_,uniform,bound,_⟩ := Fuel.universal_advice ⟨1,2,4,by decide,by decide⟩
  have menu : A.HasPrefixMenu 2 0 := hasPrefixMenu_zero_iff_card.mpr (by simpa using bound)
  refine ⟨A,Fractional.restartable_iff_chunked.mp (.old
    (Fractional.prefixLT_subset_finiteStage _ stage)),⟨uniform.toRtClosed⟩,menu,
    (prefixMenu_iff_primitiveCutsAt (A.primrec_of_rt_closed uniform.toRtClosed)
      (by decide : 0 < 1)).mp ⟨2,menu.slack (by decide)⟩,?_⟩
  intro cuts
  obtain ⟨d,inst,code⟩ := computableCuts_zero_iff.mp cuts
  exact h.no_computable_disclosure d code

theorem zero_slack_not_unit_width :
    ∃ A : Advice Bool Bool, A.IsChunked ∧ Nonempty A.rt_closed ∧
      A.HasPrefixMenu 2 0 ∧ ¬ A.IsChunkedAt 0 := by
  obtain ⟨A,chunked,cl,menu,_,no⟩ := zero_slack_not_computable
  refine ⟨A,chunked,cl,menu,fun unit => no ((Advice.chunkedAt_iff_separatedCuts.mp unit).mono ?_)⟩
  intro L rt
  obtain ⟨C,rfl⟩ := ℒ_CA_rt_iff.mp rt
  exact (Primrec.eq.comp C.primrec_accepts (.const true)).computablePred

end CellularAutomata.Chunks
