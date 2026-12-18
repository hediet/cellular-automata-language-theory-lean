import CellularAutomata.proofs.advice_theory.chunks.inverse
import CellularAutomata.proofs.advice_theory.chunks.packed_iff
import CellularAutomata.proofs.constructions.basic_border_normalization

/-!
# From real-time index tests to a simultaneous spatial row

On `w` followed by `k` pads, pair the input with its reversal, then
erase the pads of the first track. The surviving second track has
exactly `n-k` nonpads. Thus one index test reads output `i` at time
`2*n-1-i`, by taking `k = n-i`. Collecting the trace takes one more
tick plus the distance `i`. Only the reversal needs language collapse.
-/

namespace CellularAutomata.Advice

open CellAutomaton MenuTests PrefixStableProof

variable {α β : Type} {A : Advice α β}

/-- The marks may occur anywhere. Their count is a zero-based index;
marking every letter gives an out-of-range query. -/
def HasRtLookups (A : Advice α β) [Alphabet α] :=
  ∀ b, {z : Word (α × Bool) | (A (z.map Prod.fst))[z.countP Prod.snd]? = some b} ∈
    ℒ (CA_rt (α × Bool))

namespace Lookup

private def tag (x : Option α × Option α) := x.1.toList.map (·,x.2.isSome)

private theorem trim (w : Word α) (k : ℕ) (v : Word (Option α)) :
    ((w.map some ++ List.replicate k none) ⨂ v).flatMap tag = w ⨂ v.map Option.isSome := by
  induction w generalizing v with
  | nil =>
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      cases v with
      | nil => rfl
      | cons _ v => exact ih v
  | cons a w ih =>
    cases v with
    | nil => simp
    | cons b v => exact congrArg ((a,b.isSome) :: ·) (ih v)

private theorem count (w : Word α) (k : ℕ) (le : k ≤ w.length) :
    let v := w.map some ++ List.replicate k none
    let z := (v ⨂ v.reverse).flatMap tag
    z.map Prod.fst = w ∧ z.countP Prod.snd = w.length-k := by
  intro v z
  let flags := v.reverse.map Option.isSome
  have eq : z = w ⨂ flags.take w.length := by
    rw [show z = w ⨂ flags from trim w k v.reverse,List.zip_eq_zipWith,List.zip_eq_zipWith]
    have take := List.take_zipWith (f := Prod.mk) (l := w) (l' := flags) (i := w.length)
    rwa [List.take_of_length_le (by simp),List.take_length] at take
  have len : (flags.take w.length).length = w.length := by simp [flags,v]
  have bits : (flags.take w.length) =
      List.replicate k false ++ List.replicate (w.length-k) true := by
    simp [flags,v,List.map_map,Function.comp_def,List.map_const',List.take_append,
      List.take_replicate,min_eq_right le]
  rw [eq]
  refine ⟨List.map_fst_zip len.ge,?_⟩
  change (w ⨂ _).countP (id ∘ Prod.snd) = _
  rw [← List.countP_map,List.map_snd_zip len.le,bits]
  simp [List.countP_replicate]

variable [Alphabet α]

private def pad (C : CA_rt (Option α)) : CArtTransducer α Bool :=
  (borderNormalizeCA C.toCellAutomaton none (some none)).map_embed
    (Option.map fun a => some (some a))

private theorem pad_trace (C : CA_rt (Option α)) (w : Word α) (ne : w ≠ []) (k : ℕ) :
    let v : Word (Option α) := w.map some ++ List.replicate k none
    (pad C).trace w (v.length-1) = C.trace v (v.length-1) := by
  intro v
  rw [pad,map_embed_trace,borderNormalizeCA_trace _ _ _ _ (by simp [ne])]
  have pos := List.length_pos_of_ne_nil ne
  refine congrArg C.project (nextt_congr C.toCellAutomaton _ _ _ _ ?_)
  intro p hp
  apply congrArg C.embed
  by_cases neg : p < 0
  · rw [BorderedConfig_empty_v_left _ _ _ _ neg,word_to_config_left_border _ neg]
  have len : v.length = w.length+k := by simp [v]
  rw [word_to_config_interior p (by omega) (by omega)]
  by_cases inside : p < w.length
  · rw [BorderedConfig_empty_v_pos _ _ _ _ (by omega) (by simp;omega)]
    simp [v,List.getElem_append_left (show p.toNat < (w.map some).length by simp;omega)]
  rw [BorderedConfig_empty_v_right _ _ _ _ (by simp;omega)]
  simp [v,List.getElem_append_right (show (w.map some).length ≤ p.toNat by simp;omega)]

private theorem test (h : A.HasRtLookups) (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) (b : β) :
    ∃ C : CArtTransducer α Bool, ∀ w : Word α, ∀ i, ∀ hi : i < w.length,
      C.trace w (2*w.length-1-i) = true ↔ (A w)[i]'(by simpa using hi) = b := by
  obtain ⟨B,check⟩ := (Test.iff_rt.mpr (h b)).flatMap tag
  have rev := (weak_rt_closed_of_isNTimeAdvice _ Separation.reverseAtN
    (Separation.collapse_of_binary collapse (Option α))).some
  let C := rev.map B
  refine ⟨pad C,fun w i hi => ?_⟩
  let k := w.length-i
  let v := w.map some ++ List.replicate k none
  have time : 2*w.length-1-i = v.length-1 := by simp [v,k];omega
  rw [time,pad_trace C w (List.ne_nil_of_length_pos (by omega)) k,trace_L,rev.spec]
  change v ⨂ v.reverse ∈ B.L ↔ _
  obtain ⟨word,marks⟩ := count w k (by unfold k;omega)
  rw [check]
  dsimp only
  rw [word,marks,show w.length-k = i by unfold k;omega,
    List.getElem?_eq_getElem (by simpa using hi),Option.some.injEq]

end Lookup

variable [Alphabet α] [Alphabet β]

theorem lookups_of_closed (cl : A.rt_closed) : A.HasRtLookups := by
  intro b
  let e := cl (α × Bool) Prod.fst
  obtain ⟨C,test⟩ := Test.atCount (Prod.snd : (α × Bool) × β → β) (Prod.snd ∘ Prod.fst) b
  refine Test.iff_rt.mp ⟨e.map C,fun w => ?_⟩
  rw [e.spec]
  change (A.lift (Prod.fst : α × Bool → α)).retainInput w ∈ C.L ↔ _
  rw [test]
  dsimp only
  rw [← List.countP_map,retainInput_snd,retainInput_fst]
  rfl

theorem HasRtLookups.spatial (h : A.HasRtLookups)
    (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    Nonempty (A.IsTimeAdvice (fun n => 2*n)) := by
  choose C test using Lookup.test h collapse
  refine ⟨Chunks.Spatial.fromTrace ((ProdCA C).map_project first_true_or_default)
    (fun n => by omega) fun w i hi => ?_⟩
  have read : (ProdCA C).trace w (2*w.length-1-i) =
      fun b => decide ((A w)[i]'(by simpa using hi) = b) := by
    rw [trace_eq_comp,ProdCA.comp]
    funext b
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact test b w i hi
  rw [trace_of_map_project,Function.comp_apply,read,first_true_or_default_spec]

theorem rt_closed_iff_lt_of_collapse (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    Nonempty A.rt_closed ↔ Nonempty A.IsLtAdvice :=
  ⟨fun ⟨cl⟩ => ⟨Chunks.Spatial.linear ((lookups_of_closed cl).spatial collapse).some⟩,
    fun ⟨a⟩ => a.closed_of_collapse collapse⟩

end CellularAutomata.Advice
