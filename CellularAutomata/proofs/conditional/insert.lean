import CellularAutomata.proofs.rt_eq_2n_iff_rt_eq_rt_rev.lx_rt_implies_rt

/-!
# Inserting a packed left header

The left-padding argument only needs an occupied origin, not a constant
padding symbol. Fold the compressed header onto the uncompressed word.
Only the initial cells in the real-time cone need to match the fold.
-/

namespace CellularAutomata.Separation.Header

open CellAutomaton

variable {α : Type} [Alphabet α]

/-- Packed from the right end of the header, in ordinary order inside a block. -/
def block (k : ℕ) (front : Word α) (i : ℕ) (j : Fin k) : Option α :=
  front.reverse[k*i + (k-1-j.val)]?

omit [Alphabet α] in
private theorem before (front w : Word α) (d : ℕ) :
    ShiftedConfig front w (-(d : ℤ)-1) = front.reverse[d]? := by
  by_cases inside : d < front.length
  · show word_to_config (front ++ w) _ = _
    rw [show -(d : ℤ)-1+front.length = ↑(front.length-1-d) by omega,
      word_to_config_natcast_eq (by simp; omega), List.getElem_append_left (by omega),
      List.getElem?_reverse inside, List.getElem?_eq_getElem (by omega)]
  · rw [ShiftedConfig, word_to_config_left_border _ (by omega),
      List.getElem?_eq_none (by simp; omega)]

private abbrev PackedLetter (k : ℕ) (α : Type) := α × (Fin k → Option α)

private def encode {k : ℕ} (x : PackedLetter k α) :
    SingleOrCompressed k (Option α) × SingleOrCompressed k (Option α) :=
  (.single (some x.1), .compressed x.2)

omit [Alphabet α] in
private theorem folded {k : ℕ} (front w : Word α) (payload : Word (Fin k → Option α))
    (size : payload.length = w.length)
    (correct : ∀ i (hi : i < payload.length), payload[i] = block k front i)
    (p : ℤ) (inside : p < w.length) :
    (word_to_config (w ⨂ payload) p).map encode =
      FoldConfig (compressSpatial k (ShiftedConfig front w)) p := by
  by_cases neg : p < 0
  · rw [word_to_config_left_border _ neg, FoldConfig, ite_eq_left neg]
    rfl
  · lift p to ℕ using le_of_not_gt neg
    rw [word_to_config_natcast_eq (by simp [size]; omega), List.getElem_zip, correct,
      Option.map_some, FoldConfig, ite_eq_right neg]
    simp only [encode, compressSpatial, ge_iff_le, Int.natCast_nonneg, ite_true,
      ite_eq_right (show ¬0 ≤ -(p : ℤ)-1 by omega), Option.some.injEq, Prod.mk.injEq]
    constructor
    · show SingleOrCompressed.single _ = _
      rw [ShiftedConfig, ← Nat.cast_add, word_to_config_natcast_eq (by simp; omega),
        List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel]
    · show SingleOrCompressed.compressed _ = _
      congr 1
      funext j
      have := j.isLt
      rw [block, ← before front w]
      congr 1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : j.val ≤ k-1),
        Nat.cast_sub (by omega : 1 ≤ k)]
      ring

section

variable (e : LxPipeline) (k : ℕ) (hk : 2 ≤ k)

private abbrev packed := LeftIndepSpeedupConfig.mk e.C₂ k hk e.stage2_left_indep
private abbrev regular := LeftIndepToRegular.mk (packed e k hk).C'
  (packed e k hk).C'_left_independent

include hk in
private theorem shifted (front w : Word e.α) (pos : 2 ≤ w.length)
    (room : 2*front.length ≤ (k-1)*(w.length-1)) :
    let t := w.length-1
    e.C₂.comp ⟪front||w⟫ (2*t + (k-1)*t) (k * (-(t : ℤ))) =
      e.C_orig.comp (front ++ w) ((front ++ w).length-1) 0 := by
  intro t
  let T := (front ++ w).length-1
  let delay := (k-1)*t-2*front.length
  have length : T = front.length+t := by simp [T,t]; omega
  have budget : 2*front.length + delay = (k-1)*t := Nat.add_sub_of_le room
  have place : (k : ℤ) * (-(t : ℤ)) + front.length = -(T : ℤ) - delay := by
    have span : (k : ℤ)*t = ↑((k-1)*t) + (t : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
      ring
    rw [mul_neg, span]
    omega
  rw [e.stage3_spec, place, show 2*t+(k-1)*t = 2*T+delay by omega,
    e.stage2_spec _ T delay (fun p hp => word_to_config_left_border _ hp)
      (by simp [word_to_config]; omega) (by unfold t at length; omega),
    e.stage1_full_spec_generic, neg_add_cancel]

private theorem compressed (front w : Word e.α) (pos : 2 ≤ w.length)
    (room : 2*front.length ≤ (k-1)*(w.length-1)) :
    (regular e k hk).C.comp (compressSpatial k ⟪front||w⟫) (w.length-1) 0
      (⟨0, by omega⟩ : Fin k) = e.C_orig.comp (front ++ w) ((front ++ w).length-1) 0 := by
  let t := w.length-1
  let zero : Fin k := ⟨0, by omega⟩
  rw [(regular e k hk).spec, zero_sub, (packed e k hk).spec _ _ (by omega) _ (by omega)]
  change e.C₂.comp _ ((↑(2*t) - ↑(k-1 : ℕ) * (-(t : ℤ)) - (zero.val : ℤ)).toNat)
    ((k : ℤ) * (-(t : ℤ)) + (zero.val : ℤ)) = _
  have time : (↑(2*t) - ↑(k-1 : ℕ) * (-(t : ℤ)) - (zero.val : ℤ)) =
      ↑(2*t+(k-1)*t) := by simp [zero, mul_neg]
  rw [time, Int.toNat_natCast, show zero.val = 0 by rfl, Nat.cast_zero, add_zero]
  exact shifted e k hk front w pos room

end

/-- A single real-time consumer works for every header supplied in folded
blocks. In particular, the length of the header need not be a multiple of `k`. -/
theorem insert (C : CA_rt α) (k : ℕ) (hk : 2 ≤ k) :
    ∃ D : CA_rt (α × (Fin k → Option α)), ∀ (front w : Word α)
      (payload : Word (Fin k → Option α)), 2 ≤ w.length →
      2*front.length ≤ (k-1)*(w.length-1) → payload.length = w.length →
      (∀ i (hi : i < payload.length), payload[i] = block k front i) →
      D.accepts (w ⨂ payload) = C.accepts (front ++ w) := by
  let e := LxPipeline.mk C.toCellAutomaton default
  let sim := (regular e k hk).C
  let zero : Fin k := ⟨0, by omega⟩
  let D := ((foldCA sim).map_embed (Option.map encode)).map_project (· zero)
  refine ⟨toRtCa D, ?_⟩
  intro front w payload pos room size correct
  let line := compressSpatial k ⟪front||w⟫
  have time : (w ⨂ payload).length = w.length := by simp [size]
  show D.comp (w ⨂ payload) ((w ⨂ payload).length-1) 0 = _
  rw [time]
  have agree := nextt_congr (foldCA sim)
    ((foldCA sim).embed_config (Option.map encode ∘ word_to_config (w ⨂ payload)))
    ((foldCA sim).embed_config (FoldConfig line)) (w.length-1) 0
    (fun p hp => congrArg (foldCA sim).embed (folded front w payload size correct p (by omega)))
  change (foldCA sim).project ((foldCA sim).nextt
    ((foldCA sim).embed_config (Option.map encode ∘ word_to_config (w ⨂ payload)))
    (w.length-1) 0) zero = _
  rw [agree]
  change (foldCA sim).comp ((foldCA sim).embed_config (FoldConfig line)) (w.length-1) 0 zero = _
  rw [embed_FoldConfig]
  exact (congrFun (fold_spec sim line (w.length-1) 0 le_rfl) zero).trans
    (compressed e k hk front w pos room)

end CellularAutomata.Separation.Header
