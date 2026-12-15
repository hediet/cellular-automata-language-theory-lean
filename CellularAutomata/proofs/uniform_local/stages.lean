import CellularAutomata.proofs.uniform_local.geometry
import CellularAutomata.proofs.uniform_local.fractions
import CellularAutomata.proofs.advice_theory.local_horizon.prefix_stability
import CellularAutomata.proofs.advice_theory.three_stage
import CellularAutomata.proofs.advice_theory.fractional.classes

/-!
# Packet stages obey the same volume bound as uniform local programs

This is a direct geometric argument, not an assumption that the packet
consumers have already been implemented in the opaque-state language.
-/

namespace CellularAutomata

open LocalHorizon UniformLocal

namespace UniformLocal

variable {α β γ δ : Type} {q κ n i : ℕ}

private theorem occupied (hi : i < n) : i/q < packetCount q n := by
  rw [packetCount_of_pos _ _ (by omega)]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

/-- The loss of `n-k` symbols at the right edge costs at most `q*(n-k)`
logical slots, apart from startup and rounding. -/
private theorem deadline_cone {r k t : ℕ} (hq : 0 < q) (hi : i < r) (hk : k ≤ n)
    (room : r + q*(n-k) + q*(κ+q) ≤ n)
    (deadline : t ≤ κ + (q-1)*packetCount q n) :
    i/q + t < k := by
  have rounding : q * packetCount q n ≤ n + q := by
    rw [packetCount_of_pos _ _ (by omega), Nat.mul_add_one]
    have := Nat.mul_div_le (n-1) q
    omega
  have cost : q*((q-1)*packetCount q n) + n ≤ q*n + q*q := by
    rw [Nat.mul_left_comm]
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left (q-1) rounding) n).trans
    rw [Nat.sub_one_mul, Nat.mul_add]
    have := Nat.le_mul_of_pos_left n hq
    omega
  have split : q*(n-k) + q*k = q*n := by rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have scaled := Nat.mul_le_mul_left q deadline
  rw [Nat.mul_add] at scaled room
  apply Nat.lt_of_mul_lt_mul_left (a := q)
  rw [Nat.mul_add]
  have := Nat.mul_div_le i q
  omega

/-- An actual one-shot event on a prepared word forces the same event on
any other prepared word agreeing on its past cone. The shared prefix need
not itself be a valid prepared word. -/
private theorem event_slope (prepare : Advice α β) (output : Advice α γ)
    (q κ N : ℕ) (hq : 0 < q) (source : CellAutomaton (Option β) δ)
    (read : ℕ → δ → Option γ)
    (events : ∀ w : Word α, N ≤ w.length → ∀ i (hi : i < w.length),
      ∃ t ≤ κ + (q-1)*packetCount q w.length, ∀ s,
        read i (source.comp (prepare w) s (i/q : ℕ)) =
          if s = t then some ((output w)[i]'(by simpa using hi)) else none) :
    PrefixSlope prepare output q (N + q*(κ+q)) := by
  intro w v k r len hk room same
  apply List.ext_getElem (by simp only [List.length_take, advice_len]; omega)
  intro i h₁ h₂
  rw [List.getElem_take, List.getElem_take]
  simp only [List.length_take, advice_len] at h₁ h₂
  obtain ⟨t, deadline, fires⟩ := events w (by omega) i (by omega)
  obtain ⟨t', _, other⟩ := events v (by omega) i (by omega)
  have cone : i/q + t < k :=
    deadline_cone hq (by omega : i < r) hk (by omega) deadline
  have agree : source.comp (prepare w) t (i/q : ℕ) = source.comp (prepare v) t (i/q : ℕ) := by
    rw [comp_eq_take_of_cone _ _ _ _ k cone, same, ← comp_eq_take_of_cone _ _ _ _ k cone]
  have observed := congrArg (read i) agree
  rw [fires, other, if_pos rfl] at observed
  split at observed
  · exact Option.some.inj observed
  · contradiction

variable [Alphabet α] [Alphabet β] [Alphabet γ]

omit [Alphabet α] in
theorem packet_expansion {prepare : Advice α β} (hp : StableExpansion prepare)
    {machine : PacketReadoutMachine β γ}
    (contract : machine.RTContractOn (· ∈ Set.range prepare)) :
    StableExpansion (prepare.compose contract.readout) := by
  have hq : 0 < machine.width := NeZero.pos _
  let read := fun (i : ℕ) (event : Option (Fin machine.width → γ)) =>
    event.map fun block => block ⟨i%machine.width, Nat.mod_lt _ hq⟩
  refine (event_slope prepare (prepare.compose contract.readout)
    machine.width contract.startup 0 hq machine.events read ?_).stable hq hp
  intro w _ i hi
  have valid : prepare w ∈ Set.range prepare.f := ⟨w, rfl⟩
  have inside : i < (prepare w).length := by simpa using hi
  have nonempty := List.ne_nil_of_length_pos (by omega : 0 < (prepare w).length)
  refine ⟨contract.time (prepare w) (i/machine.width), ?_, ?_⟩
  · simpa only [advice_len] using contract.deadline _ valid nonempty _ (occupied inside)
  · intro t
    rw [contract.events_spec _ valid nonempty]
    change read i _ = if _ then some ((contract.readout (prepare w))[i]'(by simpa using hi))
      else none
    rw [contract.readout_getElem _ _ inside]
    split <;> rfl

omit [Alphabet β] in
theorem bent_expansion {band : Fractional.Band} {A : Advice α γ}
    (producer : Fractional.Bent band.selector A) : StableExpansion A := by
  let marker := Fractional.endpoint band.selector.lengths α
  have causal : (Advice.identity α).causal := fun _ => ⟨rfl, fun _ => rfl⟩
  have hp : StableExpansion marker.retainInput := StableExpansion.of_variation
    (Advice.finite_future_variation_pair (Advice.finite_future_variation_of_causal causal)
      (band.grid.markerTwoStage α).finite_future_variation)
  obtain ⟨start, inBand⟩ := band.selector.inBand
  let limit := max (max start producer.cutoff) (band.den*producer.d*producer.q)
  have hq : 0 < producer.q := NeZero.pos _
  let read := fun (i : ℕ) (event : Option (Fin producer.q → Option γ)) =>
    event.bind fun block => block ⟨i%producer.q, Nat.mod_lt _ hq⟩
  refine (event_slope marker.retainInput A producer.q producer.κ limit
    hq producer.source read ?_).stable hq hp
  intro w large i hi
  unfold limit at large
  obtain ⟨release, window, events⟩ :=
    producer.packets w (by omega) (List.ne_nil_of_length_pos (by omega))
  refine ⟨release (i/producer.q), ?_, ?_⟩
  · have budget := band.packet_budget producer.width producer.slack
      (inBand w.length (by omega)).2.le (by omega)
    exact (window _).2.trans (Nat.add_le_add_left (max_le
      (Nat.mul_le_mul_left _ (occupied hi).le) budget) _)
  · intro t
    change read i (producer.source.comp (marker.annotate w) t _) = _
    rw [events]
    split
    · show word_to_config (A w) ((↑(i/producer.q) : ℤ)*producer.q + ↑(i%producer.q)) = _
      rw [show (↑(i/producer.q) : ℤ)*producer.q + ↑(i%producer.q) = i by
        exact_mod_cast Nat.div_add_mod' i producer.q]
      exact word_to_config_natcast_eq (by simpa using hi)
    · rfl

end UniformLocal

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ} {k : ℕ}

theorem Advice.HasPacketStages.expansion (h : Advice.HasPacketStages k A) :
    StableExpansion A := by
  induction h with
  | twoStage presentation => exact .of_variation presentation.finite_future_variation
  | packet _ _ contract after ih =>
    have presented : after.advice.IsTwoStageAdvice := ⟨after, rfl⟩
    exact (packet_expansion ih contract).comp (.of_variation presented.finite_future_variation)

theorem Fractional.SingleStageAt.expansion {band : Fractional.Band}
    (h : Fractional.SingleStageAt band A) : StableExpansion A := by
  cases h with
  | @scan Δ _ _ producer M =>
    have causal : (Advice.identity Δ).causal := fun _ => ⟨rfl, fun _ => rfl⟩
    have scan : M.advice.finite_future_variation := Advice.finite_future_variation_compose_fst
      (Advice.finite_future_variation_of_causal causal) M
    exact (bent_expansion producer).comp (.of_variation scan)

theorem Fractional.Stages.expansion (h : Fractional.Stages k A) :
    StableExpansion A := by
  induction h with
  | single layer => exact layer.expansion
  | comp _ _ left right => exact left.comp right
  | zip _ _ left right => exact left.zip right

/-- The same obstruction holds independently for both pipeline definitions. -/
theorem Advice.not_finite_stages_of_not_quadratic (h : ¬QuadraticOnChains A) :
    A ∉ Fractional.finiteStageAdvices α Γ ∧ ¬A.IsFiniteStage := by
  constructor
  · rintro ⟨_, stages⟩
    exact h stages.expansion.linear.distortion.quadratic
  · rintro ⟨_, stages⟩
    exact h stages.expansion.linear.distortion.quadratic

theorem Advice.middle_not_finite_stages (α : Type) [Alphabet α] :
    middle α ∉ Fractional.finiteStageAdvices α Bool ∧ ¬(middle α).IsFiniteStage :=
  not_finite_stages_of_not_quadratic (middle_not_quadratic α)

end CellularAutomata
