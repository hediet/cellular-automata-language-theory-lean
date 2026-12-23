import CellularAutomata.defs
import CellularAutomata.proofs.advice_theory.middle_not_two_stage
import CellularAutomata.proofs.advice_theory.rt_closed.of_prefix_mem
import CellularAutomata.proofs.advice_theory.is_two_stage_of_rt_closed_and_causal
import CellularAutomata.proofs.advice_theory.finite_rt_disclosure
import CellularAutomata.proofs.constructions.left_indep_to_regular
import CellularAutomata.proofs.constructions.left_indep_from_regular
import CellularAutomata.proofs.constructions.speedup_left_independent
import CellularAutomata.proofs.constructions.border_quiescent_left_independent
import CellularAutomata.proofs.constructions.border_dead
import CellularAutomata.proofs.constructions.speedup_k_step
import CellularAutomata.proofs.constructions.speedup_one_step_pair
import CellularAutomata.proofs.advice_theory.compose_trace_rt.compose_cart
import CellularAutomata.proofs.advice_theory.rt_closed.of_two_stage
import CellularAutomata.proofs.advice_theory.compose_trace_rt.compose_two_stage
import CellularAutomata.proofs.advice_theory.rt_closed.of_compose
import CellularAutomata.proofs.constructions.basic_exp_word
import CellularAutomata.proofs.rt_eq_2n_iff_rt_eq_rt_rev.rt_eq_2n_iff_rt_eq_rt_rev
import CellularAutomata.proofs.language.dfa_to_left_indep_ca
import CellularAutomata.proofs.language.oca_rt_proper_subset_ca_rt
import CellularAutomata.proofs.language.oca_rt_unary_regular
import CellularAutomata.proofs.constructions.linear_time_speedup
import CellularAutomata.proofs.constructions.speedup_right_border_oca
import CellularAutomata.proofs.language.oca_reversal_equivalences
import CellularAutomata.proofs.advice_theory.middle_exp_two_stage
import CellularAutomata.proofs.advice_theory.middle_iff_compress2_weak_rt_closed
import CellularAutomata.proofs.advice_theory.rt_eq_lt_iff_compress2_weak_rt_closed
import CellularAutomata.proofs.advice_theory.finite_future_variation_iff_free_disclosure
import CellularAutomata.proofs.advice_theory.future_variation_closure
import CellularAutomata.proofs.advice_theory.rt_disclosure_observability
import CellularAutomata.proofs.advice_theory.finite_future_variation_not_future_index
import CellularAutomata.proofs.advice_theory.two_stage_not_finite_future_index
import CellularAutomata.proofs.advice_theory.broadcast_language_classification
import CellularAutomata.proofs.advice_theory.two_stage_question_hardness
import CellularAutomata.proofs.advice_theory.natural_weak_rt_closed
import CellularAutomata.proofs.advice_theory.local_horizon
import CellularAutomata.proofs.advice_theory.bounded_anticipation
import CellularAutomata.proofs.advice_theory.three_stage
import CellularAutomata.proofs.advice_theory.chunks.binary_narrow
import CellularAutomata.proofs.advice_theory.chunks.spatial_menu
import CellularAutomata.proofs.advice_theory.chunks.factor
import CellularAutomata.proofs.advice_theory.chunks.lists
import CellularAutomata.proofs.advice_theory.chunks.near
import CellularAutomata.proofs.advice_theory.chunks.pair_reader
import CellularAutomata.proofs.advice_theory.chunks.path
import CellularAutomata.proofs.advice_theory.chunks.autonomous
import CellularAutomata.proofs.advice_theory.chunks.coalescence
import CellularAutomata.proofs.advice_theory.chunks.unary
import CellularAutomata.proofs.advice_theory.chunks.unary_cost
import CellularAutomata.proofs.advice_theory.chunks.sharp
import CellularAutomata.proofs.advice_theory.chunks.smoothing.menu
import CellularAutomata.proofs.advice_theory.chunks.replay.linker
import CellularAutomata.proofs.advice_theory.chunks.indexed.voting
import CellularAutomata.proofs.advice_theory.chunks.two
import CellularAutomata.proofs.advice_theory.marked_prefix.lt.rt_closed
import CellularAutomata.proofs.advice_theory.fractional
import CellularAutomata.proofs.advice_theory.fields.delimiter
import CellularAutomata.proofs.advice_theory.fuel.diagonal
import CellularAutomata.proofs.advice_theory.fuel.separation
import CellularAutomata.proofs.advice_theory.fuel.streams
import CellularAutomata.proofs.advice_theory.intervals.colors
import CellularAutomata.proofs.advice_theory.intervals.menu
import CellularAutomata.proofs.causal_simulation
import CellularAutomata.proofs.uniform_local
import CellularAutomata.proofs.uniform_local.packing.supply
import CellularAutomata.frontier

/-!
# Stable Results

This module is the curated public theorem surface of the project. It exposes
the principal construction, language-class, and advice results while leaving
implementation lemmas in their owning proof modules.

Run `lake build` to audit the transitive axioms of all imported proof modules.
-/

open CellularAutomata

namespace CellularAutomata.results

variable {α} [Alphabet α]
variable {Γ} [Alphabet Γ]

/-!
## 1. Simulation and boundary control

The first group is the construction toolkit used by the later language-class
results. The two diagonal simulations translate between unrestricted and
one-way information flow. The following border and speedup constructions make
those simulations usable at exact observation times.
-/

section SimulationAndBoundaryResults

/-- A left-independent CA can be simulated by an unrestricted CA along a
  space-time diagonal: one simulator step performs two original steps.

  **Proof idea.** Left independence makes the missing left predecessor
  irrelevant, so the new local rule composes two applications of the
  original rule in one step. After `t` simulator steps, the original value
  lies at time `2 * t` and shifted position `i - t`. -/
theorem result_left_indep_to_regular
    {β : Type} [Alphabet β] (C : CellAutomaton α β)
    (h_left_indep : C.left_independent)
    (c : Config α) (t : ℕ) (i : ℤ) :
    let e := LeftIndepToRegular.mk C h_left_indep
    e.C.comp c t i = C.comp c (2 * t) (i - t) := by
  intro e
  exact LeftIndepToRegular.spec e c t i

/-- Conversely, a left-independent CA can encode an unrestricted CA along the
  opposite diagonal, with one original step represented by two simulator
  steps.

  **Proof idea.** The simulator alternates between `single` states and
  `pair` states containing adjacent original states. The pair phase supplies
  the information normally received from the left, allowing the transition
  itself to ignore its left argument. At time `2 * t`, a `single` state
  contains the original value at `(t, i + t)`. -/
theorem result_regular_to_left_indep
    {β : Type} [Alphabet β] (C : CellAutomaton α β)
    (c : Config α) (t : ℕ) (i : ℤ) :
    let e := RegularToLeftIndep.mk C
    e.C.comp c (2 * t) i = .single (C.comp c t (i + t)) := by
  intro e
  exact RegularToLeftIndep.spec_even e c t i

/-- The preceding encoding really is a one-way automaton.

  **Proof idea.** Its transition is defined entirely from the center and
  right encoded states. A case split over the encoded state constructors
  therefore proves that changing the left neighbor changes nothing. -/
theorem result_regular_to_left_indep_is_left_indep
    {β : Type} [Alphabet β] (C : CellAutomaton α β) :
    (RegularToLeftIndep.mk C).C.left_independent :=
  RegularToLeftIndep.C_left_independent _

/-- A left-independent CA can be given a quiescent border while preserving its
  computation inside the one-way light cone.

  **Proof idea.** The enlarged state records enough of the original border's
  evolution to reproduce it inside the cone, while its new external border
  is fixed by the local rule. An induction over the cone proves agreement;
  outside it, the new CA projects the quiescent border value. This is the
  boundary preparation needed by the block speedup below. -/
theorem result_quiescent_border_spec
    {β : Type} [Alphabet β] (C : CellAutomaton α？ β)
    (h_left_indep : C.left_independent) :
    let C' := (QuiescentBorderLeftIndep.mk C h_left_indep).C
    C'.quiescent C'.border
      ∧ C'.left_independent
      ∧ ∀ (w : Word α) (_hw : w.length > 0) (t : ℕ) (i : ℤ),
          C'.comp w t i =
            if i ∈ WordConeLeftIndep w t then C.comp w t i
            else C.project C.border :=
  ⟨QuiescentBorderLeftIndep.C_border_quiescent _,
    QuiescentBorderLeftIndep.C_left_indep _,
    fun w hw t i =>
      QuiescentBorderLeftIndep.spec
        (QuiescentBorderLeftIndep.mk C h_left_indep) w hw t i⟩

/-- The `k`-step left-independent speedup stores `k` consecutive diagonal
    states in each cell.

    **Proof idea.** First make the border quiescent using the preceding
    construction. A compressed cell can then update a width-`k` tuple locally,
    advancing several points of the original diagonal at once. Component `j`
    gives the original state at the exact time and position displayed below. -/
theorem result_left_indep_speedup
    {β : Type} [Alphabet β] (C : CellAutomaton α？ β) (k : ℕ) (hk : k ≥ 2)
    (h_left_indep : C.left_independent)
    (w : Word α) (hw : w.length > 0) (t : ℕ) (i : ℤ)
    (hi2 : -(t : ℤ) ≤ i) (hi : i < 0) (j : Fin k) :
    let e := LeftIndepSpeedup.mk C k hk h_left_indep
    (e.C.comp w t i) j =
    C.comp w (t - ((k - 1) * i) - j).toNat (k * i + j) := by
  intro e
  exact LeftIndepSpeedup.spec e w hw t i hi2 hi j

/-- Any CA can be given a dead border while preserving its trace for a chosen
    linear-time window.

    **Proof idea.** The construction folds a bounded family of simulated tape
    lanes into each cell. Those lanes contain every original dependency that
    can reach position `0` before `c_const * w.length`; states beyond the
    folded region collapse to an absorbing dead border. Coordinate lemmas then
    show that the observed trace is unchanged throughout that window. -/
theorem result_dead_border_spec
    {β : Type} [Alphabet β] (C : CellAutomaton α？ β) (c_const : ℕ) :
    let C' := (DeadBorder.mk ⟨ c_const ⟩ C).C
    C'.dead C'.border
    ∧ ∀ (w : Word α) (t : ℕ) (_h : t < c_const * w.length),
      C'.trace w t = C.trace w t :=
  ⟨@DeadBorder.spec_left_border_dead { c := c_const, C_orig := C },
    fun _w _t h =>
      @DeadBorder.spec_comp_trace { c := c_const, C_orig := C } _ _ h⟩

/-- A CA can be sped up by any fixed number `k` of steps throughout a chosen
    linear-time window: at time `i`, the new CA exposes the original trace at
    time `i + k`.

    **Proof idea.** The one-step construction stores both the current state and
    a function describing the next update's dependence on the unknown left
    predecessor. Once `i ≥ w.length - 1`, a dead left border supplies that
    predecessor, so the function reveals one future trace value. Before each
    iteration, `DeadBorder` restores this invariant without changing the trace
    below `c * w.length`; iterating it `k` times gives the stated additive
    speedup. -/
theorem result_constant_step_speedup
    {β : Type} [Alphabet β] (C : CellAutomaton α？ β)
    (k c : ℕ) (w : Word α) (i : ℕ)
    (h_len : i ≥ w.length - 1) (h_bound : i + k < c * w.length) :
    let e : SpeedupKSteps := { C_orig := C, k := k, c := c }
    e.C.trace w i = C.trace w (i + k) := by
  intro e
  exact e.spec w i h_len h_bound

end SimulationAndBoundaryResults

/-!
## 2. Expressive power in real time

One-way real-time CAs already contain all regular languages, but over a unary
alphabet they contain nothing more. A signal-and-mirror construction gives an
unrestricted real-time CA a nonregular unary language, yielding the strict
separation at the end of the section.
-/

section ExpressivePowerResults

/-- Every DFA language is recognizable by a one-way real-time CA.

    **Proof idea.** Position `0` starts with the DFA transition on the first
    input symbol. At each CA step, the center state consumes the symbol carried
    by its right neighbor, so after `n - 1` steps it contains the DFA state for
    the complete word. The rule never inspects the left neighbor and is
    therefore an OCA rule. -/
theorem result_dfa_subset_OCA_rt
    {σ : Type} [Fintype σ] [DecidableEq σ] [Inhabited σ] :
    ℒ (DFA α σ) ⊆ ℒ (OCA_rt α) :=
  dfa_subset_OCA_rt

/-- Every unary real-time one-way CA language is regular.

    **Proof idea.** On a unary word, the one-way light cone remains uniform
    until the right boundary arrives. Its evolution at position `0` is thus an
    iteration of the finite map `q ↦ C.δ q q q`. A DFA stores that iterated
    state; over `Unit`, every word belongs to this unary slice. -/
theorem oca_rt_unary_regular : ∀ L ∈ ℒ (OCA_rt Unit), L.IsRegular :=
  CellularAutomata.oca_rt_unary_regular

/-- The powers-of-two length language is recognizable by a real-time CA.

    **Proof idea.** A setup automaton feeds a signal-and-mirror machine. The
    signal repeatedly travels from the left edge to a moving mirror and back;
    the return intervals double, so the accepting returns occur exactly at
    lengths `2 ^ n`. The projection separately handles the singleton base
    case. -/
theorem exp_word_length_rt :
    ∃ C : CA_rt Unit, C.L = { w | ∃ n, w.length = 2 ^ n } :=
  CellularAutomata.exp_word_length_rt

/-- One-way real-time CAs recognize strictly fewer languages than unrestricted
    real-time CAs.

    **Proof idea.** Inclusion simply forgets the left-independence proof. For
    strictness, lift `exp_word_length_rt` from `Unit` to any alphabet by erasing
    symbols. If an OCA recognized this powers-of-two length language, its unary
    slice at a fixed letter would be regular by the generalized unary-slice
    theorem underlying `oca_rt_unary_regular`, contradicting nonregularity of
    the powers-of-two lengths. -/
theorem oca_rt_proper_subset_ca_rt {α : Type} [Alphabet α] :
    ℒ (OCA_rt α) ⊂ ℒ (CA_rt α) :=
  CellularAutomata.oca_rt_proper_subset_ca_rt

end ExpressivePowerResults

/-!
## 3. Speedup, observation geometry, and reversal

Linear time first collapses to the canonical bound `2 * (n - 1)`. Diagonal
simulations then reinterpret that time bound as a change of observation
position. Spatial reflection turns those coordinate identities into reversal
identities, culminating in the equivalence between the RT/LT question and
closure of real-time languages under reversal.
-/

section TimeAndReversalResults

/-- Linear-time speedup: two-way CAs need no more than `2 * (n - 1)` time.

    **Proof idea.** For a coefficient `c ≥ 2`, first compute width-`c`
    compression advice in `n` steps, then run a quiescent-border block CA for
    another `n` steps to simulate `c * (n - 1)` original steps. The resulting
    proper-time `2 * n` recognizer is normalized to `2 * (n - 1)` by a constant
    speedup; coefficients `0` and `1` are handled separately. The reverse
    inclusion is the immediate choice `c = 2`. -/
theorem ca_2n_eq_ca_lt : ℒ (CA_2n α) = ℒ (CA_lt α) :=
  CellularAutomata.ca_2n_eq_ca_lt

/-- Linear-time speedup for one-way CAs: every linear-time OCA language is
    recognized by an OCA in time `2 * (n - 1)`.

    **Proof idea.** After making the right border quiescent, the construction
    compresses by `c - 1` and updates each tuple using only the center and right
    neighbors. At time `2 * (n - 1)`, component `c - 2` is exactly the original
    state at time `c * (n - 1)`. Coefficients below `3` are handled directly or
    by a delay, and every case preserves left independence. -/
theorem oca_linear_time_eq_2n : ℒ (OCA_lt α) = ℒ (OCA_2n α) :=
  (CellularAutomata.OCA_2n_eq_OCA_lt α).symm

/-- A `2 * (n - 1)`-time OCA is equivalent to a right-reading real-time CA.

    **Proof idea.** Apply the two diagonal simulations from Section 1. The
    identity
    `regular(t, i) = leftIndependent(2 * t, i - t)` sends the OCA observation
    `(2 * (n - 1), 0)` to the right-reading point `(n - 1, n - 1)`, and the
    converse simulation recovers the OCA. -/
theorem oca_2n_eq_car_rt : ℒ (OCA_2n α) = ℒ (CAr_rt α) :=
  CellularAutomata.oca_2n_eq_car_rt

/-- A `2 * (n - 1)`-time OCA observed at `-(n - 1)` is equivalent to a
    left-reading real-time CA.

    **Proof idea.** The same diagonal identities now send the OCA observation
    `(2 * (n - 1), -(n - 1))` to `(n - 1, 0)`. Thus changing only the readout
    coordinate recovers the standard real-time class. -/
theorem oca_2n_left_neg_np1_eq_ca_rt :
    ℒ (OCA_2n_left_neg_np1 α) = ℒ (CA_rt α) :=
  CellularAutomata.oca_2n_left_neg_np1_eq_ca_rt

/-- Reversing linear-time OCA languages gives exactly the languages of
  right-reading linear-time right-independent CAs.

  **Proof idea.** Spatially flip the local rule and reverse the embedded
  input. A left-independent rule becomes right-independent, position `0`
  becomes position `n - 1`, and the flipped run accepts exactly the reversed
  language. Flipping twice supplies the converse inclusion. -/
theorem oca_lt_rev_eq_ocar_lt : ℒ_rev (OCA_lt α) = ℒ (OCAr_lt α) :=
  CellularAutomata.oca_lt_rev_eq_ocar_lt

/-- Right-reading right-independent linear-time CAs recognize exactly the
  real-time CA languages.

  **Proof idea.** Flip to reversed OCA languages, replace OCA linear time by
  `2 * (n - 1)` using `oca_linear_time_eq_2n`, and apply the right-reading
  diagonal equivalence. Reversal is involutive, so the resulting class is
  exactly `CA_rt`. -/
theorem ocar_lt_eq_ca_rt : ℒ (OCAr_lt α) = ℒ (CA_rt α) :=
  CellularAutomata.ocar_lt_eq_ca_rt

/-- Collecting the preceding geometry, real-time CA languages are equivalently
  reversed `2 * (n - 1)`-time OCA languages, reversed linear-time OCA
  languages, or `2 * (n - 1)`-time OCA languages observed at `-(n - 1)`.

  **Proof idea.** Chain `oca_2n_eq_car_rt`, spatial flip, OCA speedup, and
  `oca_2n_left_neg_np1_eq_ca_rt`. Packaging all three equalities in one
  theorem exposes the complete time/position/reversal diagram to downstream
  proofs. -/
theorem ca_rt_eq_rev_oca :
    ℒ (CA_rt α) = ℒ_rev (OCA_2n α) ∧
    ℒ_rev (OCA_2n α) = ℒ_rev (OCA_lt α) ∧
    ℒ_rev (OCA_lt α) = ℒ (OCA_2n_left_neg_np1 α) :=
  CellularAutomata.ca_rt_eq_rev_oca

/-- Globally over all alphabets, real time equals linear time exactly when
  real-time languages are closed under reversal.

  **Proof idea.** If RT equals LT, a reversed RT language first lies in the
  canonical `2 * (n - 1)` class by the OCA/reversal diagram and hence returns
  to RT by the assumed equality. Conversely, start with a
  `2 * (n - 1)`-time language, add a fresh `Option` padding symbol, and use a
  double-reversal argument: suffix-pad, reverse, remove the padding, and
  reverse again. This moves from `β` to `Option β`, which is why the
  padding proof uses reversal closure over multiple alphabets. The binary
  coding below supplies all these instances from a single alphabet. -/
theorem result_rt_eq_lt_iff_rt_eq_rt_rev :
    (∀ (β : Type) [Alphabet β], ℒ (CA_rt β) = ℒ (CA_lt β)) ↔
    (∀ (γ : Type) [Alphabet γ], ℒ (CA_rt γ) = ℒ_rev (CA_rt γ)) := by
  simp [← ca_2n_eq_ca_lt, rt_eq_2n_iff_rt_eq_rt_rev]

/-! ### A single binary reversal test -/

open Separation

/-- Pair coding lifts ordinary binary reversal closure to every finite alphabet. -/
theorem result_binary_iff_reversal :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ ℒ_rev (CA_rt Bool) ⊆ ℒ (CA_rt Bool) :=
  binary_iff_reversal

theorem result_collapse_of_binary (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    ℒ (CA_rt α) = ℒ (CA_lt α) :=
  Separation.collapse_of_binary collapse α

/-- The target is a binary left ideal in LT. Its definition is the reverse
of a fixed, executable radius-one rule, not a choice of a hard language. -/
theorem result_binary_target :
    Fintype.card Target.machine.Q = 1_869_477 ∧ Target.language ∈ ℒ (CA_lt Bool) ∧
    ∀ u w : Word Bool, w ∈ Target.language → u ++ w ∈ Target.language :=
  ⟨Target.states, Target.linear, Target.prepend⟩

/-- Only the patterned header depends on the language. All input bits
are copied in order into fixed byte positions, even for overlarge bounds. -/
theorem result_binary_target_complete {A : Language Bool} (lt : A ∈ ℒ (CA_lt Bool)) :
    Target.Reduces A Target.language :=
  Target.complete lt

theorem result_binary_projection_preserves_rt {A B : Language Bool}
    (reduction : Target.Reduces A B) (rt : B ∈ ℒ (CA_rt Bool)) : A ∈ ℒ (CA_rt Bool) :=
  reduction.rt rt

theorem result_binary_iff_one_reversal :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ Language.rev Target.machine.L ∈ ℒ (CA_rt Bool) :=
  Target.binary_iff

theorem result_binary_strict_iff_target_not_rt :
    ℒ (CA_rt Bool) ⊂ ℒ (CA_lt Bool) ↔ Target.language ∉ ℒ (CA_rt Bool) :=
  Target.strict_iff

/-! ### Equivalent evaluator tests and unconditional bounds -/

theorem result_binary_iff_sliding :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ ∃ C : CA_rt Token, Sliding C :=
  binary_iff_sliding

/-- Even the final answer alone suffices, with window `(K+1) * |program|`. -/
theorem result_binary_iff_narrow (K : ℕ) :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ ∃ C : CA_rt Token, Narrow K C :=
  binary_iff_narrow K

/-- The recognizing machine and its patterned prefix can both depend on
the four fixed loop bodies and the readout. -/
theorem result_binary_iff_prepared :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ ∀ L : Loops, L.Native → L.Prepared :=
  binary_iff_prepared

/-- A parameter can be chosen above the word length, not prescribed exactly. -/
theorem result_remove_patterned_header {P : ℕ → Word α} (pattern : Header.Pattern P)
    (C : CA_rt α) :
    ∃ (D : CA_rt α) (N : ℕ), ∀ w : Word α, N ≤ w.length →
      ∃ b ≥ w.length, D.accepts w = C.accepts (P b ++ w) :=
  pattern.remove C

/-- The same linear-size program defeats every sufficiently short header
for the fixed recognizer, with no opacity assumption. -/
theorem result_header_diagonal (C : CA_rt α) (send : Bool → α) :
    ∃ K : ℕ, ∀ b : ℕ, ∃ code : Code, code.length ≤ K*(b+1) ∧
      ∀ front : Word α, front.length ≤ b / (4 * Fintype.card C.Q) →
        ¬Header.Implements C send front b code :=
  Header.diagonal C send

/-- A strip with an arbitrary stream-independent boundary is only a
necessary condition. Its boundary need not be physically generated. -/
theorem result_binary_collapse_requires_strip (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    ∃ D, Strip.Universal D :=
  Strip.universal_of_binary collapse

theorem result_strip_wall_capacity {D : CellAutomaton Bool Bool} {b N q : ℕ}
    (bits : Fintype.card D.Q ≤ 2^q)
    (all : ∀ f : Lookup.Table b, ∃ wall, Strip.Realizes D wall N (b+1) (Lookup.test f)) :
    2^b ≤ (2*q)*(N+(b+2)/2) :=
  Strip.wall_capacity bits all

/-- A fixed decoder handles every table fitting a fixed multiple of the delay. -/
theorem result_strip_tables (K : ℕ) :
    ∃ D : CellAutomaton Bool Bool, ∀ (N b : ℕ), 0 < N → 2^b ≤ K*N →
      ∀ f : Word Bool → Bool, ∃ wall, Strip.Realizes D wall N b f :=
  Strip.tables K

theorem result_strip_iff_succinct (K : ℕ) :
    (∃ D, Strip.Universal D) ↔ ∃ D, Strip.Succinct D K :=
  Strip.universal_iff_succinct K

theorem result_binary_strict_of_no_succinct_strip (K : ℕ) (lower : ¬∃ D, Strip.Succinct D K) :
    ℒ (CA_rt Bool) ⊂ ℒ (CA_lt Bool) :=
  Strip.strict_of_no_universal (fun all => lower ((Strip.universal_iff_succinct K).mp all))

/-! ### Conditional binary separation: Frontier Weak ETH → QBF hardness → RT ⊊ LT -/

export CellularAutomata.Frontier (QBFHardness)

/-- The polynomial-time reduction uses one existential binder per distinct
  occurring variable, preserving the exponent parameter exactly. -/
theorem result_weak_eth_implies_qbf_hard (hard : Cslib.Complexity.WeakETH) : QBFHardness :=
  Frontier.qbf_hard_of_weakETH hard

/-- QBF hardness alone suffices, without assuming hardness of 3-SAT. -/
theorem result_binary_rt_strict_lt_of_qbf_hard (hard : QBFHardness) :
    ℒ (CA_rt Bool) ⊂ ℒ (CA_lt Bool) :=
  Separation.binary_strict_of_qbf_hard hard

theorem result_binary_target_not_rt_of_weak_eth (hard : Cslib.Complexity.WeakETH) :
    Target.language ∉ ℒ (CA_rt Bool) :=
  Target.not_rt_of_weakETH hard

/-! ### Algorithms under binary collapse -/

export CellularAutomata.Frontier (ExactDSPACE ExactWidthSpeedup exact_width_of_orbit
  dspace_speedup_iff_subexp orbit_evaluator_of_binary_collapse
  orbit_speedup_of_binary_collapse exact_width_of_binary_collapse
  binary_ne_of_no_exact_width_speedup)

/-- Under binary collapse, a single deterministic multitape machine decides
  Frontier TQBF on indexed prenex CNFs in `2^O(sqrt v) * poly(N)` time.
  `v` counts binders, `N` counts input bits. Each binder may independently
  be universal or existential, and clause width is unrestricted. -/
theorem result_binary_collapse_implies_multitape_fast_qbf
    (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    Cslib.Complexity.DecidableInPowerExpTime Separation.Prenex.language
      Separation.Prenex.encoding Separation.Prenex.numVars (1/2) :=
  Separation.multitape_fastQBF_of_binary_collapse collapse

end TimeAndReversalResults

/-!
## 4. Real-time transducers and advice

The final group studies length-preserving word annotations. A two-stage advice
first takes the temporal trace of a real-time CA and then applies a finite-state
right-to-left scan. The first results show that these descriptions can be
eliminated from real-time recognition and compose robustly. The final results
recast the RT/LT question from Section 3 as the eliminability of one concrete
compression advice.
-/

section TransducerAndAdviceResults

/-- Real-time CA transductions are closed under composition.

  **Proof idea.** The second transducer cannot wait for the first trace to be
  completed. Instead, the construction places triples from the first trace
  on a space-time diagonal, simulates a threefold speedup of the second CA
  from that diagonal, decompresses its output, and removes the fixed startup
  delay. The resulting trace is pointwise the functional composition. -/
theorem result_rt_transducers_closed_under_composition
    {β γ : Type} [Alphabet β] [Alphabet γ]
    (C1 : CellAutomaton α？ β) (C2 : CellAutomaton β？ γ) :
    (C2.compose_trace_rt C1).trace_rt = C2.trace_rt ∘ C1.trace_rt :=
  CellAutomaton.compose_trace_rt_spec C2 C1

/-- Every two-stage advice can be eliminated from real-time recognition, even
  after changing the input alphabet through a map into the base alphabet.

  **Proof idea.** Pair an identity trace with the advice trace, compose this
  two-stage word function with the advised recognizer's own trace, and read
  the final Boolean output. This gives weak RT-closure. Mapping the first
  CA's embedding along an arbitrary `S → α` repeats the construction for
  every lifted alphabet, giving uniform `rt_closed`. -/
def result_two_stage_is_rt_closed
    (adv : TwoStageAdvice α Γ) :
    adv.advice.rt_closed :=
  two_stage_is_rt_closed adv

/-- Locally realized packet readouts with an RT deadline are strongly
RT-closed. Raw-input joining and exterior padding are constructed locally. -/
noncomputable def result_local_horizon_rt_closed
    (q κ : ℕ) [NeZero q]
    (horizon : RealizableHorizon α (fun _ => True))
    (data : CellAutomaton (Option α) (Fin q → Γ))
    (hadmissible : LocalHorizon.RTAdmissibleHorizon q κ horizon) :
    (LocalHorizon.readout q horizon data).rt_closed :=
  LocalHorizon.rt_closed q κ horizon data hadmissible

/-- All-input packet readouts are exactly the bounded-anticipation advices
whose advised real-time recognizers can be eliminated. Weak closure suffices. -/
theorem result_global_packet_readout_iff_bounded_anticipation_weak_rt_closed
    (adv : Advice α Γ) :
    adv.IsGlobalPacketReadout ↔
      adv.BoundedAnticipation ∧ Nonempty adv.weak_rt_closed :=
  Advice.isGlobalPacketReadout_iff_boundedAnticipation_and_weak_rt_closed

/-- Under bounded anticipation, the same characterization holds for strong
RT closure, including arbitrary alphabet lifts. -/
theorem result_global_packet_readout_iff_bounded_anticipation_rt_closed
    (adv : Advice α Γ) :
    adv.IsGlobalPacketReadout ↔
      adv.BoundedAnticipation ∧ Nonempty adv.rt_closed :=
  Advice.isGlobalPacketReadout_iff_boundedAnticipation_and_rt_closed

/-- Domain-relative packet readouts are closed under whole-word composition
when the first readout establishes the second readout's input promise. -/
theorem result_packet_readouts_closed_under_composition
    {β : Type} [Alphabet β] (A : Advice α β) (B : Advice β Γ)
    (domain : Word α → Prop) (middle : Word β → Prop)
    (hA : A.IsPacketReadoutOn domain) (hB : B.IsPacketReadoutOn middle)
    (hcompatible : ∀ w, domain w → middle (A w)) :
    (A.compose B).IsPacketReadoutOn domain :=
  hA.compose hB hcompatible

/-- The global subclass is closed under composition without promises. -/
theorem result_global_packet_readouts_closed_under_composition
    {β : Type} [Alphabet β] (A : Advice α β) (B : Advice β Γ)
    (hA : A.IsGlobalPacketReadout) (hB : B.IsGlobalPacketReadout) :
    (A.compose B).IsGlobalPacketReadout :=
  hA.compose hB

/-- CART is a local horizon with packet width three and firing time `3+2*p`. -/
theorem result_cart_is_horizon_readout (C : CArtTransducer α Γ) (w : Word α) :
    LocalHorizon.readout 3 (LocalHorizon.cartProducer C).horizon
        (LocalHorizon.cartProducer C).data w = C.trace_rt w :=
  LocalHorizon.cart_readout_eq C w

/-- The generic local-horizon consumer preserves the complete CART
composition trace, because the CART word function is causal. -/
theorem result_local_horizon_cart_composition
    {β : Type} [Alphabet β] (C : CArtTransducer α Γ)
    (target : CellAutomaton (Option Γ) β) :
    ((LocalHorizon.cartProducer C).consumer target).trace_rt =
      target.trace_rt ∘ C.trace_rt :=
  LocalHorizon.cart_composition C target

/-- Dyadic-prefix LT transformations are strongly RT-closed through the
same local-horizon producer/consumer contract, after marked preparation. -/
noncomputable def result_dyadic_prefix_lt_rt_closed
    (F : Advice α Γ) (hF : F.IsLtAdvice) (blank : Γ) :
    (MarkedPrefix.prefixTransform MarkedPrefix.dyadicSelector F blank).rt_closed :=
  MarkedPrefix.dyadicPrefixTransform_rt_closed F hF blank

/-- Any local producer satisfying the fractional bent emission window on
marked inputs can be eliminated, including under arbitrary alphabet lifts. -/
noncomputable def result_fractional_bent_rt_closed {f : Fractional.Band}
    {s : Fractional.Selector f} {adv : Advice α Γ} (producer : Fractional.Bent s adv) :
    adv.rt_closed := producer.rt_closed

/-- When a particular eliminable selector is given, its length need not be
a multiple of the packing width for the semantic closure result. -/
noncomputable def result_fractional_trace_prefix_of_selector {f : Fractional.Band}
    (s : Fractional.Selector f) {Δ : Type} [Alphabet Δ] (T : CArtTransducer α Δ)
    {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    (Advice.zip T.advice (MarkedPrefix.prefixTransform s.lengths F blank)).rt_closed :=
  s.tracePrefixClosed T hF blank

/-- One selector per rational band, before quantifying over alphabets or
machines. The paired advice retains the complete trace and the spatial LT
output on just that prefix, padded on the suffix. -/
theorem result_fractional_trace_prefix {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ l : MarkedPrefix.BoundedSelector,
      (∃ N, ∀ n ≥ N, a*n < (l n : ℚ) ∧ (l n : ℚ) < b*n) ∧
      ∀ (σ Δ Θ : Type) [Alphabet σ] [Alphabet Δ] [Alphabet Θ]
        (T : CArtTransducer σ Δ) (F : Advice σ Θ), F.IsLtAdvice → ∀ blank,
          Nonempty (Advice.zip T.advice (MarkedPrefix.prefixTransform l F blank)).rt_closed := by
  obtain ⟨band,hratios⟩ := Fractional.Band.of_ratios ha hab hb
  obtain ⟨N,hN⟩ := band.selector.inBand
  refine ⟨band.selector.lengths, ⟨N,fun n hn => (hratios n _).mp (hN n hn)⟩, ?_⟩
  intro σ Δ Θ _ _ _ T F hF blank
  exact ⟨(Fractional.tracePrefix band T hF blank).rt_closed⟩

/-- One cut per band, restarted at arbitrary field starts. The raw tagged
input can be retained, and the starts themselves can be computed by any
strongly eliminable preparation. -/
theorem result_fieldwise_fractional {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ l : MarkedPrefix.BoundedSelector,
      (∃ N, ∀ n ≥ N, a*n < (l n : ℚ) ∧ (l n : ℚ) < b*n) ∧
      ∀ (σ Θ : Type) [Alphabet σ] [Alphabet Θ]
        (F : Advice σ Θ), F.IsLtAdvice → ∀ blank,
          let A := Fields.each (MarkedPrefix.prefixTransform l F blank)
          A.IsThreeStage ∧ A.IsUniformlyLocallySimulatable ∧ Nonempty A.rt_closed ∧
          Nonempty A.retainInput.rt_closed ∧
          ∀ (δ : Type) [Alphabet δ] (P : Advice δ (σ × Bool)), P.rt_closed →
            Nonempty (P.compose A).rt_closed := by
  obtain ⟨band,ratios⟩ := Fractional.Band.of_ratios ha hab hb
  obtain ⟨N,hN⟩ := band.selector.inBand
  refine ⟨band.selector.lengths, ⟨N,fun n hn => (ratios n _).mp (hN n hn)⟩, ?_⟩
  intro σ Θ _ _ F hF blank
  have h := Fields.band_threeStage band hF blank
  exact ⟨h,h.uniform,⟨h.uniform.toRtClosed⟩,⟨h.uniform.retainInput.toRtClosed⟩,
    fun _ _ P hp => ⟨Advice.rt_closed_compose_rt_closed P _ hp h.uniform.toRtClosed⟩⟩

/-- The first delimiter at j selects the entire piece through j if 2j < n.
Missing and late delimiters independently give blank fields. -/
theorem result_delimited_lt {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    (Fields.each (Fields.Delimiter.whole F blank)).IsThreeStage :=
  Fields.Delimiter.whole_threeStage hF blank

/-- Each color permits arbitrarily many disjoint jobs with global tail slack.
Different colors may overlap, with their outputs and the original input retained. -/
theorem result_colored_intervals {k : ℕ} {σ : Type} [Alphabet σ]
    {A : Fin k → Advice σ Γ} {prep : Fin k → Advice σ (Intervals.Letter α)}
    {F : Fin k → Advice α Γ} {blank : Fin k → Γ} {D K : Fin k → ℕ}
    (jobs : ∀ j, (F j).IsLtAdvice) (prepare : ∀ j, (prep j).rt_closed)
    (plan : ∀ j w, Intervals.Plan (D j) (K j) (F j) (blank j) (prep j w) (A j w)) :
    Nonempty (Intervals.layers A).retainInput.rt_closed :=
  Intervals.colored jobs prepare plan

/-- For schedules independent of the data, a *single* binary RT job
tests the entire spatial LT class. It reverses each job, forcing the
last bit to one. Semantic closure alone is tested assuming slack. -/
theorem result_interval_schedule (S : Intervals.Schedule α) :
    let test := S.run Intervals.Schedule.markedReverse false
    (test.IsUniformlyLocallySimulatable ↔ S.tags.IsUniformlyLocallySimulatable ∧ S.Slack) ∧
    ((∀ {σ Θ : Type} [Alphabet σ] [Alphabet Θ] (F : Advice σ Θ), F.IsLtAdvice →
      ∀ blank, (S.run F blank).IsUniformlyLocallySimulatable) ↔
        test.IsUniformlyLocallySimulatable) ∧
    (S.Slack → ((∀ {σ Θ : Type} [Alphabet σ] [Alphabet Θ] (F : Advice σ Θ), F.IsLtAdvice →
      ∀ blank, Nonempty (S.run F blank).rt_closed) ↔ Nonempty test.rt_closed)) :=
  ⟨S.marked_iff,S.all_iff_marked,S.closed_iff_marked⟩

/-- The same test characterizes chunking. The plain menu converse
holds when finitely many suffixes witness all possible flag prefixes.
This hypothesis is on the flags, not the reversed data. -/
theorem result_interval_chunked (S : Intervals.Schedule α) :
    let test := S.run Intervals.Schedule.markedReverse false
    (test.IsChunked ↔ S.tags.IsChunked ∧ S.Slack) ∧
    ((∀ {σ Θ : Type} [Alphabet σ] [Alphabet Θ] (F : Advice σ Θ), F.IsLtAdvice →
      ∀ blank, (S.run F blank).IsChunked) ↔ test.IsChunked) ∧
    (S.tags.HasFiniteWitnesses →
      (test.IsChunked ↔ Nonempty test.rt_closed ∧ ∃ K c, test.HasPrefixMenu K c)) :=
  ⟨S.marked_chunked_iff,S.all_chunked_iff_marked,S.chunked_iff_closed_and_menu⟩

/-- The combinatorial test preserves the slope, even for noncomputable
jobs. If the flags have finite future variation, only the tail bound
with that same coefficient matters. -/
theorem result_interval_menus (S : Intervals.Schedule α) (c : ℕ) :
    let test := S.run Intervals.Schedule.markedReverse false
    ((∃ K, test.HasPrefixMenu K c) ↔ S.JobSamples c ∧ S.SlackAt c) ∧
    ((∀ {σ Θ : Type} [Finite Θ] (F : Advice σ Θ) (b : Θ),
      ∃ K, (S.run F b).HasPrefixMenu K c) ↔ ∃ K, test.HasPrefixMenu K c) ∧
    (S.tags.finite_future_variation → ((∃ K, test.HasPrefixMenu K c) ↔ S.SlackAt c)) :=
  ⟨S.marked_menu_iff c,S.all_menus_iff_marked c,fun v => S.marked_menu_iff_of_variation v c⟩

/-- One locally timed packet layer escapes every finite fractional pipeline. -/
theorem result_fieldwise_strict (band : Fractional.Band)
    (hα : 2 ≤ Fintype.card α) (hΓ : 2 ≤ Fintype.card Γ) :
    (∃ (a : α) (code : α → Γ) (blank : Γ),
      (Fields.reversal band a code blank).IsThreeStage ∧
      Fields.reversal band a code blank ∉ Fractional.finiteStageAdvices α Γ) ∧
    (¬ Advice.threeStageAdvices α Γ ⊆ Fractional.finiteStageAdvices α Γ) ∧
    Fractional.finiteStageAdvices α Γ ⊂ Advice.uniformlyLocallySimulatableAdvices α Γ ∧
    Fractional.finiteStageAdvices α Γ ⊂ Advice.rtClosedAdvices α Γ := by
  obtain ⟨a,code,blank,h,out⟩ := Fields.strict band hα hΓ
  exact ⟨⟨a,code,blank,h,out⟩,fun sub => out (sub h),
    ⟨Fractional.finiteStage_subset_uniform,fun sub => out (sub h.uniform)⟩,
    ⟨Fractional.finiteStage_subset_rtClosed,fun sub => out (sub ⟨h.uniform.toRtClosed⟩)⟩⟩

/-- The first and last inclusions are strict for nontrivial alphabets. -/
theorem result_fractional_advice_hierarchy (hα : 2 ≤ Fintype.card α) (hΓ : 2 ≤ Fintype.card Γ) :
    Advice.twoStageAdvices α Γ ⊂ Fractional.singleStageAdvices α Γ ∧
    Fractional.singleStageAdvices α Γ ⊆ Fractional.finiteStageAdvices α Γ ∧
    Fractional.finiteStageAdvices α Γ ⊆ Advice.rtClosedAdvices α Γ :=
  ⟨Fractional.twoStage_ssubset_singleStage hα hΓ,
    Fractional.singleStage_subset_finiteStage, Fractional.finiteStage_subset_rtClosed⟩

/-- Finite iteration and parallelism cost no additional ordinary fractional
stages. One may change the band, but cannot restart it at field boundaries. -/
theorem result_fractional_collapse :
    Fractional.singleStageAdvices α Γ = Fractional.finiteStageAdvices α Γ :=
  Fractional.singleStage_eq_finiteStage

/-- Exact predictions for short continuations. The forecasts have spatial
LT implementations; only their one-letter edits have to be RT tests. -/
theorem result_fractional_forecasts (A : Advice α Γ) :
    A ∈ Fractional.singleStageAdvices α Γ ↔ A.graph_language ∈ ℒ (CA_rt (α × Γ)) ∧
      ∃ (D : ℕ) (I : Type) (_ : Alphabet I) (B : I → Advice α Γ),
        Fractional.Reader.Edits B ∧ (∀ i, Nonempty (B i).IsLtAdvice) ∧
        Fractional.CoversNear A D B :=
  Fractional.singleStage_iff_graph_and_nearCover.trans
    (and_congr_right fun _ => Fractional.nearCover_iff_edits)

/-- A single binary advice violates the late-prefix bound for all finite
fractional pipelines, even allowing different bands on parallel branches. -/
theorem result_fractional_strict :
    (∀ A ∈ Fractional.finiteStageAdvices α Γ, Fractional.Late A) ∧
    Fractional.finiteStageAdvices Bool Bool ⊂ Advice.rtClosedAdvices Bool Bool :=
  ⟨fun _ ⟨_,stages⟩ => stages.late, Fractional.finiteStage_ssubset_rtClosed⟩

/-- The prefix bound actually holds across unequal lengths. One local
packet layer can violate it using only the length, even on unary input. -/
theorem result_fractional_length_strict (hΓ : 2 ≤ Fintype.card Γ) :
    (∀ A ∈ Fractional.finiteStageAdvices α Γ, Fractional.Near A) ∧
    (∃ A : Advice α Γ, A.IsThreeStage ∧ Fuel.LengthOnly A ∧
      A ∉ Fractional.finiteStageAdvices α Γ) ∧
    Fractional.finiteStageAdvices α Γ ⊂ Advice.uniformlyLocallySimulatableAdvices α Γ ∧
    Fractional.finiteStageAdvices α Γ ⊂ Advice.rtClosedAdvices α Γ := by
  obtain ⟨A,stage,len,out⟩ := Fuel.length_strict α hΓ
  exact ⟨fun _ ⟨_,hs⟩ => hs.near,⟨A,stage,len,out⟩,
    ⟨Fractional.finiteStage_subset_uniform,fun sub => out (sub stage.uniform)⟩,
    ⟨Fractional.finiteStage_subset_rtClosed,fun sub => out (sub ⟨stage.uniform.toRtClosed⟩)⟩⟩

/-- For the requested rational ratios the *same* band and marker work for
all alphabets and all padded spatial LT prefix transformations. -/
theorem result_fractional_prefixLT_subset_singleStage {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ band : Fractional.Band, (∀ n L, band.Contains n L ↔ a*n < L ∧ (L : ℚ) < b*n) ∧
      ∀ (σ Θ : Type) [Alphabet σ] [Alphabet Θ],
        Fractional.prefixLTAdvices band σ Θ ⊆ Fractional.singleStageAdvicesAt band σ Θ := by
  obtain ⟨band, ratios⟩ := Fractional.Band.of_ratios ha hab hb
  exact ⟨band, ratios, fun _ _ _ _ => Fractional.prefixLT_subset_singleStageAt band⟩

/-- Prefix-membership advice for a real-time language is two-stage.

  At position `i`, this advice records whether the prefix ending at `i`
  belongs to the language.

  **Proof idea.** The real-time trace of the recognizing CA already records
  exactly those prefix decisions. Use that CA as the first stage and the
  identity finite-state transducer as the right-to-left stage. -/
def result_advice_prefix_mem_is_two_stage_advice :
    ∀ C : CA_rt α, Advice.is_two_stage_advice (Advice.prefix_mem C.L) :=
  advice_prefix_mem_is_two_stage_advice

/-- Causal weakly RT-closed advice is computed by a single real-time CA
  trace.

  **Proof idea.** For each possible advice symbol `c`, weak RT-closure turns
  the language “the last advice symbol is `c`” into an unadvised real-time
  recognizer. Run all these recognizers in parallel and select the unique
  accepted symbol. Causality identifies its answer on each prefix with the
  advice symbol at the corresponding position, so the combined trace is the
  complete advice word. -/
def result_is_cart_advice_of_rt_closed_and_causal :
    ∀ adv : Advice α Γ,
      adv.weak_rt_closed → adv.causal → adv.is_cart_advice :=
  is_cart_advice_of_rt_closed_and_causal

/-- A finite advised probe leaks one finite observation at every prefix time
under weak RT closure.

  **Proof idea.** Eliminate the advice separately from the real-time
  recognizer for each probe fiber, run all resulting recognizers in parallel,
  and decode their unique true output. Locality identifies output time `i`
  with the probe value on the prefix of length `i + 1`. -/
def result_rt_probe_disclosure_is_cart_advice
    {Δ : Type} [Alphabet Δ]
    (adv : Advice α Γ) (probe : adv.RtProbe Δ) :
    adv.weak_rt_closed → probe.disclosure.is_cart_advice :=
  probe.disclosure_is_cart_advice

/-- Finite RT disclosure forgets to finite free disclosure by dropping the
fiber recognizers and retaining the same prefix diary and backward transducer. -/
def result_finite_rt_disclosure_has_finite_free_disclosure :
    ∀ adv : Advice α Γ,
      adv.finite_rt_disclosure → adv.finite_free_disclosure :=
  fun _ hdisclosure => hdisclosure.finite_free_disclosure

/-- Uniform RT closure makes the complete graph of the advice real-time
recognizable. A graph input is a word of pairs `(input, candidateAdvice)`;
membership says that the candidate track is exactly the advice of the input
track.

  **Proof idea.** Lift the advice along `Prod.fst`. An advised real-time DFA
  compares the candidate and actual advice symbols at every position. Uniform
  closure eliminates the actual advice track, leaving one fixed unadvised
  real-time CA for the graph. -/
theorem result_rt_closed_advice_graph_in_ca_rt
    (adv : Advice α Γ) (hclosed : adv.rt_closed) :
    adv.graph_language ∈ ℒ (CA_rt (α × Γ)) :=
  adv.graph_language_in_ca_rt hclosed

/-- The graph CA accepts exactly the advice word among all equal-length
candidates, which is the correctness specification for exhaustive search. -/
theorem result_rt_closed_advice_graph_accepts_exactly
    (adv : Advice α Γ) (hclosed : adv.rt_closed)
    (input : Word α) (candidate : Word Γ)
    (h_length : candidate.length = input.length) :
    (adv.graphCa hclosed).accepts (input ⨂ candidate) ↔
      candidate = adv input :=
  adv.graphCa_accepts_zip_iff hclosed input candidate h_length

/-- Finite future index implies finite free disclosure.

  **Proof idea.** Future-equivalent suffixes force the same advice prefix, so
  the reachable advice prefixes of any prefix are already realized by the
  finitely many class representatives. That is `finite_future_variation`, which is
  equivalent to finite free disclosure. -/
noncomputable def result_finite_future_index_has_finite_free_disclosure :
    ∀ adv : Advice α Γ,
      adv.finite_future_index → adv.finite_free_disclosure :=
  fun _ hindex => hindex.finite_free_disclosure

/-- Finite free disclosure is *equivalent* to finite future variation.

  **Proof idea.** Forwards: the backward transducer state is the only channel through
  which the suffix can influence the advice on a prefix, so at most `|Q|` advice prefixes
  are reachable. Backwards: enumerate the boundedly many reachable advice prefixes of
  every prefix; the index into that enumeration is a finite state, and the disclosure at
  a prefix is the table saying, for each index, which advice symbol it selects and which
  index it induces on the shorter prefix.

  The table records counterfactual data about other continuations. Even
  strong closure cannot in general make any such disclosure observable:
  see `result_universal_marker`. -/
theorem result_finite_future_variation_iff_finite_free_disclosure :
    ∀ adv : Advice α Γ,
      adv.finite_future_variation ↔ Nonempty adv.finite_free_disclosure :=
  fun adv => adv.finite_future_variation_iff_nonempty_finite_free_disclosure

/-- Finite future variation is *strictly* weaker than finite future index, so the
equivalence above strictly strengthens the finite-future-index route.

  **Witness.** The length-triggered mask `lengthPow2Mask w = w` when `|w|` is a
  power of two and `0^|w|` otherwise. Above any prefix only two advice prefixes
  are reachable, but suffixes of different lengths are separated by a left
  context that lands the shorter one exactly on a power of two. -/
theorem result_finite_future_variation_not_imp_finite_future_index :
    ¬ (∀ adv : Advice Bool Bool,
        adv.finite_future_variation → Nonempty adv.finite_future_index) :=
  finite_future_variation_not_imp_finite_future_index

/-- An RT recognizer can control a whole-word mask without leaving two-stage advice:
retain its prefix answers, broadcast the final answer backwards, and mask the input. -/
def result_rt_mask_is_two_stage (C : CA_rt α) (blank : α) :
    (Advice.rtMask C blank).is_two_stage_advice :=
  Advice.rtMask_is_two_stage C blank

/-- Finite future index is not necessary for two-stage advice or uniform RT closure.
The power-of-two mask witnesses both separations simultaneously. -/
theorem result_two_stage_rt_closed_without_finite_future_index :
    ∃ adv : Advice Bool Bool,
      Nonempty adv.is_two_stage_advice ∧ Nonempty adv.rt_closed ∧
        IsEmpty adv.finite_future_index :=
  exists_two_stage_rt_closed_without_finite_future_index

/-- Even a one-state future index is insufficient without a computational hypothesis:
prefix advice for any non-RT language excluding the empty word is not two-stage. -/
theorem result_prefix_mem_finite_future_index_not_two_stage
    (L : Language α) [DecidablePred (· ∈ L)]
    (h_empty : [] ∉ L) (h_not_rt : L ∉ ℒ (CA_rt α)) :
    Nonempty (Advice.prefix_mem L).finite_future_index ∧
      IsEmpty (Advice.prefix_mem L).is_two_stage_advice :=
  prefix_mem_finite_future_index_not_two_stage L h_empty h_not_rt

/-- Whole-word Boolean broadcasts form a solved bounded-variation family:
two-stage, weak RT closure, and uniform RT closure are all equivalent to the
broadcast language being recognizable in real time. -/
theorem result_broadcast_language_classification (L : Language α) :
    (Nonempty (Advice.broadcastLanguage L).is_two_stage_advice ↔ L ∈ ℒ (CA_rt α)) ∧
    (Nonempty (Advice.broadcastLanguage L).weak_rt_closed ↔ L ∈ ℒ (CA_rt α)) ∧
    (Nonempty (Advice.broadcastLanguage L).rt_closed ↔ L ∈ ℒ (CA_rt α)) :=
  ⟨Advice.broadcastLanguage_two_stage_iff L,
    Advice.broadcastLanguage_weak_rt_closed_iff L, Advice.broadcastLanguage_rt_closed_iff L⟩

/-- The middle marker fails the finite-future-variation condition outright, strengthening
`result_middle_not_two_stage_advice`.

  **Proof idea.** Above a prefix of length `2 * k`, varying the suffix length moves
  the middle marker through at least `k` distinct positions, so at least `k`
  distinct advice prefixes are observable. No uniform bound survives. -/
theorem result_middle_not_finite_future_variation :
    ¬ (Advice.middle α).finite_future_variation :=
  Advice.middle_not_finite_future_variation

/-- General criterion for marker advice: a single moving marker destroys finite future
variation exactly when arbitrarily many marker positions remain reachable from arbitrarily
long prefixes.

  This separates sparse from dense revelation boundaries. `middle_exp` pins its marker to
  within a factor of four of the prefix length and *is* two-stage; `middle` and the
  logarithmic boundary do not and are not. -/
theorem result_from_len_marker_not_finite_future_variation (f : ℕ → Option ℕ)
    (hunbounded : ∀ N : ℕ, ∃ k, N ≤ (reachable_markers f k).card) :
    ¬ (Advice.from_len_marker (α := α) f).finite_future_variation :=
  from_len_marker_not_finite_future_variation f hunbounded

/-- The logarithmic revelation boundary is not two-stage. -/
theorem result_log_marker_not_two_stage :
    IsEmpty (Advice.log_marker α).is_two_stage_advice :=
  Advice.log_marker_not_two_stage

/-- A pulse divider marks `⌊log₂ n⌋`. The canonical cut for `(0,1/2)`
retains enough leading digits to recover this position from the prefix
length alone. The same example refutes the two-stage conjectures even
with spatial LT computability and state-space naturality. -/
theorem result_log_marker :
    Fractional.SingleStageAt Fractional.logBand (Advice.log_marker α) ∧
    (Advice.log_marker α).IsUniformlyLocallySimulatable ∧
    Nonempty (Advice.log_marker α).rt_closed ∧
    Nonempty (Advice.log_marker α).NaturalWeakRtClosed ∧
    Nonempty (Advice.log_marker α).IsLtAdvice ∧
    ¬(Advice.log_marker α).finite_future_variation ∧
    IsEmpty (Advice.log_marker α).is_two_stage_advice := by
  have layer := Fractional.logMarker_singleStage α
  have uniform := layer.simulatable
  exact ⟨layer, uniform, ⟨uniform.toRtClosed⟩, ⟨uniform.toNatural⟩,
    ⟨Fractional.LogCounter.logLinear α⟩, Advice.log_marker_not_finite_future_variation,
    result_log_marker_not_two_stage⟩

/-- In particular, a unary input alphabet suffices for strict inclusion. -/
theorem result_two_stage_strictly_below_single_stage_bool :
    Advice.twoStageAdvices α Bool ⊂ Fractional.singleStageAdvices α Bool :=
  Fractional.twoStage_ssubset_singleStage_bool α

/-- Historical conditional: the logarithmic marker now refutes the
hypothesis. This implication alone does not separate the time classes. -/
theorem result_two_stage_question_implies_rt_ne_lt
    (H : ∀ adv : Advice Unit Bool, adv.weak_rt_closed → adv.is_two_stage_advice) :
    ℒ (CA_rt Unit) ≠ ℒ (CA_lt Unit) :=
  ca_rt_ne_ca_lt_of_weak_rt_closed_imp_two_stage H

/-- The weaker finite-variation hypothesis is also false. -/
theorem result_finite_future_variation_question_implies_rt_ne_lt
    (H : ∀ adv : Advice Unit Bool, adv.weak_rt_closed → adv.finite_future_variation) :
    ℒ (CA_rt Unit) ≠ ℒ (CA_lt Unit) :=
  ca_rt_ne_ca_lt_of_weak_rt_closed_imp_finite_future_variation H

/-- Weak RT closure and finite RT disclosure imply a two-stage presentation.

  **Proof idea.** The leakage result turns the probe diary into an unadvised
  CART trace. The finite-state reconstruction supplied by finite disclosure
  is then exactly the second stage. -/
def result_is_two_stage_of_weak_rt_closed_and_finite_rt_disclosure :
    ∀ adv : Advice α Γ,
      adv.weak_rt_closed →
      adv.finite_rt_disclosure →
      adv.is_two_stage_advice :=
  is_two_stage_of_weak_rt_closed_and_finite_rt_disclosure

/-- Uniform RT closure and finite RT disclosure imply a two-stage
presentation, by specializing uniform closure to the identity refinement. -/
def result_is_two_stage_of_rt_closed_and_finite_rt_disclosure :
    ∀ adv : Advice α Γ,
      adv.rt_closed →
      adv.finite_rt_disclosure →
      adv.is_two_stage_advice :=
  is_two_stage_of_rt_closed_and_finite_rt_disclosure

/-- Every two-stage advice has finite RT disclosure.

  **Proof idea.** Probe the final output of the first-stage CART on each
  complete prefix. Its disclosure diary is exactly the CART trace, so the
  original right-to-left transducer reconstructs the advice. -/
def result_two_stage_has_finite_rt_disclosure :
    ∀ adv : Advice α Γ,
      adv.is_two_stage_advice → adv.finite_rt_disclosure :=
  fun _ htwoStage => htwoStage.finite_rt_disclosure

/-- Among weakly RT-closed advice, finite RT disclosure is equivalent to a
two-stage presentation. `Nonempty` turns the three witness structures into
propositions. -/
theorem result_weak_rt_closed_and_finite_rt_disclosure_iff_two_stage
    (adv : Advice α Γ) :
    Nonempty adv.weak_rt_closed ∧ Nonempty adv.finite_rt_disclosure ↔
      Nonempty adv.is_two_stage_advice :=
  weak_rt_closed_and_finite_rt_disclosure_iff_two_stage adv

/-- Uniform RT closure together with finite RT disclosure is equivalent to a
two-stage presentation. -/
theorem result_rt_closed_and_finite_rt_disclosure_iff_two_stage
    (adv : Advice α Γ) :
    Nonempty adv.rt_closed ∧ Nonempty adv.finite_rt_disclosure ↔
      Nonempty adv.is_two_stage_advice :=
  rt_closed_and_finite_rt_disclosure_iff_two_stage adv

/-- Every causal advice has finite RT disclosure, whether or not it is
RT-closed: probe the last advice symbol of each prefix and use the identity
right-to-left transducer. -/
def result_causal_has_finite_rt_disclosure :
    ∀ adv : Advice α Γ,
      adv.causal → adv.finite_rt_disclosure :=
  Advice.finite_rt_disclosure_of_causal

/-- Finite RT disclosure alone does not force a two-stage presentation.

  For any language `L` excluding `[]` and lying outside real-time CA, the
  causal advice `prefix_mem L` has finite RT disclosure. If it were two-stage,
  reading its final bit would give a real-time recognizer for `L`. It is
  therefore neither two-stage nor weakly or uniformly RT-closed. -/
theorem result_prefix_mem_separates_finite_rt_disclosure
    (L : Language α) [DecidablePred (· ∈ L)]
    (h_empty : [] ∉ L) (h_not_rt : L ∉ ℒ (CA_rt α)) :
    Nonempty (Advice.prefix_mem L).finite_rt_disclosure ∧
      IsEmpty (Advice.prefix_mem L).is_two_stage_advice ∧
      IsEmpty (Advice.prefix_mem L).weak_rt_closed ∧
      IsEmpty (Advice.prefix_mem L).rt_closed :=
  ⟨⟨Advice.prefix_mem_finite_rt_disclosure L⟩,
    Advice.prefix_mem_not_two_stage L h_empty h_not_rt,
    Advice.prefix_mem_not_weak_rt_closed L h_empty h_not_rt,
    Advice.prefix_mem_not_rt_closed L h_empty h_not_rt⟩

/-- Two-stage advice is closed under composition.

  **Proof idea.** Naive substitution produces the stages in the bad order
  `FST₂ ∘ CA₂ ∘ FST₁ ∘ CA₁`. The `backwards_fsm` construction commutes
  `CA₂` past `FST₁` by simulating the CA for every possible finite-state
  summary and letting a new FST select the correct branch. The two CA traces
  and the two finite-state scans can then each be composed. -/
theorem result_two_stage_closed_under_composition
    {Γ' : Type} [Alphabet Γ']
    (a1 : TwoStageAdvice α Γ') (a2 : TwoStageAdvice Γ' Γ) :
    (compose_two_stage a2 a1 : TwoStageAdvice α Γ).advice =
      a2.advice ∘ a1.advice :=
  compose_two_stage_spec a1 a2

/-- Uniformly RT-closed advice is closed under composition.

    **Proof idea.** To eliminate `f₂ (f₁ w)`, first lift the uniform closure of
    `f₂` to the decorated alphabet carrying both `f₁ w` and `w`. After
    reassociating and swapping the zipped tracks, eliminate `f₁` using its own
    closure. Uniformity is essential for that intermediate alphabet change. -/
noncomputable def result_rt_closed_compose_rt_closed
    {Γ' : Type} [Alphabet Γ']
    (f₁ : Advice α Γ') (f₂ : Advice Γ' Γ)
    (h₁ : f₁.rt_closed) (h₂ : f₂.rt_closed) :
    (f₁.compose f₂).rt_closed :=
  Advice.rt_closed_compose_rt_closed f₁ f₂ h₁ h₂

/-- Both annotations are available to the same real-time consumer. -/
def result_rt_closed_zip {Δ : Type} [Alphabet Δ] (A : Advice α Γ) (B : Advice α Δ)
    (hA : A.rt_closed) (hB : B.rt_closed) : (A.zip B).rt_closed :=
  Advice.rt_closed_zip A B hA hB

/-- The exponential-middle marker is computable in two stages. It marks the
    largest power of two `p` satisfying `2 * p ≤ w.length`.

    **Proof idea.** The first-stage CA trace marks every prefix whose length is
    a power of two, using the powers-of-two recognizer from Section 2. A
    finite-state scan from the right selects the second such marker, which is
    exactly the largest `p` with `2 * p ≤ w.length`. -/
def middle_exp_two_stage_advice :
    (Advice.middle_exp α).is_two_stage_advice :=
  CellularAutomata.middle_exp_two_stage_advice

/-- The ordinary middle-marker advice is not two-stage.

    **Proof idea.** Fix a long constant prefix. By choosing different suffix
    lengths, the middle marker induces arbitrarily many distinct observable
    prefix patterns. A two-stage representation can distinguish at most one
    such pattern per state of its finite-state second stage. Taking more
    patterns than states gives the contradiction. -/
theorem result_middle_not_two_stage_advice :
    IsEmpty (Advice.middle α).is_two_stage_advice :=
  middle_not_two_stage_advice

/-- Over a unary alphabet, middle-marker advice and width-two compression
  advice have equivalent weak real-time closure behavior.

  **Proof idea.** Explicit RT-closed post-processors translate each advice
  into the other. One direction extracts the middle marker from adjacent
  pairs. The other enriches the middle marker with parity and left-neighbor
  information, then reconstructs the adjacent pairs. Composing either
  post-processor preserves weak RT-closure. -/
theorem middle_weak_rt_closed_iff_compress2_weak_rt_closed_unary :
    Nonempty (Advice.middle Unit).weak_rt_closed ↔
    Nonempty (Advice.compress2 Unit).weak_rt_closed :=
  CellularAutomata.middle_weak_rt_closed_iff_compress2_weak_rt_closed_unary

/-- Real time equals linear time exactly when width-two compression advice can
  be eliminated from real-time recognizers.

  **Proof idea.** If `compress2` is weakly RT-closed, annotate each input with
  adjacent symbol pairs, use the factor-two block simulation to run any
  `CA_2n` machine in real time, and eliminate the annotation; Section 3 then
  gives all of `CA_lt`. Conversely, `compress2` itself is computable in
  linear time, so any real-time recognizer using it defines a linear-time
  language. Under `CA_rt = CA_lt`, that language has an unadvised real-time
  recognizer, which is precisely weak RT-closure. -/
theorem ca_rt_eq_ca_lt_iff_compress2_weak_rt_closed :
    ℒ (CA_rt α) = ℒ (CA_lt α) ↔
    Nonempty (Advice.compress2 α).weak_rt_closed :=
  CellularAutomata.ca_rt_eq_ca_lt_iff_compress2_weak_rt_closed

/-- **`CA_rt = CA_lt` weakly closes every `n`-time advice.**

  If the advice can be produced spatially by a cellular automaton in `n` steps,
  then an advised real-time recognizer becomes an unadvised proper-`2n`
  recognizer, hence a linear-time one; under `CA_rt = CA_lt` it becomes real
  time again, which is exactly weak RT-closure.

  In particular, refuting semantic closure for such an advice would
  separate the time classes. Refuting opaque compilation is not enough. -/
theorem weak_rt_closed_of_isNTimeAdvice {Γ : Type} [Alphabet Γ]
    (adv : Advice α Γ) (hAdv : adv.IsNTimeAdvice)
    (h : ℒ (CA_rt α) = ℒ (CA_lt α)) :
    Nonempty adv.weak_rt_closed :=
  CellularAutomata.Advice.weak_rt_closed_of_isNTimeAdvice adv hAdv h

/-- A homomorphism of cellular automata forces equality of the recognized languages,
  for every acceptance schema.

  **Proof idea.** The state map commutes with the local transition function, so it
  commutes with the global step and hence with every iterate. It also respects the
  initialisation and preserves the output projection, so both automata display the
  same symbol at every cell and every time step. Reading off the schema's cell and
  time gives equality of acceptance, hence of the languages. -/
theorem result_ca_hom_language_eq {schema : AcceptanceSchema} {C D : tCellAutomaton schema α}
    (f : tCellAutomaton.Hom C D) : D.L = C.L :=
  CellAutomaton.Hom.L_eq f

/-- Requiring an advice-elimination construction to be natural with respect to CA
  homomorphisms is vacuous: the choice-based witness already satisfies it.

  **Proof idea.** A homomorphism forces the two machines to have the same language,
  hence the same advised language. `of_language_eq` picks its output by choice from a
  predicate that mentions `C` only through the advised language, so by proof irrelevance
  it returns literally the same automaton on both sides, for which the identity map is a
  homomorphism. A useful uniformity notion must therefore constrain the *state space* of
  the output in terms of the state space of the input, as `Advice.NaturalWeakRtClosed`
  does. -/
theorem result_naturality_alone_is_vacuous {Γ : Type} [Alphabet Γ] {adv : Advice α Γ}
    (h : ℒ (CA_rt (α × Γ) + adv) = ℒ (CA_rt α)) :
    (Advice.WeakRtClosed.of_language_eq h).Natural :=
  of_language_eq_natural h

omit [Alphabet α] in
/-- Requiring the eliminating automaton to simulate the advised automaton cell by cell and
  step by step — preserving direct causality exactly — is instead far *too strong*: only
  letterwise advices qualify.

  **Proof idea.** At time `0` the decoder must already turn the simulator's initial cell
  into `C.embed (wₚ, adv(w)ₚ)`. But the simulator's cell `p` at time `0` is `S.embed wₚ`,
  which knows nothing but the letter at `p`. So two inputs agreeing at `p` give the same
  advice symbol there. -/
theorem result_exact_causal_simulation_forces_letterwise {β Γ : Type} {adv : Advice α Γ}
    {S : CellAutomaton α？ β} {C : CellAutomaton (α × Γ)？ β}
    (sim : adv.ExactCausalSimulation S C) (hinj : Function.Injective C.embed)
    {w w' : Word α} {p : ℕ} (hp : p < w.length) (hp' : p < w'.length) (hw : w[p] = w'[p]) :
    (adv w)[p]'(by simpa using hp) = (adv w')[p]'(by simpa using hp') :=
  sim.advice_letterwise hinj hp hp' hw

/-- Conversely every letterwise advice is exactly causally simulable, uniformly in the
  automaton, so the characterization above is exact and not vacuous.

  **Proof idea.** Fold the relabelling `a ↦ (a, g a)` into the initialisation and keep the
  state set and local rule of `C` unchanged; the two initial configurations then coincide. -/
def result_letterwise_is_exactly_causally_simulable {β Γ : Type} (g : α → Γ)
    (C : CellAutomaton (α × Γ)？ β) :
    (Advice.letterwise g).ExactCausalSimulation (relabelCA g C) C :=
  letterwise_exactCausalSimulation g C

/-! ### Effective disclosure and computation with suffix fuel

`finite_future_variation` and `finite_free_disclosure` are equivalent, and adding
`weak_rt_closed` to `finite_rt_disclosure` characterises two-stage advice. The
observability requirement cannot be dropped. -/

/-- On `0^r 1 ...`, mark offset `y` after the first one only for a valid
answer, and always mark it with enough fuel. Even arbitrary weak closure
cannot outperform one fractional cut in this protocol. -/
theorem result_one_shot_power (f : ℕ →. ℕ) (band : Fractional.Band) :
    (Partrec f ↔ ∃ A ∈ Fractional.prefixLTAdvices band Bool Bool, Fuel.OneShot f A) ∧
    (Partrec f ↔ ∃ A : Advice Bool Bool, Fuel.OneShot f A ∧ Nonempty A.weak_rt_closed) :=
  ⟨Fuel.partrec_iff_prefixLT f band,Fuel.partrec_iff_weak f⟩

/-- One fixed program evaluates `r = pair(code,input)` with whatever fuel
the word affords. Arbitrarily many field starts can restart it in parallel. -/
theorem result_universal_marker (band : Fractional.Band) :
    ∃ A : Advice Bool Bool, Fuel.OneShot Fuel.universal A ∧
      A ∈ Fractional.prefixLTAdvices band Bool Bool ∧ (Fields.each A).IsThreeStage ∧
      A.IsUniformlyLocallySimulatable ∧
      (∀ p, (Set.univ.image (fun s => rel_repr A p s)).encard ≤ 2) ∧
      Nonempty A.finite_free_disclosure ∧ ¬Nonempty A.finite_rt_disclosure :=
  Fuel.universal_advice band

/-- The obstruction is computability, not just the real-time bound. -/
theorem result_universal_marker_no_computable_probe {A : Advice Bool Bool}
    (h : Fuel.OneShot Fuel.universal A) (d : A.finite_free_disclosure) [Primcodable d.Δ] :
    ¬Computable d.probe.value :=
  h.no_computable_disclosure d

/-- Allow repeated writes and read each column in the limit, uniformly
over all sufficiently long suffixes. Even weak closure cannot exceed
limit computability in this protocol. -/
theorem result_revisable_power (g : ℕ → ℕ → Bool) :
    Fuel.LimitComputable g ↔
      ∃ B : Advice Bool Bool, Nonempty B.weak_rt_closed ∧ ∃ e, Fuel.Presents B e g :=
  Fuel.limit_iff_weak g

/-- One binary tape, restarted on arbitrary fields or on a binary batch
without flags. Moving just one suffix `1` at fixed length can select all
`2^k` possible values of a late `k`-bit window in the shared prefix. -/
theorem result_binary_tape (band : Fractional.Band) :
    ∃ A ∈ Fractional.prefixLTAdvices band Bool Bool, Fuel.IsUniversalTape A ∧
      (Fields.each A).IsThreeStage ∧ Fields.each A ∉ Fractional.finiteStageAdvices (Bool × Bool) Bool ∧
      let B := Fuel.Batch.run A
      B.IsThreeStage ∧ Nonempty B.retainInput.rt_closed ∧
      (∀ g, Fuel.LimitComputable g ↔ ∃ e, Fuel.Presents B e g) ∧
      Fuel.FullLate B ∧ B ∉ Fractional.finiteStageAdvices Bool Bool := by
  obtain ⟨A,mem,univ,fields,notFields,stage,tape,full,out⟩ := Fuel.binary_tape band
  exact ⟨A,mem,univ,fields,notFields,stage,⟨stage.uniform.retainInput.toRtClosed⟩,
    tape.limit_iff stage.uniform.toNatural.weak_rt_closed,full,out⟩

/-- Strong closure gives primitive recursive evaluation, not necessarily
a spatial LT transducer. One universal tape simulates the entire word
with sufficient padding and a unary encoding of the input. -/
theorem result_effective_advice [Primcodable α] (A : Advice α Bool) (cl : A.rt_closed)
    {B : Advice Bool Bool} (h : Fuel.IsUniversalTape B) :
    Primrec A.f ∧ ∃ e, ∀ u, ∃ N, ∀ w : Word Bool,
      w.idxOf true = Nat.pair e (Encodable.encode u) → N ≤ w.length →
      ((B w).drop (Nat.pair e (Encodable.encode u)+1)).take u.length = A u :=
  ⟨A.primrec_of_rt_closed cl,h.simulates_closed A cl⟩

/-- No input header at all. All fixed coordinates settle to a prescribed
stream exactly for limit-computable streams, while a moving window still
shows every finite pattern for arbitrarily late blocks of lengths. -/
theorem result_length_stream {d : ℕ → ℕ} (hd : Computable d) (u : ℕ → Bool) :
    Fuel.LimitComputable (fun _ => u) ↔
      ∃ A : Advice α Bool, A.IsThreeStage ∧ Fuel.LengthOnly A ∧ Fuel.FullLengths A d ∧
        ∀ i, Fuel.FixedBit A i (u i) :=
  Fuel.stream_iff α hd u

/-- Alternatively, pack the program, row and column into a fixed position.
One length-only advice then suffices for every limit-computable matrix.
Other positions need not converge. -/
theorem result_length_table {d : ℕ → ℕ} (hd : Computable d) :
    ∃ A : Advice α Bool, A.IsThreeStage ∧ Fuel.LengthOnly A ∧ Fuel.FullLengths A d ∧
      A ∉ Fractional.finiteStageAdvices α Bool ∧ Nonempty A.rt_closed ∧
      ∀ g, Fuel.LimitComputable g ↔
        ∃ e, ∀ x i, Fuel.FixedBit A (Nat.pair (Nat.pair e x) i) (g x i) := by
  obtain ⟨A,stage,len,full,table⟩ := Fuel.universal_table α hd
  exact ⟨A,stage,len,full,full.not_fractional,⟨stage.uniform.toRtClosed⟩,table⟩

/-- All fixed bits can settle even though no computable rule can
choose one correct sample length per bit. -/
theorem result_unary_no_samples {d : ℕ → ℕ} (hd : Computable d) :
    ∃ A : Advice Unit Bool, A.IsThreeStage ∧ Fuel.FullLengths A d ∧
      (∀ i, Fuel.FixedBit A i (Fuel.returnsZero i)) ∧
      ∀ W : ℕ → Word Unit, Computable W → ¬∀ i, (A (W i))[i]? = some (Fuel.returnsZero i) :=
  Fuel.no_sample_stream hd

/-- **Isolation.** Finite RT disclosure is exactly finite free disclosure plus the
requirement that *one* probe be observable by an advised real-time CA.

  Observability of the canonical index-translation probe would suffice,
  but the theorem does not require that particular probe. -/
theorem result_finite_rt_disclosure_iff_observable_free_disclosure (adv : Advice α Γ) :
    Nonempty adv.finite_rt_disclosure ↔
      ∃ h : adv.finite_free_disclosure, Nonempty h.probe.IsObservable :=
  Advice.finite_rt_disclosure_iff_observable_free_disclosure adv

/-- Future variation bounded by `1` is literally causality.

  Since causal advices have finite RT disclosure unconditionally
  (`result_causal_has_finite_rt_disclosure`), the smallest case of "does finite future
  variation imply finite RT disclosure?" holds. `result_universal_marker`
  shows it fails already at bound `2`. -/
theorem result_causal_iff_variation_le_one (adv : Advice α Γ) :
    adv.causal ↔
      ∀ p : Word α, (Set.univ.image (fun s : Word α => rel_repr adv p s)).encard ≤ 1 :=
  Advice.causal_iff_variation_le_one adv

/-- Every two-stage advice has finite future variation: the first stage's final-output
probe has finitely many values, and they determine the whole advice prefix. -/
theorem result_two_stage_has_finite_future_variation (adv : Advice α Γ)
    (h : adv.is_two_stage_advice) : adv.finite_future_variation :=
  h.finite_future_variation

/-- Finite future variation is closed under post-composition with a right-to-left finite
state transducer, so it can be used as a design tool for two-stage candidates. -/
theorem result_finite_future_variation_compose_fst {Γ₁ Γ₂ : Type} [Alphabet Γ₁] [Alphabet Γ₂]
    (adv : Advice α Γ₁) (h : adv.finite_future_variation) (M : FiniteStateTransducer Γ₁ Γ₂) :
    (adv.compose M.advice).finite_future_variation :=
  Advice.finite_future_variation_compose_fst h M

/-- **Under weak RT closure, the advice track gives probes no extra power.** A probe is
observable exactly when each of its fibers is a *plain* real-time language over `α`.

  One direction is free — a recognizer may always ignore the advice track. The other is
  exactly closure. -/
theorem result_observable_iff_fibers_ca_rt {Δ : Type} {adv : Advice α Γ}
    (hclosed : adv.weak_rt_closed) (probe : adv.FreeProbe Δ) :
    Nonempty probe.IsObservable ↔ ∀ d, {u : Word α | probe.value u = d} ∈ ℒ (CA_rt α) :=
  Advice.observable_iff_fibers_ca_rt hclosed probe

/-- For a weakly RT-closed advice a
two-stage presentation exists exactly when some finite free disclosure has all of its probe
fibers in `ℒ (CA_rt α)`. -/
theorem result_two_stage_iff_free_disclosure_with_rt_fibers (adv : Advice α Γ)
    (hclosed : adv.weak_rt_closed) :
    Nonempty adv.is_two_stage_advice ↔
      ∃ h : adv.finite_free_disclosure,
        ∀ d, {u : Word α | h.probe.value u = d} ∈ ℒ (CA_rt α) :=
  Advice.two_stage_iff_free_disclosure_with_rt_fibers adv hclosed

/-- **A weakly RT-closed advice cannot reveal information external to the input.** Reading
the last advice symbol is an advised real-time test, so closure forces the resulting language
of inputs to be plainly real-time.

  Contrapositively this refutes closure — and hence any two-stage presentation — for every
  advice whose last symbol encodes something a real-time CA cannot compute on its own. -/
theorem result_weak_rt_closed_last_symbol_language_ca_rt {adv : Advice α Γ}
    (hclosed : adv.weak_rt_closed) (c : Γ) : L_c adv c ∈ ℒ (CA_rt α) :=
  hclosed.last_symbol_language_ca_rt c

end TransducerAndAdviceResults

/-!
## Uniform local simulation

One program must work for every target CA, using its states only through
opaque registers and its embedding, transition and projection. Only the
endpoint at time `n-1` is prescribed. The compiler is allowed to retime,
pack and share work; it need not decode a whole space-time diagram.
-/

section UniformSimulationResults

open UniformLocal

omit [Alphabet α] in
/-- A three-register step removes one tick, without a dead-border
hypothesis. Static nesting removes any fixed delay. -/
theorem result_uniform_speedup {β : Type} (C : CellAutomaton (Option α) β)
    (w : Word α) (k t : ℕ) (ready : w.length ≤ t+1) :
    ((speedup α β k).compile C).trace w t = C.trace w (t+k) :=
  speedup_trace C w k t ready

/-- The program handles the entire promised domain, even when the packet
contract only holds above a fixed length threshold. -/
theorem result_uniform_packet_readout {A : Advice α Γ} {valid domain : Word α → Prop}
    (h : A.IsPacketReadoutOn valid) (N : ℕ)
    (eventual : ∀ w, domain w → N ≤ w.length → valid w) :
    A.IsUniformlyLocallySimulatableOn domain :=
  h.simulatable_of_eventual N eventual

/-- Scans speculate on a finite suffix state; traces use the width-three
packet producer. Their composition gives all two-stage advice. -/
theorem result_uniform_transducers :
    (∀ M : FiniteStateTransducer α Γ, M.advice.IsUniformlyLocallySimulatable) ∧
    (∀ C : CArtTransducer α Γ, C.advice.IsUniformlyLocallySimulatable) ∧
    Advice.twoStageAdvices α Γ ⊆ Advice.uniformlyLocallySimulatableAdvices α Γ :=
  ⟨scan_simulatable, CArtTransducer.simulatable, fun _ ⟨h⟩ => h.simulatable⟩

theorem result_uniform_comp {Δ : Type} [Alphabet Δ] {A : Advice α Γ} {B : Advice Γ Δ}
    (first : A.IsUniformlyLocallySimulatable) (second : B.IsUniformlyLocallySimulatable) :
    (A.compose B).IsUniformlyLocallySimulatable :=
  first.comp second

theorem result_uniform_zip {Δ : Type} [Alphabet Δ] {A : Advice α Γ} {B : Advice α Δ}
    (left : A.IsUniformlyLocallySimulatable) (right : B.IsUniformlyLocallySimulatable) :
    (A.zip B).IsUniformlyLocallySimulatable :=
  left.zip right

/-- Two different finite-stage syntaxes, both with genuine program
witnesses. This does not identify the two classes. -/
theorem result_uniform_pipelines :
    Fractional.finiteStageAdvices α Γ ⊆ Advice.uniformlyLocallySimulatableAdvices α Γ ∧
    Advice.finiteStageAdvices α Γ ⊆ Advice.uniformlyLocallySimulatableAdvices α Γ ∧
    Advice.uniformlyLocallySimulatableAdvices α Γ ⊆ Advice.rtClosedAdvices α Γ :=
  ⟨Fractional.finiteStage_subset_uniform, Advice.finiteStage_subset_uniform,
    Advice.uniform_subset_rtClosed⟩

/-- The fixed register layout is natural in target-state homomorphisms.
In addition, every input-retaining lift has bounded prefix-tree expansion. -/
theorem result_uniform_naturality_and_expansion {A : Advice α Γ}
    (h : A.IsUniformlyLocallySimulatable) :
    Nonempty A.NaturalWeakRtClosed ∧ StableExpansion A :=
  ⟨⟨h.toNatural⟩, .of_uniform h⟩

/-- Under bounded anticipation, weak semantic closure already suffices. -/
theorem result_bounded_anticipation_weak_iff_uniform {A : Advice α Γ}
    (h : A.BoundedAnticipation) :
    Nonempty A.weak_rt_closed ↔ A.IsUniformlyLocallySimulatable :=
  h.weak_iff_uniform

/-! ### Shared work, counted once per distinct dependency term -/

/-- A finite target can detect the removal of any one required term.
The same Boolean program must handle all those perturbations. -/
theorem result_uniform_volume_bound (p : Program (Option α) (Option Γ) Bool)
    {A : Advice α Γ} {domain : Word α → Prop}
    (correct : CellAutomaton.PreservesRtEndpointOn A domain p.compile)
    (batch : Finset (Word α)) (valid : ∀ w ∈ batch, domain w) :
    volume (batch.image A) ≤ volume batch * (p.cost 1 + p.cost 1) :=
  p.volume_bound correct batch valid

/-- Free dependency DAGs can be replaced exactly by prefix trees in
both tests. The second test allows arbitrary finite batches of inputs. -/
theorem result_volume_iff_prefix_expansion (A : Advice α Γ) :
    (QuadraticOnChains A ↔ LinearOnChains A) ∧
    (BoundedDistortion A ↔ LinearOnBatches A) :=
  ⟨quadratic_iff_linear A, distortion_iff_linear A⟩

/-- A single Boolean decoration detects every failure of the lifted test
for unary advice. Without labels, every batch lies on a single path. -/
theorem result_unary_expansion (A : Advice Unit Γ) :
    (BoundedDistortion A ↔ QuadraticOnChains A) ∧
    (StableExpansion A ↔ LinearOnIntervals A) ∧
    (StableExpansion A ↔ BoundedDistortion (A.lift (fun _ : Bool => ())).retainInput) :=
  ⟨unary_distortion_iff_quadratic A, stable_iff_intervals A,
    fun h => (h Bool _).distortion, fun h => h.linear.intervals.stable⟩

/-- Charge a marker at `p` once per visible prefix depth. The retained
test requires a linear bound on *every* interval, not just from zero. -/
theorem result_marker_geometry (α : Type) [Alphabet α] (f : ℕ → Option ℕ) :
    (QuadraticOnChains (Advice.from_len_marker (α := α) f) ↔
      ∃ K : ℕ, ∀ n, (markerArea f n).card ≤ (n+1)*K) ∧
    (StableExpansion (Advice.from_len_marker (α := α) f) ↔
      ∃ K : ℕ, ∀ m n, (markerAreaFrom f m n).card ≤ (n+1-m)*K) :=
  ⟨quadratic_marker_iff α f, stable_marker_iff α f⟩

theorem result_middle_cubic (w : Word α) (k : ℕ) (len : w.length = 6*k) :
    k^3 ≤ volume ((chain w).image (Advice.middle α)) :=
  middle_cubic w k len

/-- This already fails for a bare Boolean endpoint, with no alphabet
lifts or original input track supplied to the target. -/
theorem result_middle_obstruction (α : Type) [Alphabet α] :
    (¬∃ p : Program (Option α) (Option Bool) Bool,
      CellAutomaton.PreservesRtEndpointOn (Advice.middle α) (fun _ => True) p.compile) ∧
    ¬(Advice.middle α).IsUniformlyLocallySimulatable ∧
    Advice.middle α ∉ Fractional.finiteStageAdvices α Bool ∧
    ¬(Advice.middle α).IsFiniteStage :=
  ⟨Advice.middle_no_endpoint_program α, Advice.middle_not_uniformlyLocallySimulatable α,
    Advice.middle_not_finite_stages α⟩

/-- Even vanishing relative error along multiples of the denominator
is impossible. A fixed band does not impose that accuracy. -/
theorem result_fractional_marker_obstruction (α : Type) [Alphabet α]
    {a b : ℕ} {f : ℕ → Option ℕ} (ha : 0 < a) (hab : a < b)
    (tracks : TracksOnMultiples f a b) :
    ¬(Advice.from_len_marker (α := α) f).IsUniformlyLocallySimulatable :=
  tracks.not_uniform ha hab α

/-- Reversing at powers of two passes every lifted single-chain test,
but fails the bare branching test. -/
theorem result_dyadic_reversal_separation :
    QuadraticOnChains dyadicReversal ∧
    (∀ (σ : Type) [Alphabet σ] (π : σ → Bool),
      QuadraticOnChains (dyadicReversal.lift π).retainInput) ∧
    ¬BoundedDistortion dyadicReversal :=
  ⟨dyadicReversal_quadratic, fun _ _ π => dyadicReversal_lifted_quadratic π,
    dyadicReversal_unbounded⟩

theorem result_burst_marker_separation :
    BoundedDistortion burstMarker ∧ ¬StableExpansion burstMarker :=
  ⟨burst_distortion, burst_not_stable⟩

/-- Geometry is not sufficient. The counterexample broadcasts a decidable
language outside even unary LT, so it does not separate RT from LT. -/
theorem result_stable_expansion_insufficient :
    StableExpansion diagonalBroadcast ∧ IsEmpty diagonalBroadcast.weak_rt_closed :=
  diagonalBroadcast_spec

/-! ### What a semantic lower bound would require -/

theorem result_compression_obstruction (α : Type) [Alphabet α] :
    ¬QuadraticOnChains (Advice.compress2 α) ∧
    ¬(Advice.compress2 α).IsUniformlyLocallySimulatable :=
  ⟨Advice.compress2_not_quadratic α, Advice.compress2_not_uniformlyLocallySimulatable α⟩

/-- Transferring just the chain estimate to weak semantic closure would
separate the language classes on the given alphabet. -/
theorem result_rt_ne_lt_of_weak_quadratic
    (bound : ∀ A : Advice α (Option α × Option α), Nonempty A.weak_rt_closed →
      QuadraticOnChains A) :
    ℒ (CA_rt α) ≠ ℒ (CA_lt α) :=
  ca_rt_ne_ca_lt_of_weak_rt_closed_quadratic bound

/-- For unary inputs and weak closure, Boolean advice alone suffices. -/
theorem result_unary_rt_ne_lt_of_weak_quadratic
    (bound : ∀ A : Advice Unit Bool, Nonempty A.weak_rt_closed → QuadraticOnChains A) :
    ℒ (CA_rt Unit) ≠ ℒ (CA_lt Unit) :=
  unary_rt_ne_lt_of_weak_rt_closed_quadratic bound

/-- Strong closure quantifies over arbitrary lifts, so here the conclusion
excludes simultaneous collapse, not necessarily collapse on `Unit`. -/
theorem result_not_global_collapse_of_strong_quadratic
    (bound : ∀ A : Advice Unit Bool, Nonempty A.rt_closed → QuadraticOnChains A) :
    ¬∀ (σ : Type) [Alphabet σ], ℒ (CA_rt σ) = ℒ (CA_lt σ) :=
  not_global_collapse_of_rt_closed_quadratic bound

end UniformSimulationResults

/-!
## Chunked advice and prefix menus

A trace followed by a backward scan can emit bounded words instead of single
letters, with the original length required only after concatenation. A menu
at `p` must cover **all** continuations `s`: some whole entry must be a
prefix of `A (p ++ s)` of length at least `|p| - c |s|`.
-/

section ChunkedResults

variable {A : Advice α Γ}

/-- A single input letter may encode any fixed word, including the empty
word. The deadline is still measured on the unexpanded input. -/
theorem result_rt_inverse_homomorphism (f : α → Word Γ) {L : Language Γ}
    (rt : L ∈ ℒ (CA_rt Γ)) : List.flatMap f ⁻¹' L ∈ ℒ (CA_rt α) :=
  MenuTests.Test.iff_rt.mp ((MenuTests.Test.iff_rt.mpr rt).flatMap f)

theorem result_chunked_implications (A : Advice α Γ) :
    (A.IsChunked → A.IsUniformlyLocallySimulatable) ∧
    (A.IsUniformlyLocallySimulatable → Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c) :=
  ⟨Advice.IsChunked.uniform, Advice.IsUniformlyLocallySimulatable.closed_and_menu⟩

/-- On unary input a constant period between autonomous register updates
costs no power, even at the exact `n-1` deadline. -/
theorem result_unary_paced_iff_chunked (B : Advice Unit Γ) :
    (∃ k, 0 < k ∧ Advice.Unary.Paced B k) ↔ B.IsChunked :=
  Advice.Unary.paced_iff_chunked B

open Advice.Tiers in
/-- One real-time trace selects an old parent and all the installations.
The resulting suffix requests have bounded overlap and total linear
length. Their letters are not part of the decision trace. -/
theorem result_unary_tier_trace {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable) :
    ∃ c K w, Decisions B c K w ∧
      let e := edges (answers B) c K w
      e.Valid ∧ e.Width (rate c K) (K*K) ∧
      (∀ n, 0 < n → e.answer n = answers B n) ∧
      ∀ N, ∑ n ∈ Finset.range (N+1), (e.label n).length ≤ rate c K*(N*(K*K)) := by
  obtain ⟨c,K,w,d⟩ := of_uniform h
  exact ⟨c,K,w,d,d.plan⟩

open Advice.Unary in
/-- Print one request per deadline on a line in linear time. Chunking
is equivalent to printing just the requested suffixes, in deadline
order and last letter first within each suffix, with no delimiters. -/
theorem result_unary_flat_criterion {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable) :
    ∃ (d : ℕ → ℕ) (C : ℕ), (∀ n, d n ≤ n) ∧
      (∀ N, ∑ i ∈ Finset.range (N+1), d i ≤ C*N) ∧
      Printable (fun b => requests d (4*b-1)) ∧ (B.IsChunked ↔ Flat B d) :=
  flat_criterion h

open UniformLocal.Pace.Packing in
/-- A single table and fixed tests recover every requested unary suffix.
The column count, including repairs, is linear in the band size plus
the sum of the actual requests. It does not count elapsed time. -/
theorem result_unary_suffix_batch {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable) :
    ∃ (P : Kit Γ) (C : ℕ), P.Linear C ∧
      ∀ H n d, H ≤ n → n ≤ 2*H → d ≤ n →
        P.suffix H n d = (B (List.replicate n ())).drop (n-d) :=
  Kit.batch h

open UniformLocal.Pace.Packing in
/-- Shared lines for the direct probes, extraction, verification and
repair. This counts running the loaded lines, not generating the tapes,
updating the pages or putting the answers in order. -/
theorem result_unary_suffix_runs {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable) :
    ∃ (P : Kit Γ) (C : ℕ), ∀ b : Batch, 0 < b.H → b.Fits →
      b.rounds P ≤ C*(2*b.H+∑ n ∈ b.jobs, b.d n) ∧
      ∀ n ∈ b.jobs, b.word P n = ((B (List.replicate n ())).drop (b.start n)).map some :=
  Batch.runs h

open UniformLocal.Pace.Packing in
/-- The spaced extraction run pays for all rolling-page updates.
Every connected placement of the terminals supplies the exact
verification list, including repeated proposals. -/
theorem result_unary_page_runs {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable) :
    ∃ (P : Kit Γ) (C : ℕ), ∀ b : Batch, 0 < b.H → b.Fits →
      b.spaced P ≤ C*(2*b.H+∑ n ∈ b.jobs, b.d n) ∧ b.Feeds P ∧
      ∀ n ∈ b.jobs, b.word P n = ((B (List.replicate n ())).drop (b.start n)).map some :=
  Batch.paced h

open Advice.Unary in
/-- The same finite recipe for every horizon, with linear column and
record transfer bounds. The unconditional proof below instead prints
the requested letters directly from the forward ledger. -/
theorem result_unary_recipe {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable) :
    ∃ (P : Recipe Γ) (C : ℕ), P.Sound B ∧
      (∀ N, ∑ n ∈ Finset.Icc 1 N, P.columns n ≤ C*N) ∧
      (∀ n, ∑ i ∈ P.crossed n, P.demand i ≤ P.speed*(P.demand n*P.width)) ∧
      (Plannable P.plan → B.IsChunked) := by
  obtain ⟨P,ok⟩ := Recipe.exists_sound h
  obtain ⟨C,linear⟩ := ok.linear_columns
  exact ⟨P,C,ok,linear,ok.insertion,ok.of_plan⟩

open Advice.Coalescence in
/-- Reverse coalescence at every finite horizon, with one width bound
independent of the horizon. The sweep is not an autonomous generator. -/
theorem result_unary_coalescence {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable) :
    let y := fun n => B (List.replicate n ())
    ∃ c R, ∀ N, ∃ rows : ℕ → Finset Group, ∃ u, Playback y c N rows u ∧
      ∀ t, Layer y c N t (rows t) ∧ Refines (rows (t+1)) (rows t) ∧ (rows t).card ≤ R :=
  h.unary_sweep

open Advice.Suffixes in
/-- On unary input, schedule each output-trie vertex once, with bounded
work per microtick. An RT test recognizes the reused part of a given
answer at a marked positive depth. Neither assertion supplies RT links. -/
theorem result_unary_trie_schedule {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable) :
    let y := fun n => B (List.replicate n ())
    (∃ K c time, Schedule y K c time) ∧
    ∃ L ∈ ℒ (CA_rt Bool), ∀ n i, 0 < i → i ≤ n →
      (List.replicate i true ++ List.replicate (n-i) false ∈ L ↔ i ≤ reuse y n) := by
  obtain ⟨K,c,_,_,_,_,time,sched⟩ := h.unary_suffixes
  obtain ⟨P,test,spec⟩ := reuse_test h.closed_and_menu.1.some
  exact ⟨⟨K,c,time,sched⟩,⟨{w | P w},MenuTests.Test.iff_rt.mp test,spec⟩⟩

open UniformLocal.Pace UniformLocal.Pace.Visibility in
/-- A specific prefix menu from a labelled simulator and a retimed
table. The extra entries are the empty word and the answer on the
prefix itself. This counting result does not assume RT = LT. -/
theorem result_uniform_voting_menu (h : A.IsUniformlyLocallySimulatable) :
    ∃ T U : Machine α Γ,
      Advice.Smoothing.Predicts A (2*Ballot.loss T) (Ballot.menu T U A) ∧
      ∀ p, (Ballot.menu T U A p).card ≤ Ballot.scale U*Ballot.scale U+2 ∧
        ∀ x ∈ Ballot.menu T U A p, x.length ≤ p.length := by
  obtain ⟨T,U,predict⟩ := Ballot.of_uniform h
  exact ⟨T,U,predict,fun p => ⟨Ballot.size ..,Ballot.short T U A p⟩⟩

open Advice.Smoothing in
/-- Smooth any supplied family of prefix menus without increasing the
slope. The explicit clock pays for appending *or deleting* a suffix;
this is not yet a real-time test for bounded append-only links. -/
theorem result_prefix_menu_smoothing {K c : ℕ} {M : Word α → Finset (Word Γ)}
    (size : ∀ w, (M w).card ≤ K) (predict : Predicts A c M) :
    let m := normalize c size
    Predicts A c m.smooth ∧
    (∀ w, A w ∈ m.smooth w ∧ (m.smooth w).card ≤ m.width ∧ m.clock w ≤ m.rate*w.length) ∧
    ∀ w a, m.clock w ≤ m.clock (w ++ [a]) ∧
      ∀ x ∈ m.smooth (w ++ [a]), ∃ y ∈ m.smooth w, Edit (m.clock (w ++ [a])-m.clock w) y x :=
  smoothing size predict

open Chunks.Replay MenuTests in
/-- An eliminable stream of copies and edits suffices without any clock collapse.
There is no bound on the number of edits between two consecutive link signals.
The resulting append-only links have width at most `c+1`. -/
theorem result_chunked_of_edit_stream {J : Type} [Alphabet J] {c : ℕ}
    (cl : A.rt_closed)
    (raw : Word α → J → Word Γ) (pred : ∀ w, Predicts A c w (raw w))
    (nil : ∀ i, raw [] i = []) (code : Word α → List (Option (Action J Γ))) (first : code [] = [])
    (step : ∀ p a, ∃ steps : List (Action J Γ),
      code (p ++ [a]) = code p ++ steps.map some ++ [none] ∧
      steps.foldl act (raw p) = raw (p ++ [a]))
    (read : ∀ P, Test P → Test fun w => P (code w)) : A.IsChunkedAt c :=
  (Linker.observable raw pred nil code first step read).chunked cl

/-- Under binary collapse it suffices to search the original menus.
Neither a cumulative edit clock nor a readable command stream needs to
be supplied, and the slope is unchanged. -/
theorem result_chunked_of_searchable_menu {K c : ℕ} {M : Word α → Finset (Word Γ)}
    (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) (cl : A.rt_closed)
    (size : ∀ w, (M w).card ≤ K) (predict : Advice.Smoothing.Predicts A c M)
    (search : Indexed.Family M) : A.IsChunkedAt c :=
  Indexed.chunked_of_family collapse cl size predict search

/-- Under binary collapse the simulator's own voting menu is searchable.
No menu, edit tests or closure witness are required from the caller. -/
theorem result_chunked_iff_uniform_of_collapse (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (A : Advice α Γ) : A.IsChunked ↔ A.IsUniformlyLocallySimulatable :=
  Advice.chunked_iff_uniform_of_collapse collapse A

theorem result_restartable_eq_uniform_of_collapse (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    Fractional.restartableAdvices α Γ = Advice.uniformlyLocallySimulatableAdvices α Γ :=
  Set.ext fun A => Fractional.restartable_iff_chunked.trans
    (result_chunked_iff_uniform_of_collapse collapse A)

/-- A separation over any advice alphabets would separate the binary clocks. -/
theorem result_binary_strict_of_uniform_not_chunked (uniform : A.IsUniformlyLocallySimulatable)
    (outside : ¬A.IsChunked) : ℒ (CA_rt Bool) ⊂ ℒ (CA_lt Bool) :=
  ssubset_of_subset_of_ne ca_rt_subset_ca_lt fun collapse =>
    outside ((result_chunked_iff_uniform_of_collapse collapse A).mpr uniform)

open Advice.Unary in
/-- On one request schedule, fill every printable tail family whose
lengths have linear sum of squares. In particular the last `c * sqrt d`
letters (clipped to the request) are available for each fixed `c`. -/
theorem result_unary_interior {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable) :
    ∃ (d : ℕ → ℕ), (∀ t, d (t+1) ≤ t+1) ∧ Meter series (fun t => d (t+1)) ∧
      (∀ u, Tail d u → Flat B u ∧ (B.IsChunked ↔ Frames series (core B d u))) ∧
      (∀ c, Flat B (edge c d)) ∧
      (Fits series (fun t => d (t+1)*d (t+1)) → B.IsChunked) :=
  interior h

open Advice.Unary in
/-- One finite printer fills every suffix in deadline order, including
all preparation, verification, repair and reordering. The ledger
supplies sizes and trunk advances, not the requested letters. -/
theorem result_unary_ledger_printer {B : Advice Unit Γ} (h : B.IsUniformlyLocallySimulatable)
    {I : Type} [Alphabet I] {e : Edges I Γ} (plan : e.Ledger) : Flat B e.lengths :=
  plan.flat h

/-- Unary input, arbitrary output alphabet. No clock collapse, supplied
planner, or effectiveness hypothesis on prefix menus is needed. -/
theorem result_unary_chunked_iff_uniform (B : Advice Unit Γ) :
    B.IsChunked ↔ B.IsUniformlyLocallySimulatable :=
  Advice.unary_chunked_iff_uniform B

theorem result_unary_restartable_eq_uniform :
    Fractional.restartableAdvices Unit Γ = Advice.uniformlyLocallySimulatableAdvices Unit Γ :=
  Set.ext fun B => Fractional.restartable_iff_chunked.trans (result_unary_chunked_iff_uniform B)

/-- At each RT cut commit the still unwritten part of the answer on the
whole prefix. No increase in the number of letters per step is needed. -/
theorem result_chunked_splice {c : ℕ} (h : A.IsChunkedAt c)
    {L : Language α} (rt : L ∈ ℒ (CA_rt α)) : (A.splice L).IsChunkedAt c :=
  h.splice rt

/-- Append a fixed suffix and keep only the original number of output letters. -/
theorem result_chunked_fixed_future {c : ℕ} (h : A.IsChunkedAt c) (z : Word α) :
    (A.fixedFuture z).IsChunkedAt c :=
  h.fixedFuture z

open Advice.TwoHistories in
/-- For each advice with two exact predictions, the two first-change
markers and the checked reader are necessary as well as sufficient. -/
theorem result_chunked_two_histories_pointwise {B : Advice Bool Γ}
    (cl : B.rt_closed) (m : B.HasPrefixMenu 2 0) (blank : Γ) :
    B.IsChunked ↔ (∀ a, (jump B a).IsChunked) ∧ (checked B blank).IsChunked :=
  Advice.chunked_iff_jumps_and_checked cl m blank

/-- Two exact histories reduce to a single history on nonblank answers
and a single possible marked position inside each input prefix. -/
theorem result_chunked_two_histories :
    (∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu 2 0 → A.IsChunked) ↔
    (∀ A : Advice Bool Bool, A.rt_closed → A.HasLiveMenu false 0 → A.IsChunked) ∧
    (∀ M : Advice Bool Bool, M.rt_closed → M.OneSite → M.IsChunked) :=
  Advice.two_converse_iff_live_and_oneSite

/-- Forecast the sequence of piece labels only for short continuations.
Plain menus allow arbitrary forecasts. For chunks require spatial LT
forecasts with RT one-letter edit tests, not a graph test for the labels. -/
theorem result_chunked_near_forecasts (A : Advice α Γ) :
    ((∃ K c, A.HasPrefixMenu K c) ↔
      ∃ (X : Type) (_ : Alphabet X) (B : Advice α X), A.IsExpansionOf B ∧ Fractional.Near B) ∧
    (A.IsChunked ↔ Nonempty A.rt_closed ∧
      ∃ (X : Type) (_ : Alphabet X) (B : Advice α X), A.IsExpansionOf B ∧ Fractional.HasNearCover B) :=
  ⟨Advice.prefixMenu_iff_near_expansion, Advice.chunked_iff_closed_and_near_expansion⟩

/-- The hypothesis here is just the proposed converse for binary advice
with two exact predictions. Even without it, bounded projection implies
collapse, and the unique-witness case implies every fixed bound. -/
theorem result_bounded_images {K : ℕ} (pos : 0 < K) :
    (RtBoundedImages 1 → RtBoundedImages K) ∧
    (RtBoundedImages K → ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) ∧
    ((∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu 2 0 → A.IsChunked) →
      ℒ (CA_rt Bool) = ℒ (CA_lt Bool) → RtBoundedImages K) :=
  ⟨fun unique => unique.of_unique K,fun images => images.collapse pos Bool,
    fun claim => (boundedImages_iff_collapse_of_two claim pos).mpr⟩

/-- First erase an arbitrary certificate track. If at most one answer
remains per input, an RT list cover may add a bounded number of spurious
answers. The list hypothesis itself implies binary language collapse. -/
theorem result_chunked_list_cover :
    RtListCover 1 ↔ ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ∧
      ∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu 2 0 → A.IsChunked :=
  listCover_iff_collapse_and_two

open Chunks.Retiming in
/-- The checked copy always has width three. Its slope-one menus
and width-two readers transfer with the same parameter `2*r+7`. -/
theorem result_chunked_retiming (graph : A.graph_language ∈ ℒ (CA_rt (α × Γ))) (r : ℕ) :
    let B := advice r A
    B.IsChunkedAt 2 ∧
    ((∃ K, B.HasPrefixMenu K 1) ↔ ∃ K, A.HasPrefixMenu K (2*r+7)) ∧
    (B.IsChunkedAt 1 ↔ A.IsChunkedAt (2*r+7)) :=
  ⟨wide graph r,menu_iff A r,narrow_iff graph r⟩

open Chunks.BinaryGuard in
/-- Both alphabets can be binary if the spacing is allowed to vary.
The guard checks the graph, not the existence of a menu or a reader. -/
theorem result_chunked_binary_retiming (A : Advice Bool Bool)
    (graph : A.graph_language ∈ ℒ (CA_rt Pair)) :
    (∀ r, (advice r A).IsChunkedAt 2) ∧
    ((∃ r K, (advice r A).HasPrefixMenu K 1) ↔ ∃ K c, A.HasPrefixMenu K c) ∧
    ((∃ r, (advice r A).IsChunkedAt 1) ↔ A.IsChunked) :=
  ⟨wide graph,menu_iff A,narrow_iff graph⟩

/-- Under binary collapse, even the single nonblank prediction case
of narrowing from three letters to two gives the list-cover property. -/
theorem result_list_cover_narrowing :
    RtListCover 1 ↔ ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ∧
      ∀ B : Advice Bool Bool, B.IsChunkedAt 2 → B.HasLiveMenu false 1 → B.IsChunkedAt 1 :=
  listCover_iff_collapse_and_narrowing

/-- The list hypothesis recovers chunks at every positive slope, even
though there is no effectiveness requirement on the menu. -/
theorem result_chunked_exact_width (lists : RtListCover 1) (A : Advice α Γ) {c : ℕ} (pos : 0 < c) :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ ∃ K, A.HasPrefixMenu K c :=
  Advice.chunkedAt_iff_closed_and_menu_of_listCover lists pos

/-- With spatial LT instead of RT closure, no collapse premise is needed
for the equivalences. Sparse futures need only unique-witness projection. -/
theorem result_spatial_menu_reductions :
    (RtBoundedImages 1 ↔
      ∀ (X Y : Type) [Alphabet X] [Alphabet Y] (A : Advice X Y), A.HasSparseFutures →
        (A.IsChunked ↔ Nonempty A.IsLtAdvice ∧ ∃ K c, A.HasPrefixMenu K c)) ∧
    (RtListCover 1 ↔
      ∀ (X Y : Type) [Alphabet X] [Alphabet Y] (A : Advice X Y),
        A.IsChunked ↔ Nonempty A.IsLtAdvice ∧ ∃ K c, A.HasPrefixMenu K c) ∧
    (RtListCover 1 ↔
      ∀ A : Advice Bool Bool, Nonempty A.IsLtAdvice → A.HasPrefixMenu 2 0 → A.IsChunked) :=
  ⟨unique_images_iff_sparse_spatial,listCover_iff_spatial_menu,listCover_iff_spatial_two⟩

/-- One language compares two marked positions of a prefix. There are
boundedly many classes, and each input admits a factorization of its answer
into pieces constant on the classes of every prefix. No class names or
factorizations have to be computed. The RT version preserves the width. -/
theorem result_chunked_pair_language (A : Advice α Γ) (c : ℕ) :
    ((∃ K, A.HasPrefixMenu K c) ↔ A.HasPairMenuAt Set.univ c) ∧
    (A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧
      A.HasPairMenuAt (ℒ (CA_rt (PairMenu.Marked α))) c) :=
  ⟨Advice.prefixMenu_iff_pairMenuAt, Advice.chunkedAt_iff_closed_and_pairMenu⟩

/-- Alternatively, use a prefix-closed language of annotations by short
pieces, with boundedly many annotations per input. The RT version requires
that projecting away the pieces after any RT test gives an RT language. -/
theorem result_chunked_prefix_language (A : Advice α Γ) (c : ℕ) :
    ((∃ K, A.HasPrefixMenu K c) ↔ A.HasPrefixLanguageAt Set.univ c) ∧
    (A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ A.HasPrefixLanguageAt (ℒ (CA_rt α)) c) :=
  ⟨Advice.prefixMenu_iff_prefixLanguageAt, Advice.chunkedAt_iff_closed_and_prefixLanguage⟩

/-- **Exact language criterion.** Each entry extends some previous entry
by at most `c+1` letters. Test the equalities for all such short edits in
real time. No test for the right entry is supplied: closure gives a graph
test, which selects the correct prediction on the complete word. -/
theorem result_chunked_iff_closed_and_rt_edits (A : Advice α Γ) :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ A.HasMenuIn (ℒ (CA_rt α)) :=
  Advice.chunked_iff_closed_and_menuIn_rt

/-- Even nondeterministic updates suffice. Only one slot per input must
contain the answer among a bounded number of distinct words. Other slots
and the number of paths are unrestricted. -/
theorem result_chunked_list_languages (A : Advice α Γ) :
    ((∃ K c, A.HasPrefixMenu K c) ↔ A.HasListMenu Set.univ) ∧
    (A.IsChunked ↔ Nonempty A.rt_closed ∧ A.HasListMenu (ℒ (CA_rt α))) :=
  ⟨Advice.prefixMenu_iff_lists, Advice.chunked_iff_closed_and_lists⟩

/-- At fixed slope, linking alone costs nothing. Real-time edit languages
give exactly the matching width bound under strong closure. -/
theorem result_menu_edits_at (cl : A.rt_closed) (c : ℕ) :
    ((∃ K, A.HasPrefixMenu K c) ↔ A.HasMenuInAt Set.univ c) ∧
    (A.IsChunkedAt c ↔ A.HasMenuInAt (ℒ (CA_rt α)) c) :=
  ⟨Advice.prefixMenu_iff_menuIn_univ_at,
    Advice.chunkedAt_iff_closed_and_menuIn_rt.trans (and_iff_right ⟨cl⟩)⟩

/-- For actual input cuts, separate incompatible requests for the same
color. Unrestricted separators mean disjointness; RT separators suffice
without assuming closure or supplying a graph test. -/
theorem result_chunked_cut_languages (A : Advice α Γ) :
    ((∃ K c, A.HasPrefixMenu K c) ↔ A.HasSeparatedCuts Set.univ) ∧
    (A.IsChunked ↔ A.HasSeparatedCuts (ℒ (CA_rt α))) :=
  ⟨Advice.prefixMenu_iff_separatedCuts, Advice.chunked_iff_separatedCuts⟩

/-- Positive slack bounds the suffix search. Primitive recursive instead
of real-time separators give exactly effective advice with plain menus. -/
theorem result_primitive_cut_languages [Primcodable α] [Primcodable Γ] (A : Advice α Γ) :
    A.HasSeparatedCuts (Advice.primitiveTests α) ↔ Primrec A.f ∧ ∃ K c, A.HasPrefixMenu K c :=
  Advice.primitiveCuts_iff

/-- A single prediction is causality. Finitely many fixed suffixes
witnessing all reachable prefixes also suffice for a converse. -/
theorem result_menu_special_cases (A : Advice α Γ) :
    (∀ c, Nonempty A.is_cart_advice ↔ Nonempty A.rt_closed ∧ A.HasPrefixMenu 1 c) ∧
    (A.HasFiniteWitnesses →
      (A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c)) :=
  ⟨Advice.cart_iff_closed_and_one, Advice.HasFiniteWitnesses.chunked_iff_closed_and_menu⟩

theorem result_chunked_spatial (h : A.IsChunked) :
    Nonempty (A.IsTimeAdvice (fun n => 5*n)) :=
  h.spatial

/-- Fold an answer on a checked packed copy. Two predictions at zero
slack suffice, but producing chunks recovers a spatial LT computation
for the original, unrestricted advice. -/
theorem result_folded_menu (cl : A.rt_closed) :
    let B := Chunks.PackedCopy.folded A
    Nonempty B.rt_closed ∧ B.HasPrefixMenu 2 0 ∧ (B.IsChunked ↔ Nonempty A.IsLtAdvice) :=
  ⟨Chunks.PackedCopy.folded_closed cl, Chunks.PackedCopy.folded_menu A,
    Chunks.PackedCopy.folded_chunked_iff_lt⟩

theorem result_chunk_width_hierarchy (c : ℕ) :
    ∃ A : Advice Bool Bool, A.IsChunkedAt (c+1) ∧ A.HasPrefixMenu 2 (c+1) ∧
      (∀ K, ¬ A.HasPrefixMenu K c) ∧ ¬ A.IsChunkedAt c :=
  Chunks.sharp c

/-- At zero slack one cannot insist on preserving the slope when
making the cuts effective, even for an already chunked binary advice. -/
theorem result_zero_slack_not_computable :
    ∃ A : Advice Bool Bool, A.IsChunked ∧ Nonempty A.rt_closed ∧ A.HasPrefixMenu 2 0 ∧
      A.HasSeparatedCutsAt (Advice.primitiveTests Bool) 1 ∧
      ¬ A.HasSeparatedCutsAt (Advice.computableTests Bool) 0 :=
  Chunks.zero_slack_not_computable

open UniformLocal UniformLocal.Pace UniformLocal.Pace.Packing in
/-- In one run, distinct full terms above three fifths of the target
length force many distinct places displaying a long prefix. The
constant is independent of the gain `W`; the threshold is not. -/
theorem result_opaque_packing {T : Table (Option α) (Option Γ)}
    {D n d W : ℕ} {w : Word α} (cost : Bounds T D) (shorter : w.length ≤ n)
    (le : d ≤ n) (pos : 0 < W) (room : threshold T D W ≤ d)
    (Y : Finset (Word Γ)) (hits : ∀ y ∈ Y, Early T w n y) :
    W*(n*Y.card) ≤ overhead D*(occupied T w d Y).card :=
  Packing.early cost shorter le pos room Y hits

open UniformLocal.Pace UniformLocal.Pace.Packing in
/-- For each input lift one covering table works for all labelled
jobs. Charge `2^G` for a word having any full term at height at least
`31*n/50` before the last `G` columns. The total charge is linear in
the band height and the sum of the lengths of the job suffixes. -/
theorem result_uniform_confinement {σ : Type} [Alphabet σ]
    (h : A.IsUniformlyLocallySimulatable) (π : σ → α) :
    ∃ (T : Packing.Reader σ Γ) (D C : ℕ), T.Covers (A.lift π).retainInput ∧ Bounds T D ∧
      DiscardBudget T (A.lift π) D C :=
  Packing.confinement h π

end ChunkedResults

end CellularAutomata.results
