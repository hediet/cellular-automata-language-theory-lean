import CellularAutomata.Model
import CellularAutomata.results

/-! The public theorems, stated independently in `Challenge.lean`. For the conditional
algorithms, `collapse_of_binary` gives equality over the interpreter's token alphabet.
The interpreter can then use a reversed copy of each prefix to answer a different
query at each selected deadline. Both algorithms compile these answers into array programs. -/

namespace CellularAutomata.Publication
open Cslib.Automata.CA Cslib.Complexity

private noncomputable abbrev alphabet (α : Type) [Finite α] [Nonempty α] : Alphabet α where
  dec := Classical.typeDecidableEq α
  fin := Fintype.ofFinite α
  inh := Classical.inhabited_of_nonempty inferInstance

private theorem trace_iff {α β : Type} {f : List α → List β} :
    f ∈ Transductions α β ↔ ∃ C : CellAutomaton (Option α) β, f = C.trace_rt := by
  constructor
  · rintro ⟨Q, finite, init, rule, read, h⟩
    let _ : Nonempty Q := ⟨init none⟩
    let _ := alphabet Q
    exact ⟨⟨Q, rule, init, read⟩, funext h⟩
  · rintro ⟨C, rfl⟩
    exact ⟨C.Q, inferInstance, C.embed, C.δ, C.project, fun _ => rfl⟩

-- A language-level inclusion gives a compiler by choosing one witness per consumer.
private theorem elimination {α β : Type} [Alphabet α] [Alphabet β] (a : Advice α β) :
    WeaklyRTClosed a.f ↔ Nonempty a.weak_rt_closed := by
  unfold WeaklyRTClosed
  rw [Frontier.realTime_eq, Frontier.realTime_eq]
  constructor
  · rintro ⟨_, h⟩
    have existsMachine (C : CA_rt (α × β)) :
        ∃ D : CA_rt α, D.L = {w | C.accepts (a.annotate w)} := by
      obtain ⟨D, eq⟩ := h C.L ⟨C, rfl⟩
      exact ⟨D, eq.symm⟩
    choose compile spec using existsMachine
    exact ⟨⟨compile, spec⟩⟩
  · rintro ⟨compiler⟩
    refine ⟨a.len, ?_⟩
    rintro _ ⟨C, rfl⟩
    exact ⟨compiler.map C, (compiler.spec C).symm⟩

private theorem lifted {α β : Type} [Alphabet α] [Alphabet β] (a : Advice α β)
    (h : a.rt_closed) : RTClosed a.f := by
  intro γ finite nonempty π
  let _ := alphabet γ
  exact (elimination (a.lift π)).mpr ⟨h γ π⟩

theorem trace_composition {α β γ : Type} [Finite α] [Nonempty α]
    [Finite β] [Nonempty β] [Finite γ] [Nonempty γ] {f : List α → List β} {g : List β → List γ}
    (hf : f ∈ Transductions α β) (hg : g ∈ Transductions β γ) :
    g ∘ f ∈ Transductions α γ := by
  let _ := alphabet α
  let _ := alphabet β
  let _ := alphabet γ
  obtain ⟨C, rfl⟩ := trace_iff.mp hf
  obtain ⟨D, rfl⟩ := trace_iff.mp hg
  exact trace_iff.mpr ⟨_, (results.result_rt_transducers_closed_under_composition C D).symm⟩

theorem prefix_decisions {α : Type} [Finite α] [Nonempty α]
    (A : Language α) (h : A ∈ realTime α) :
    RTClosed (prefixDecisions A) := by
  let _ := alphabet α
  rw [Frontier.realTime_eq] at h
  obtain ⟨C, rfl⟩ := h
  have eq : prefixDecisions C.L = (Advice.prefix_mem C.L).f := by
    funext w
    apply List.ext_getElem
    · simp [prefixDecisions, Advice.prefix_mem]
    · intro i hi hj
      apply Bool.eq_iff_iff.mpr
      simp [prefixDecisions, Advice.prefix_mem, List.extract_eq_take_drop]
  change RTClosed (prefixDecisions C.L)
  rw [eq]
  exact lifted _ (results.result_advice_prefix_mem_is_two_stage_advice C).rt_closed

theorem logarithmic_marker (α : Type) [Finite α] [Nonempty α] :
    RTClosed (logMarker (α := α)) := by
  let _ := alphabet α
  exact lifted (Advice.log_marker α) (Classical.choice (results.result_log_marker (α := α)).2.2.1)

theorem collapse_iff_compression (α : Type) [Finite α] [Nonempty α] :
    realTime α = linearTime α ↔ WeaklyRTClosed (compress₂ (α := α)) := by
  let _ := alphabet α
  rw [Frontier.realTime_eq, Frontier.linearTime_eq]
  exact ca_rt_eq_ca_lt_iff_compress2_weak_rt_closed.trans (elimination (Advice.compress2 α)).symm

theorem unary_collapse_iff_middle :
    realTime Unit = linearTime Unit ↔ WeaklyRTClosed middle := by
  rw [Frontier.realTime_eq, Frontier.linearTime_eq]
  calc
    _ ↔ Nonempty (Advice.compress2 Unit).weak_rt_closed :=
      ca_rt_eq_ca_lt_iff_compress2_weak_rt_closed
    _ ↔ Nonempty (Advice.middle Unit).weak_rt_closed :=
      results.middle_weak_rt_closed_iff_compress2_weak_rt_closed_unary.symm
    _ ↔ WeaklyRTClosed middle := (elimination (Advice.middle Unit)).symm

theorem binary_reversal :
    realTime Bool = linearTime Bool ↔ ∀ L ∈ realTime Bool, L.reverse ∈ realTime Bool := by
  rw [Frontier.realTime_eq, Frontier.linearTime_eq, results.result_binary_iff_reversal]
  constructor
  · exact fun closed L h => closed ⟨L, h, rfl⟩
  · rintro closed _ ⟨L, h, rfl⟩
    exact closed L h

theorem collapse_of_binary (h : realTime Bool = linearTime Bool)
    (α : Type) [Finite α] [Nonempty α] : realTime α = linearTime α := by
  let _ := alphabet α
  rw [Frontier.realTime_eq, Frontier.linearTime_eq] at h ⊢
  exact results.result_collapse_of_binary h

theorem ibarra_jiang :
    (∀ (α : Type) [Finite α] [Nonempty α], realTime α = linearTime α) ↔
    (∀ (α : Type) [Finite α] [Nonempty α], ∀ L ∈ realTime α, L.reverse ∈ realTime α) := by
  constructor
  · intro collapse α finite nonempty L hL
    let _ := alphabet α
    have all : ∀ (β : Type) [Alphabet β], ℒ (CA_rt β) = ℒ (CA_lt β) := by
      intro β _
      rw [← Frontier.realTime_eq, ← Frontier.linearTime_eq]
      exact collapse β
    rw [Frontier.realTime_eq] at hL ⊢
    have closed := results.result_rt_eq_lt_iff_rt_eq_rt_rev.mp all α
    rw [closed]
    exact ⟨L, hL, rfl⟩
  · intro closed α finite nonempty
    exact collapse_of_binary (binary_reversal.mpr (closed Bool)) α

private theorem header_iff {P : ℕ → List Projection.Byte} :
    Projection.Header P ↔ Separation.Header.Pattern P := by
  constructor
  · intro pattern
    induction pattern with
    | literal u => exact .literal u
    | power u => exact .power u
    | append _ _ left right => exact .append left right
  · intro pattern
    induction pattern with
    | literal u => exact .literal u
    | power u => exact .power u
    | append _ _ left right => exact .append left right

theorem projection_preserves_rt {A B : Language Bool} (h : Projection.Reduces A B)
    (rt : B ∈ realTime Bool) : A ∈ realTime Bool := by
  obtain ⟨P, pattern, spec⟩ := h
  rw [Frontier.realTime_eq] at rt ⊢
  exact Separation.Target.Reduces.rt ⟨P, header_iff.mp pattern, spec⟩ rt

theorem single_reversal :
    ∃ L ∈ realTime Bool, L.reverse ∈ linearTime Bool ∧
      (∀ u w, w ∈ L.reverse → u ++ w ∈ L.reverse) ∧
      (∀ A ∈ linearTime Bool, Projection.Reduces A L.reverse) ∧
      (realTime Bool = linearTime Bool ↔ L.reverse ∈ realTime Bool) := by
  rw [Frontier.realTime_eq, Frontier.linearTime_eq]
  refine ⟨Separation.Target.machine.L, ⟨Separation.Target.machine, rfl⟩,
    Separation.Target.linear, Separation.Target.prepend, ?_, Separation.Target.binary_iff⟩
  intro A lt
  obtain ⟨P, pattern, spec⟩ := Separation.Target.complete lt
  exact ⟨P, header_iff.mpr pattern, spec⟩

theorem qbf_speedup (h : realTime Bool = linearTime Bool) :
    DecidableInPowerExpTime Prenex.language Prenex.encoding Prenex.binders (1/2) := by
  rw [Frontier.realTime_eq, Frontier.linearTime_eq] at h
  exact Separation.multitape_fastQBF_of_binary_collapse h

theorem qbf_hard_of_weakETH : WeakETH → QBFHardness :=
  Frontier.qbf_hard_of_weakETH

theorem ne_of_qbf_hard : QBFHardness → realTime Bool ≠ linearTime Bool :=
  fun hard collapse => hard (qbf_speedup collapse)

theorem ne_of_weakETH : WeakETH → realTime Bool ≠ linearTime Bool :=
  ne_of_qbf_hard ∘ qbf_hard_of_weakETH

theorem orbit_speedup (h : realTime Bool = linearTime Bool) :
    ∃ c : ℕ, 1 < c ∧ DecidableInExpTime Orbit.language Orbit.encoding Sigma.fst (1 - 1 / c) :=
  Frontier.orbit_speedup_of_binary_collapse h

theorem configuration_speedup (h : realTime Bool = linearTime Bool) :
    ∃ c : ℕ, 1 < c ∧ ∀ {α : Type} (enc : α ↪ List Bool) (s : ℕ → ℕ),
      ∀ A ∈ ConfigurationSpace enc s,
        DecidableInExpTime A enc (fun x => s (enc x).length) (1 - 1 / c) :=
  Frontier.exact_width_of_binary_collapse h

end CellularAutomata.Publication
