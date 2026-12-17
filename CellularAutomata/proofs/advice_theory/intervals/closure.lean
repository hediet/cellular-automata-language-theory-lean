import CellularAutomata.proofs.advice_theory.intervals.deadline
import CellularAutomata.proofs.advice_theory.local_horizon.guard
import CellularAutomata.proofs.uniform_local.pipelines

namespace CellularAutomata.Intervals

open CellAutomaton MarkedPrefix LT LocalHorizon Strip

variable {α Γ σ : Type} [Alphabet α] [Alphabet Γ] [Alphabet σ]
  {F : Advice α Γ} {D K : ℕ} {blank : Γ}

private def events {q : ℕ} [NeZero q] (hq : 2 ≤ q) (hF : F.IsLtAdvice) (blank : Γ) :=
  FirstOutput.C ((slots hF hq blank).map_project readyBlock)

private theorem emit {q : ℕ} [NeZero q] (hq : 2 ≤ q) (hF : F.IsLtAdvice)
    (wide : hF.c*D ≤ q-1) {w : Word (Letter α)} {y : Word Γ}
    (plan : Plan D K F blank w y) (len : y.length = w.length) (hne : w ≠ []) (p : ℕ) :
    ∃ τ, (p < packetCount q w.length → τ ≤ deadline q hF.c K w.length) ∧
      ∀ t, (events hq hF blank).comp w t p =
        if t = τ then some (fun i : Fin q => y[p*q+i.val]?.getD blank) else none := by
  choose times bound spec using slot_ready hq hF wide plan len hne p
  let τ := Finset.univ.sup times
  refine ⟨τ,?_,?_⟩
  · intro hp
    apply Finset.sup_le
    intro i _
    apply (bound i).trans
    have := Nat.mul_le_mul_left (q-1) hp.le
    unfold arrival deadline startup
    omega
  · apply FirstOutput.comp_spec
    intro t
    rw [comp_of_map_project]
    by_cases h : τ ≤ t
    · rw [ite_eq_left h,← readyBlock_some]
      apply congrArg readyBlock
      funext i
      rw [spec i,ite_eq_left ((Finset.le_sup (f := times) (Finset.mem_univ i)).trans h)]
    · rw [ite_eq_right h]
      have no : ¬∀ i, ((slots hF hq blank).comp w t p i).isSome := by
        intro all
        apply h
        apply Finset.sup_le
        intro i _
        have hi := all i
        rw [spec i] at hi
        split at hi <;> simp_all
      simp only [readyBlock,dite_eq_right no]

/-- One finite packet machine works for every valid tagging. Its exact
output is determined by the tags, without a decomposition or a clock input. -/
theorem packet (hF : F.IsLtAdvice) (blank : Γ) (D K : ℕ) :
    ∃ machine : PacketReadoutMachine (Letter α) Γ,
      ∃ contract : machine.RTContractOn
        (fun w => ∃ y, y.length = w.length ∧ Plan D K F blank w y),
      ∀ w y, y.length = w.length → Plan D K F blank w y → contract.readout w = y := by
  classical
  let q := hF.c*D+2
  have hq : 2 ≤ q := by unfold q;omega
  have wide : hF.c*D ≤ q-1 := by unfold q;omega
  let _ : NeZero q := ⟨by omega⟩
  let E := events hq hF blank
  let m : PacketReadoutMachine (Letter α) Γ := {
    width := q, width_ge_two := hq
    clock := E.map_project Option.isSome
    data := E.map_project (fun e => e.getD (fun _ => blank)) }
  let time := fun (w : Word (Letter α)) (p : ℕ) => if h : ∃ t, (E.comp w t p).isSome then
    h.choose else 0
  have atTime (w : Word (Letter α)) (y : Word Γ) (len : y.length = w.length)
      (plan : Plan D K F blank w y) (hne : w ≠ []) (p : ℕ) :
      (p < packetCount q w.length → time w p ≤ deadline q hF.c K w.length) ∧
      ∀ t, E.comp w t p = if t = time w p then
        some (fun i : Fin q => y[p*q+i.val]?.getD blank) else none := by
    obtain ⟨τ,bound,spec⟩ := emit hq hF wide plan len hne p
    have hex : ∃ t, (E.comp w t p).isSome := ⟨τ,by simp [E,spec]⟩
    have eq : time w p = τ := by
      dsimp only [time]
      rw [dite_eq_left hex]
      have h := hex.choose_spec
      rw [spec] at h
      split at h <;> simp_all
    rw [eq]
    exact ⟨bound,spec⟩
  let c : m.RTContractOn (fun w => ∃ y, y.length = w.length ∧ Plan D K F blank w y) := {
    startup := startup q hF.c K
    startup_ge_width := Nat.le_add_right ..
    time := time
    fires := by
      rintro w ⟨y,len,plan⟩ hne t p
      change (E.map_project Option.isSome).comp w t p = _
      rw [comp_of_map_project,(atTime w y len plan hne p).2]
      split <;> simp_all
    deadline := by
      rintro w ⟨y,len,plan⟩ hne p
      exact (atTime w y len plan hne p).1 }
  refine ⟨m,c,?_⟩
  intro w y len plan
  apply List.ext_getElem (by simp [len])
  intro i hi _
  have hin : i < w.length := by simpa using hi
  rw [c.readout_getElem w i hin]
  change ((E.map_project (fun e => e.getD (fun _ => blank))).comp w
    (time w (i/q)) (↑(i/q):ℤ)) ⟨i%q,Nat.mod_lt _ (by omega)⟩ = _
  rw [comp_of_map_project,(atTime w y len plan (List.ne_nil_of_length_pos (by omega)) _).2]
  simp [Nat.div_add_mod',show i < y.length by omega]

variable {prep : Advice σ (Letter α)} {A : Advice σ Γ}

/-- Arbitrary many disjoint tagged LT computations with global tail slack.
The preparation is eliminated after the packet simulation, also on lifts. -/
theorem closed (hF : F.IsLtAdvice) (hp : prep.rt_closed)
    (plan : ∀ w, Plan D K F blank (prep w) (A w)) : Nonempty A.rt_closed := by
  obtain ⟨m,c,spec⟩ := packet hF blank D K
  let yes : CArtTransducer (Letter α) Bool :=
    { Q := Unit, embed := fun _ => (), δ := fun _ _ _ => (), project := fun _ => true }
  let h : RealizableHorizon (Letter α)
      (fun v => v ∈ Set.range prep.f ∧ yes.trace v (v.length-1)) := {
    time := c.time, clock := m.clock
    fires := by
      rintro _ ⟨⟨w,rfl⟩,_⟩
      exact c.fires _ ⟨A w,by simp,plan w⟩ }
  have budget : RTAdmissibleHorizon m.width c.startup h := by
    refine ⟨m.width_ge_two,c.startup_ge_width,?_⟩
    rintro _ ⟨⟨w,rfl⟩,_⟩
    exact c.deadline _ ⟨A w,by simp,plan w⟩
  have eq : A = prep.compose (guarded yes (readout m.width h m.data) blank) := by
    apply advice_eq_iff
    funext w
    exact (spec _ _ (by simp) (plan w)).symm
  rw [eq]
  exact ⟨guarded_closed prep hp yes h m.data budget blank⟩

theorem uniform (hF : F.IsLtAdvice) (hp : prep.IsUniformlyLocallySimulatable)
    (plan : ∀ w, Plan D K F blank (prep w) (A w)) : A.IsUniformlyLocallySimulatable := by
  obtain ⟨m,c,spec⟩ := packet hF blank D K
  have eq : A = prep.compose c.readout := by
    apply advice_eq_iff
    funext w
    exact (spec _ _ (by simp) (plan w)).symm
  rw [eq]
  exact hp.compOn c.simulatable (fun w => ⟨A w,by simp,plan w⟩)

/-- Two-stage tags need just one locally clocked packet layer. -/
theorem threeStage (hF : F.IsLtAdvice) (hp : prep.IsTwoStageAdvice)
    (plan : ∀ w, Plan D K F blank (prep w) (A w)) : A.IsThreeStage := by
  obtain ⟨before,rfl⟩ := hp
  obtain ⟨m,c,spec⟩ := packet hF blank D K
  let restricted := c.restrict (· ∈ Set.range before.advice) (by
    rintro _ ⟨w,rfl⟩
    exact ⟨A w,by simp,plan w⟩)
  let after := ca_to_two_stage (ca_trace_id_word Γ)
  refine ⟨⟨_,_,before,m,restricted,after⟩,?_⟩
  apply advice_eq_iff
  funext w
  change (ca_to_two_stage (ca_trace_id_word Γ)).advice (c.readout (before.advice w)) = _
  rw [ca_to_two_stage_spec,ca_trace_id_scan_temporal]
  exact spec _ _ (by simp) (plan w)

end CellularAutomata.Intervals
