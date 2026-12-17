import CellularAutomata.proofs.advice_theory.local_horizon.closure

namespace CellularAutomata.LocalHorizon

open CellAutomaton

variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

/-- Use the packet computation only when a parallel RT test accepts.
The test need not decide the promise before any of the packets fire. -/
def guarded (test : CArtTransducer α Bool) (A : Advice α Γ) (blank : Γ) : Advice α Γ where
  f w := if test.trace w (w.length-1) then A w else List.replicate w.length blank
  len w := by split <;> simp

noncomputable def guarded_closed {q κ : ℕ} [NeZero q] {σ : Type} [Alphabet σ]
    (prep : Advice σ α) (closed : prep.rt_closed)
    (test : CArtTransducer α Bool)
    (h : RealizableHorizon α (fun w => w ∈ Set.range prep.f ∧ test.trace w (w.length-1)))
    (data : CellAutomaton (Option α) (Fin q → Γ))
    (budget : RTAdmissibleHorizon q κ h) (blank : Γ) :
    (prep.compose (guarded test (readout q h data) blank)).rt_closed := by
  intro β _ π
  let view : β × α → α := Prod.snd
  let forget : (β × α) × Γ → β × Γ := fun x => (x.1.1,x.2)
  let prod := Normalize.producer κ (lift h view) (data.map_embed (Option.map view))
    (admissible_lift h view budget)
  let simulate (target : CA_rt (β × Γ)) :=
    toRtCa (((test.map_embed (Option.map view)) ⨂
      (prod.consumer (target.map_embed forget).toCellAutomaton) ⨂
      (target.map_embed (fun x : β × α => (x.1,blank))).toCellAutomaton).map_project
        fun (ok,yes,no) => if ok then yes else no)
  apply MarkedPrefix.weakRtClosed_of_eventual_marked_simulators _ _ (closed β π) 1 simulate
  intro target w hn
  let A := prep.compose (guarded test (readout q h data) blank)
  let v := (prep.lift π).annotate w
  have hv : v.map view = prep (w.map π) := List.map_snd_zip (by simp [Advice.lift])
  have lv : v.length = w.length := by simp [v,Advice.annotate]
  change _ = true ↔ target.toCellAutomaton.trace ((A.lift π).annotate w)
    (((A.lift π).annotate w).length-1) = true
  let result := ((test.map_embed (Option.map view)) ⨂
      (prod.consumer (target.map_embed forget).toCellAutomaton) ⨂
      (target.map_embed (fun x : β × α => (x.1,blank))).toCellAutomaton).trace v (v.length-1)
  change (if result.1 then result.2.1 else result.2.2) = true ↔ _
  simp only [result,ca_zip_trac,map_embed_trace,hv,lv]
  have len : ((A.lift π).annotate w).length = w.length := by simp [Advice.annotate]
  rw [len]
  split
  next ok =>
    have final := prod.trace_final (target.map_embed forget).toCellAutomaton v
      ⟨⟨w.map π,hv.symm⟩,by rw [hv]; simpa using ok⟩
      (List.ne_nil_of_length_pos (by omega))
    have eq : (Normalize.annotated (lift h view) (data.map_embed (Option.map view)) v).map forget =
        (A.lift π).annotate w := by
      change ((readout q (lift h view) _).annotate v).map forget = _
      rw [readout_lift]
      apply List.ext_getElem (by simp [Advice.annotate,lv])
      intro i _ _
      simp only [Advice.annotate,Advice.lift,hv]
      simp [A,Advice.compose,guarded,ok,forget,v,Advice.annotate]
    rw [lv] at final
    rw [final, tCellAutomaton.map_embed, map_embed_trace,eq]
  next no =>
    have eq : (A.lift π).annotate w = v.map (fun x => (x.1,blank)) := by
      apply List.ext_getElem (by simp [len,lv])
      intro i _ _
      simp [A,Advice.compose,Advice.annotate,Advice.lift,guarded,no,v]
    rw [eq]
    exact Iff.of_eq (congrArg (· = true)
      (map_embed_trace target.toCellAutomaton (fun x => (x.1,blank)) v (w.length-1)))

end CellularAutomata.LocalHorizon
