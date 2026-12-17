import CellularAutomata.proofs.advice_theory.fuel.characterization
import CellularAutomata.proofs.advice_theory.finite_future_variation_iff_free_disclosure

/-!
# A one-marker counterexample to finite RT disclosure

For a purported computable probe and a scan with `K` states, compute the
diary on the `K+1` zeros just after the first one. The unknown future may
choose any incoming scan state. Some singleton marker on this window is
still missing. The missing offset is a total computable function of the
number of leading zeros, so the universal evaluator agrees with it on
some input. Extending that input forces exactly the missing pattern.
-/

namespace CellularAutomata.Fuel

open Nat.Partrec Denumerable Encodable Fractional

def universal (r : ℕ) : Part ℕ := (ofNat Code r.unpair.1).eval r.unpair.2

@[simp] theorem universal_pair (c : Code) (n : ℕ) :
    universal (Nat.pair (encode c) n) = c.eval n := by
  simp [universal]

theorem universal_partrec : Partrec universal :=
  Code.eval_part.comp (((Primrec.ofNat Code).comp (Primrec.fst.comp .unpair)).to_comp)
    (Primrec.snd.comp .unpair).to_comp

theorem universal_meets {g : ℕ → ℕ} (hg : Computable g) :
    ∃ r, g r ∈ universal r := by
  have diagonal := hg.comp (Primrec₂.natPair.comp .id .id).to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp diagonal.partrec)
  refine ⟨Nat.pair (encode c) (encode c),?_⟩
  rw [universal_pair,hc]
  exact Part.mem_some _

variable {A : Advice Bool Bool}

private def Shows (n : ℕ) (w : Word Bool) (i : Fin n) : Prop :=
  ∀ j : Fin n, w[j.val]? = some true ↔ j = i

private theorem missing {Δ : Type} (M : FiniteStateTransducer Δ Bool)
    (n : ℕ) (hn : Fintype.card M.Q < n) (v : List.Vector Δ n) :
    ∃ i : Fin n, ∀ q, ¬Shows n (M.scanr_q q v.toList) i := by
  by_contra! hit
  choose q hq using hit
  have inj : Function.Injective q := by
    intro i j e
    have a := (hq i i).mpr rfl
    rw [e] at a
    exact (hq j i).mp a
  have := Fintype.card_le_of_injective q inj
  rw [Fintype.card_fin] at this
  exact hn.not_ge this

private theorem scan_drop {Δ : Type} (M : FiniteStateTransducer Δ Bool) (q : M.Q)
    (v : Word Δ) (i : ℕ) (hi : i ≤ v.length) :
    (M.scanr_q q v).drop i = M.scanr_q q (v.drop i) := by
  conv => lhs; arg 2; rw [← List.take_append_drop i v]
  rw [FiniteStateTransducer.scanr_q_append]
  exact List.drop_left' (by simp [hi])

/-- Every free disclosure of this advice needs a noncomputable probe,
regardless of how its finite observation alphabet is numbered. -/
theorem OneShot.no_computable_disclosure (h : OneShot universal A)
    (d : A.finite_free_disclosure) [Primcodable d.Δ] : ¬ Computable d.probe.value := by
  intro computable
  let n := Fintype.card d.M.Q + 1
  let block := fun r => query r (List.replicate n false)
  have len (r : ℕ) : (block r).length = r+1+n := by simp [block]
  let entry := fun (i : Fin n) (r : ℕ) => d.probe.value ((block r).take (r+1+i.val+1))
  let window := fun r => List.Vector.ofFn fun i => entry i r
  have effective (i : Fin n) : Computable (entry i) :=
    computable.comp (Primrec.list_take.comp
      (Primrec.succ.comp (Primrec.nat_add.comp Primrec.succ (.const i.val)))
      (query_primrec.comp .id (.const _))).to_comp
  have diary (r : ℕ) :
      (d.probe.disclosure (block r)).drop (r+1) = (window r).toList := by
    rw [show (window r).toList = List.ofFn (fun i => entry i r) from List.Vector.toList_ofFn _]
    apply List.ext_getElem (by simp [len,n])
    intro i _ _
    rw [List.getElem_drop,Advice.FreeProbe.disclosure_getElem,List.getElem_ofFn]
  choose chooseOffset absent using missing d.M n (Nat.lt_succ_self _)
  have select : Computable fun r => (chooseOffset (window r)).val :=
    (Primrec.dom_finite (fun v => (chooseOffset v).val)).to_comp.comp
      (Computable.vector_ofFn effective)
  obtain ⟨r,hit⟩ := universal_meets select
  let y := chooseOffset (window r)
  obtain ⟨N,complete⟩ := h.complete r y hit
  let tail := List.replicate N false
  have start : (block r ++ tail).idxOf true = r := by
    rw [List.idxOf_append_of_mem (by simp [block,query])]
    exact query_start _ _
  have forced : Shows n ((rel_repr A (block r) tail).drop (r+1)) y := by
    intro j
    rw [List.getElem?_drop,rel_repr,List.getElem?_take_of_lt
      (show r+1+j.val < (block r).length by rw [len]; omega)]
    constructor
    · intro e
      obtain ⟨z,hz,eq⟩ := h.sound _ _ e
      rw [start] at hz eq
      have : z = y.val := Part.mem_unique hz hit
      exact Fin.ext (by omega)
    · rintro rfl
      exact complete _ start (by simp [tail])
  rw [free_disclosure_rel_repr_eq d,scan_drop d.M _ _ _ (by simp [len]),diary] at forced
  exact absent (window r) _ forced

theorem OneShot.not_twoStage (h : OneShot universal A) : ¬Nonempty A.IsTwoStageAdvice := by
  rintro ⟨⟨T,rfl⟩⟩
  let coding : Primcodable T.β := Primcodable.ofEquiv _ (Fintype.equivFin T.β)
  apply @OneShot.no_computable_disclosure T.advice h
    T.finite_rt_disclosure.finite_free_disclosure coding
  exact (T.C.primrec_trace.comp .id (Primrec.nat_sub.comp .list_length (.const 1))).to_comp

theorem OneShot.not_rt_disclosure (h : OneShot universal A) (cl : A.weak_rt_closed) :
    ¬Nonempty A.finite_rt_disclosure :=
  fun d => h.not_twoStage ((weak_rt_closed_and_finite_rt_disclosure_iff_two_stage A).mp ⟨⟨cl⟩,d⟩)

/-- A single finite machine interprets unboundedly many programs and inputs.
It defeats effective disclosure even though its future variation is at most
two. The selector is fixed independently of the program and the input. -/
theorem universal_advice (band : Band) :
    ∃ A : Advice Bool Bool, OneShot universal A ∧ A ∈ prefixLTAdvices band Bool Bool ∧
      (Fields.each A).IsThreeStage ∧ A.IsUniformlyLocallySimulatable ∧
      (∀ p, (Set.univ.image (fun s => rel_repr A p s)).encard ≤ 2) ∧
      Nonempty A.finite_free_disclosure ∧ ¬Nonempty A.finite_rt_disclosure := by
  obtain ⟨A,h,mem,fields⟩ := construct universal_partrec band
  have uniform := (prefixLT_subset_singleStageAt band mem).simulatable
  exact ⟨A,h,mem,fields,uniform,h.variation,
    (Advice.finite_future_variation_iff_nonempty_finite_free_disclosure A).mp h.finite,
    h.not_rt_disclosure uniform.toNatural.weak_rt_closed⟩

end CellularAutomata.Fuel
