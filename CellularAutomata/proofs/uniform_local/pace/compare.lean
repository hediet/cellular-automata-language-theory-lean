import CellularAutomata.proofs.advice_theory.chunks.guesses
import CellularAutomata.proofs.uniform_local.centered.equivalence

/-!
# Comparing two unchecked chunk outputs

The two expansions need not have the input length, the same length,
or matching chunk boundaries. Collect their packets independently.
At time `n-p` cell `p` has seen its entire stream, so a single diagonal
conjunction suffices. Save the extra tick only at the endpoint.
-/

namespace CellularAutomata.Chunks

open CellAutomaton UniformLocal

variable {α X Γ : Type} [Alphabet Γ] {q : ℕ}

set_option synthInstance.maxSize 1024

namespace Compare

private def check (C : CArtTransducer X Bool) : CArtTransducer X Bool where
  Q := C.Q × Bool
  embed a := (C.embed a,C.project (C.embed a))
  δ l m r :=
    let s := C.δ l.1 m.1 r.1
    (s,C.project s && r.2)
  project := Prod.snd

private theorem diagonal (C : CArtTransducer X Bool) (v : Word X) (t : ℕ) (z : ℤ) :
    ((check C).nextt v t z).2 = true ↔
      ∀ p ≤ t, C.comp v (t-p) (z+p) = true := by
  have raw (u : ℕ) (i : ℤ) : ((check C).nextt v u i).1 = C.nextt v u i := by
    induction u generalizing i with
    | zero => rfl
    | succ u ih =>
      rw [nextt_succ,next_apply,nextt_succ,next_apply]
      change C.δ _ _ _ = _
      rw [ih,ih,ih]
  induction t generalizing z with
  | zero => simp [check,comp_apply,embed_config]
  | succ t ih =>
    have step : ((check C).nextt v (t+1) z).2 =
        (C.comp v (t+1) z && ((check C).nextt v t (z+1)).2) := by
      rw [comp_apply,← raw,nextt_succ,next_apply];rfl
    rw [step,Bool.and_eq_true]
    refine (and_congr Iff.rfl (ih (z+1))).trans ?_
    constructor
    · rintro ⟨now,prev⟩ (_|p) hp
      · simpa using now
      · rw [Nat.succ_sub_succ_eq_sub,show z+↑(p+1:ℕ) = z+1+p by omega]
        exact prev p (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega),fun p hp => ?_⟩
      simpa only [Nat.succ_sub_succ_eq_sub,show z+↑(p+1:ℕ) = z+1+p by omega]
        using h (p+1) (by omega)

private def packet (q : ℕ) (y : Word Γ) (p : ℕ) :=
  if q*p < y.length then some (block q y (q*p)) else none

omit [Alphabet Γ] in
private theorem injective [NeZero q] {y z : Word Γ}
    (h : ∀ p, packet q y p = packet q z p) : y = z := by
  apply List.ext_getElem?
  intro i
  let j : Fin q := ⟨i%q,Nat.mod_lt _ (NeZero.pos _)⟩
  have read (u : Word Γ) : (packet q u (i/q)).bind (· j) = u[i]? := by
    have eq := Nat.div_add_mod i q
    rw [packet]
    split
    · simp [block,j,eq]
    · rw [List.getElem?_eq_none (by omega)];rfl
  rw [← read,← read z,h]

private theorem complete [Alphabet X] [NeZero q] (f : X → Word Γ)
    (width : ∀ a, 2*(f a).length ≤ q) (x : Word X) (p : ℕ) :
    (collect (Packet q Γ)).comp ((prepare f q).advice x) (x.length-p) p =
      packet q (x.flatMap f) p ∧
    (x.length < p → packet q (x.flatMap f) p = none) := by
  obtain ⟨s,only⟩ := train_exact f x width
  by_cases hit : q*p < (x.flatMap f).length
  · have inside := s.inside p hit
    rw [advice_len] at inside
    rw [s.collected p hit,packet,ite_eq_left hit,ite_eq_left (by omega)]
    exact ⟨rfl,by omega⟩
  · rw [s.exhausted only p (by omega),packet,ite_eq_right hit]
    exact ⟨rfl,fun _ => rfl⟩

private abbrev Pair (q : ℕ) (Γ : Type) := Option (Packet q Γ) × Option (Packet q Γ)

private def test (q : ℕ) (Γ : Type) [Alphabet Γ] : CArtTransducer (Pair q Γ) Bool :=
  let D := collect (Packet q Γ)
  ((D.map_embed (Option.map Prod.fst)) ⨂ (D.map_embed (Option.map Prod.snd))).map_project
    fun a => decide (a.1 = a.2)

private theorem run {Y : Type} [Alphabet X] [Alphabet Y] [NeZero q]
    (f : X → Word Γ) (g : Y → Word Γ) (hf : ∀ a, 2*(f a).length ≤ q)
    (hg : ∀ b, 2*(g b).length ≤ q) (x : Word X) (y : Word Y)
    (n : ℕ) (hx : x.length = n) (hy : y.length = n) :
    (check (test q Γ)).trace (((prepare f q).advice x) ⨂ ((prepare g q).advice y)) n = true ↔
      x.flatMap f = y.flatMap g := by
  let v := ((prepare f q).advice x) ⨂ ((prepare g q).advice y)
  have size : ((prepare f q).advice x).length = ((prepare g q).advice y).length := by
    simp [hx,hy]
  have entry (p : ℕ) : (test q Γ).comp v (n-p) (0+p) = true ↔
      packet q (x.flatMap f) p = packet q (y.flatMap g) p := by
    have l := (complete f hf x p).1
    have r := (complete g hg y p).1
    rw [hx] at l
    rw [hy] at r
    rw [test,comp_of_map_project,ca_zip_comp,decide_eq_true_eq,zero_add]
    rw [← l,← r]
    simp only [comp_apply,map_embed_nextt_word,v,List.map_fst_zip size.le,List.map_snd_zip size.ge]
    rfl
  have diag : (check (test q Γ)).trace v n = true ↔
      ∀ p ≤ n, (test q Γ).comp v (n-p) (0+p) = true :=
    diagonal _ _ _ _
  rw [diag]
  simp only [entry]
  constructor
  · intro h
    apply injective (q := q)
    intro p
    rcases le_or_gt p n with le|gt
    · exact h p le
    · rw [(complete f hf x p).2 (by omega),(complete g hg y p).2 (by omega)]
  · exact fun eq p _ => congrArg (packet q · p) eq

end Compare

open Compare in
theorem Guess.equal_rt [Alphabet α] {u v : Word α → Word Γ} (h : Guess u) (k : Guess v) :
    {w | u w = v w} ∈ ℒ (CA_rt α) := by
  obtain ⟨X,finX,T,f,first⟩ := h
  obtain ⟨Y,finY,U,g,second⟩ := k
  let q := 1 + Finset.univ.sup (fun a => 2*(f a).length) +
    Finset.univ.sup (fun b => 2*(g b).length)
  let _ : NeZero q := ⟨by unfold q;omega⟩
  have hf (a) : 2*(f a).length ≤ q :=
    (Finset.le_sup (f := fun a => 2*(f a).length) (Finset.mem_univ a)).trans
      (by unfold q;omega)
  have hg (b) : 2*(g b).length ≤ q :=
    (Finset.le_sup (f := fun b => 2*(g b).length) (Finset.mem_univ b)).trans
      (by unfold q;omega)
  let V := zip_two_stage (compose_two_stage (prepare f q) T) (compose_two_stage (prepare g q) U)
  obtain ⟨M,_,ok⟩ := (show V.advice.IsTwoStageAdvice from ⟨V,rfl⟩).centered
  let C := (saveOne (Pair q Γ) Bool).compile (check (test q Γ))
  refine ℒ_CA_rt_iff.mpr ⟨fix_empty true (toRtCa (M.compile C)),?_⟩
  ext w
  rw [Set.mem_ofPred_eq]
  by_cases ne : w = []
  · simp [ne,← first,← second]
  have use : (M.compile C).trace w (w.length-1) = true ↔ u w = v w := by
    rw [ok Bool C w trivial ne]
    unfold C
    rw [saveOne_trace _ _ _ (by simp;omega),
      Nat.sub_add_cancel (List.length_pos_of_ne_nil ne)]
    simp only [V,zip_spec,compose_two_stage_spec,Function.comp_apply]
    rw [run f g hf hg _ _ _ (advice_len ..) (advice_len ..),first,second]
  simp [ne]
  rw [← trace_L]
  exact use

end CellularAutomata.Chunks
