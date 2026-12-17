import CellularAutomata.proofs.uniform_local.moving.scan
import CellularAutomata.proofs.uniform_local.centered.equivalence
import CellularAutomata.proofs.uniform_local.queries.hit

/-!
# Sparse exact-term covers

The computation may move on both sides of the input's left end. Only
one successful route per word needs to have low ranks. Marks are made
by a fixed finite CA on the original word, not supplied with the input.
-/

namespace CellularAutomata.UniformLocal.Table

open CellAutomaton Motion
open Flat (near)

variable {α Γ : Type} (T : Table (Option α) (Option Γ))

def guide : Guide T.Request T.Event Γ := fun i e =>
  let c := T.instruction i e
  (c.1.map fun j => (j.1,some (some j.2)), c.2)

private theorem prev (w : Word α) (t : ℕ) (p : ℤ) (d : Fin 3) :
    near (T.run w t (p-1)) (T.run w t p) (T.run w t (p+1)) d =
      T.run w t (p+move d) := by
  fin_cases d <;> simp [near,move,sub_eq_add_neg]

variable [Alphabet α] [Alphabet Γ] (M : CArtTransducer α Bool)

theorem route_eq (w : Word α) (t : ℕ) (p : ℤ) (i : T.Request) :
    route (M ⨂ T.logCA) w T.guide t p i = (T.plan (T.run w t p) i).close.spine := by
  induction t generalizing p i with
  | zero =>
    rw [route,ca_zip_comp]
    rfl
  | succ t ih =>
    let row := near (T.run w t (p-1)) (T.run w t p) (T.run w t (p+1))
    rw [route,ca_zip_comp,T.log_succ,run,T.plan_advance]
    simp only [guide]
    cases eq : (T.instruction i (.inr (T.summary ∘ row))).1 with
    | none => rfl
    | some j =>
      simp only [Option.map_some,Option.elim_some,ih,prev,plan]

def SparseCover (A : Advice α Γ) : Prop :=
  ∃ (M : CArtTransducer α Bool) (k : ℕ), ∀ w, w ≠ [] →
    ∃ t p i, arrival t p < w.length ∧ w.length ≤ arrival t p + k + 2 ∧
      Visible (M ⨂ T.logCA) w T.guide k t p i ∧
      (T.plan (T.run w t p) i).close = root (A w)

variable {T} {A : Advice α Γ}

theorem SparseCover.restartable (h : T.SparseCover A)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × Γ))) : Fractional.WithRestarts A := by
  obtain ⟨M,k,h⟩ := h
  apply Motion.restartable (M ⨂ T.logCA) T.guide k graph
  intro w ne
  obtain ⟨t,p,i,inside,late,v,term⟩ := h w ne
  refine ⟨t,p,i,inside,late,v,?_⟩
  rw [route_eq,term,Term.spine_root _ (List.ne_nil_of_length_pos
    (by simpa using List.length_pos_of_ne_nil ne))]

private def origin (α : Type) : CArtTransducer α Bool where
  Q := Bool × Bool
  embed a := (a.isSome,true)
  δ l m _ := (m.1,!l.1 && m.1)
  project := Prod.snd

private theorem origin_marked (T : Table (Option α) (Option Γ)) (w : Word α) (ne : w ≠ [])
    (t : ℕ) (p : ℤ) :
    marked (origin α ⨂ T.logCA) w t p = true ↔ t = 0 ∨ p = 0 := by
  have raw (s : ℕ) (z : ℤ) : ((origin α).nextt w s z).1 = (word_to_config w z).isSome := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [nextt_succ,next_apply]
      exact ih
  rw [marked,ca_zip_comp]
  cases t with
  | zero => exact iff_of_true rfl (Or.inl rfl)
  | succ t =>
    simp only [comp_apply,nextt_succ,next_apply]
    change (!((origin α).nextt w t (p-1)).1 && ((origin α).nextt w t p).1) = true ↔ _
    have := List.length_pos_of_ne_nil ne
    rw [raw,raw]
    simp only [word_to_config_apply]
    split_ifs <;> simp <;> omega

private theorem center_seen (T : Table (Option α) (Option Γ)) (w : Word α)
    (ne : w ≠ []) (t : ℕ) : Seen (origin α ⨂ T.logCA) w 2 t 0 := by
  refine ⟨(origin_marked T w ne _ _).mpr (Or.inr rfl),fun s _ => ?_⟩
  have outside (n : ℕ) (p : ℤ) (pos : if s then 0 < p else p < 0) :
      count (origin α ⨂ T.logCA) w s n p = 1 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      have away : p ≠ 0 := by split at pos <;> omega
      have off := Bool.eq_false_iff.mpr (mt (origin_marked T w ne (n+1) p).mp
        (by simp [away]))
      rw [count,off,ih _ (by cases s <;> simp [out] at pos ⊢ <;> omega)]
      rfl
  cases t with
  | zero => exact Nat.le_succ _
  | succ t =>
    rw [count,outside _ _ (by cases s <;> simp [out]),(origin_marked T w ne _ _).mpr (Or.inr rfl)]
    exact le_rfl

private theorem center_visible {P} (h : T.Tracks P) (w : Word α) (ne : w ≠ [])
    (t : ℕ) (i : T.Request) (hi : T.live P i) :
    Visible (origin α ⨂ T.logCA) w T.guide 2 t 0 i := by
  induction t generalizing i with
  | zero =>
    refine ⟨center_seen T w ne 0,?_⟩
    rw [ca_zip_comp]
    rfl
  | succ t ih =>
    refine ⟨center_seen T w ne (t+1),?_⟩
    intro d j link
    rw [ca_zip_comp,T.log_succ] at link
    let row := near (T.run w t (0-1)) (T.run w t 0) (T.run w t (0+1))
    simp only [guide,Option.map_eq_some_iff,Prod.mk.injEq] at link
    obtain ⟨r,step,rfl,rfl⟩ := link
    have ok := Term.parent (T.planned h (fun j => (row j).1) i hi)
      (fun j => (T.summary (row j.1)).2 j.2) step
    rw [ok.1,show (0:ℤ)+move 1 = 0 by decide]
    exact ih _ ok.2

theorem Centered.sparseCover (h : T.Centered)
    (ok : PreservesRtEndpointOn A (fun _ => True) (T.compile (β := Bool))) : T.SparseCover A := by
  obtain ⟨P,h⟩ := h
  refine ⟨origin α,2,fun w ne =>
    ⟨w.length-1,0,some none,?_,?_,center_visible h w ne _ _ trivial,T.exact_term w ok ne⟩⟩
  · simpa [arrival] using Nat.sub_lt (List.length_pos_of_ne_nil ne) Nat.one_pos
  · simp only [arrival,Int.natAbs_zero];omega

end CellularAutomata.UniformLocal.Table

namespace CellularAutomata.Fractional

open UniformLocal

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}

theorem restartable_iff_sparse :
    WithRestarts A ↔ A.graph_language ∈ ℒ (CA_rt (α × Γ)) ∧
      ∃ T : Table (Option α) (Option Γ), T.SparseCover A := by
  constructor
  · intro h
    obtain ⟨T,c,ok⟩ := restartable_iff_centered_bool.mp h
    exact ⟨A.graph_language_in_ca_rt h.uniform.toRtClosed,T,c.sparseCover ok⟩
  · rintro ⟨g,T,h⟩
    exact h.restartable g

end CellularAutomata.Fractional
