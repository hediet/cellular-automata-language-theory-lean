import CellularAutomata.proofs.advice_theory.chunks.menu
import CellularAutomata.proofs.advice_theory.pair_coding.binary

/-!
# The prefix-menu conjecture reduces to binary input and output

Serialize adjacent pairs for both the semantic and the combinatorial
hypotheses. The semantic argument eliminates the packed consumer itself;
it does not require an opaque program for the given advice.
-/

namespace CellularAutomata

namespace PairCoding

open CellAutomaton UniformLocal Separation.Blocks

variable {α β : Type} {A : Advice (α × α) β}

private theorem complete_pairs (p : Word α) :
    ∃ q : Word (α × α), (p.length = 2*q.length ∨ p.length = 2*q.length+1) ∧
      ∀ s, q <+: (pairs (p ++ s)).map (padded id) := by
  induction p using pairs.induct with
  | case1 => exact ⟨[],.inl rfl,fun _ => List.nil_prefix⟩
  | case2 => exact ⟨[],.inr rfl,fun _ => List.nil_prefix⟩
  | case3 a b p ih =>
    obtain ⟨q,len,pre⟩ := ih
    refine ⟨(a,b)::q,by simp only [List.length_cons];omega,fun s => ?_⟩
    obtain ⟨t,eq⟩ := pre s
    exact ⟨t,congrArg ((a,b) :: ·) eq⟩

/-- A nonempty suffix of `s` letters completes at most `s` new pairs,
even if the fixed prefix ends halfway through a pair. -/
theorem serialize_menu {K c : ℕ} (h : A.HasPrefixMenu K c) :
    (serialize A).HasPrefixMenu (K+1) (2*c+1) := by
  classical
  intro p
  obtain ⟨q,len,pre⟩ := complete_pairs p
  obtain ⟨m,sizeM,hit⟩ := h q
  let pack := fun u : Word β => (copies u).take p.length
  refine ⟨insert (serialize A p) (m.image pack),(Finset.card_insert_le ..).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans sizeM)),fun s => ?_⟩
  by_cases empty : s = []
  · exact ⟨_,Finset.mem_insert_self ..,by simp [empty],by simp [empty]⟩
  obtain ⟨t,eq⟩ := pre s
  obtain ⟨u,hu,sub,wide⟩ := hit t
  refine ⟨pack u,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu),?_,?_⟩
  · rw [eq] at sub
    have inner : copies u <+: copies (A ((pairs (p ++ s)).map (padded id))) :=
      (sub.map duplicate).flatMap _
    exact (inner.take _).trans (List.take_isPrefix_take.mpr (.inl (by simp)))
  · have total := congrArg List.length eq
    rw [List.length_append,List.length_map] at total
    have parity := size (p ++ s)
    rw [List.length_append] at parity
    have := List.length_pos_of_ne_nil empty
    have := Nat.mul_le_mul_left c (show t.length ≤ s.length by omega)
    unfold pack
    rw [List.length_take,copies,length,List.length_map,Nat.succ_mul,Nat.mul_assoc]
    omega

theorem serialize_closed [Alphabet α] [Alphabet β] (cl : A.rt_closed) :
    Nonempty (serialize A).rt_closed := by
  constructor
  intro σ inst π
  let elim := cl (σ × Option σ) (padded π)
  let inner (C : CA_rt (σ × β)) :=
    toRtCa ((consume σ β Bool).compile C.toCellAutomaton)
  let outer (C : CA_rt (σ × β)) :=
    (saveOne σ Bool).compile ((unpacked σ Bool).compile (elim.map (inner C)).toCellAutomaton)
  refine ⟨fun C => fix_empty (C.accepts []) (toRtCa (outer C)),fun C => ?_⟩
  ext w
  rw [fix_empty_spec,Set.mem_ofPred_eq]
  by_cases empty : w = []
  · simp [empty,Advice.annotate]
  simp only [beq_iff_eq,empty,ite_false,decide_eq_true_eq,CA_rt_L_iff]
  let B := A.lift (padded π)
  have spec := Set.ext_iff.mp (elim.spec (inner C)) (pairs w)
  change (elim.map (inner C)).trace (pairs w) ((pairs w).length-1) = true ↔
    ((consume σ β Bool).compile C.toCellAutomaton).trace (B.retainInput (pairs w))
      ((B.retainInput (pairs w)).length-1) = true at spec
  change (outer C).trace w (w.length-1) = true ↔
    C.trace (((serialize A).lift π).retainInput w)
      ((((serialize A).lift π).retainInput w).length-1) = true
  have pos := List.length_pos_of_ne_nil empty
  unfold outer
  rw [saveOne_trace _ _ _ (by omega),Nat.sub_add_cancel pos,unpacked_trace _ w empty,
    spec,advice_len,advice_len,Advice.retainInput_apply,consume_trace _ w empty _ (by simp)]
  simp only [Advice.retainInput_apply,Advice.lift,serialize,paint,B,List.length_map,padded_map]

end PairCoding

namespace Advice

open Fractional PairCoding Separation.Blocks

private def Covers (α : Type) [Alphabet α] :=
  ∀ A : Advice α Bool, A.rt_closed → ∀ K c, A.HasPrefixMenu K c → WithRestarts A

private theorem covers_pairs {α : Type} [Alphabet α] (h : Covers α) : Covers (α × α) :=
  fun _ cl _ _ menu => restartable_of_serialize
    (h _ (serialize_closed cl).some _ _ (serialize_menu menu))

private theorem covers_all (h : Covers Bool) (α : Type) [Alphabet α] : Covers α := by
  let P := fun σ => ∃ i : Alphabet σ, @Covers σ i
  have step {σ : Type} [Alphabet σ] (s : P σ) : P (σ × σ) := by
    obtain ⟨i,c⟩ := s
    exact ⟨@ProductAlphabet σ σ i i,@covers_pairs σ i c⟩
  obtain ⟨σ,e,d,⟨inst,cover⟩,left⟩ := coding (P := P) ⟨_,h⟩ step α
  intro A cl K c menu
  have lifted : (A.lift d).rt_closed := rt_closed_compose_rt_closed _ A
    (UniformLocal.letterwise_simulatable d).toRtClosed cl
  have eq : (A.lift d).lift e = A := by
    apply advice_eq_iff
    funext w
    change A ((w.map e).map d) = _
    rw [List.map_map,left.id,List.map_id]
  rw [← eq]
  exact (cover _ lifted K c (menu.lift d)).lift e

theorem chunked_menu_iff_binary :
    (∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β),
      A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c) ↔
    (∀ A : Advice Bool Bool, A.rt_closed → ∀ K c, A.HasPrefixMenu K c → A.IsChunked) := by
  constructor
  · exact fun all A cl K c h => (all Bool Bool A).mpr ⟨⟨cl⟩,K,c,h⟩
  intro bits α β _ _ A
  refine ⟨IsChunked.closed_and_menu,?_⟩
  rintro ⟨⟨cl⟩,K,c,menu⟩
  have cover : Covers Bool :=
    fun B closed k d m => restartable_iff_chunked.mpr (bits B closed k d m)
  apply restartable_iff_chunked.mp
  refine restartable_iff_tests.mpr fun y => ?_
  let test := fun x => decide (x = y)
  have closed := (UniformLocal.letterwise_simulatable test).closed_and_menu
  obtain ⟨k,d,h⟩ := closed.2
  exact covers_all cover α _ (rt_closed_compose_rt_closed _ _ cl closed.1.some) _ _ (menu.comp h)

end Advice
end CellularAutomata
