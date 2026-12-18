import CellularAutomata.proofs.advice_theory.chunks.menu
import CellularAutomata.proofs.advice_theory.pair_coding.binary
import CellularAutomata.proofs.advice_theory.rt_closed.even_length

/-!
# The prefix-menu conjecture reduces to binary input and output

Serialize adjacent pairs for both the semantic and the combinatorial
hypotheses. The semantic argument eliminates the packed consumer itself;
it does not require an opaque program for the given advice.

At zero slack keep only the second output of each pair. This preserves
even the number of predictions at prefixes ending in a half pair.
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

variable [Alphabet β]

private def mask (β : Type) [Alphabet β] : Advice β β where
  f w := w.mapIdx fun i b => if (i+1)%2 = 0 then b else default

private theorem mask_closed : Nonempty (mask β).rt_closed := by
  let parity := Advice.prefix_mem (evenLengthCA β).L
  let select := fun x : β × Bool => if x.2 then x.1 else default
  have eq : mask β = parity.retainInput.map select := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro i hi _
    have inside : i < w.length := by simpa using hi
    have even (v : Word β) : v ∈ (evenLengthCA β).L ↔ v.length%2 = 0 := by
      rw [evenLengthCA_L_eq];rfl
    simp [mask,select,parity,Advice.prefix_mem,even,Nat.min_eq_left inside]
  rw [eq]
  exact ⟨Advice.rt_closed_compose_rt_closed _ _
    (Advice.rt_closed_retainInput _ (advice_prefix_mem_is_two_stage_advice _).rt_closed)
    (letterwise_simulatable select).toRtClosed⟩

private def spaced (v : Word β) := expand (v.map (default,·))

private theorem mask_copies (v : Word β) (k : ℕ) :
    mask β ((copies v).take k) = (spaced v).take k := by
  have step (x : β) (w : Word β) :
      mask β (x :: x :: w) = default :: x :: mask β w := by
    simp only [mask,List.mapIdx_cons]
    simp [show ∀ i : ℕ, (i+1+1+1)%2 = (i+1)%2 by intro;omega]
  induction v generalizing k with
  | nil => simp [copies,spaced,expand]
  | cons x v ih =>
    change mask β ((x :: x :: copies v).take k) = (default :: x :: spaced v).take k
    match k with
    | 0 | 1 => rfl
    | k+2 => rw [List.take_succ_cons,List.take_succ_cons,step,ih];rfl

def stagger (A : Advice (α × α) β) := (serialize A).compose (mask β)

theorem stagger_closed [Alphabet α] (cl : A.rt_closed) : Nonempty (stagger A).rt_closed :=
  ⟨Advice.rt_closed_compose_rt_closed _ _ (serialize_closed cl).some mask_closed.some⟩

theorem stagger_menu {K : ℕ} (h : A.HasPrefixMenu K 0) :
    (stagger A).HasPrefixMenu K 0 := by
  intro p
  obtain ⟨q,len,pre⟩ := complete_pairs p
  obtain ⟨m,count,hit⟩ := h q
  let showPrefix := fun u : Word β => (spaced u ++ [default]).take p.length
  refine ⟨m.image showPrefix,Finset.card_image_le.trans count,fun s => ?_⟩
  obtain ⟨t,eq⟩ := pre s
  obtain ⟨u,hu,⟨v,sub⟩,width⟩ := hit t
  have same : showPrefix u = (stagger A (p ++ s)).take p.length := by
    change _ = (mask β ((copies (A _)).take _)).take _
    rw [mask_copies,List.take_take,List.length_append,min_eq_left (by omega),← eq,← sub]
    have wide : p.length ≤ (spaced u).length+1 := by
      rw [spaced,length,List.length_map]
      simp only [Nat.zero_mul,Nat.sub_zero] at width
      omega
    have split : spaced (u ++ v) = spaced u ++ spaced v := by
      simp [spaced,expand]
    unfold showPrefix
    rw [split,List.take_append,List.take_append]
    have enough : p.length ≤ (spaced u ++ spaced v).length := by
      rw [← split,spaced,length,List.length_map,sub,advice_len,eq,List.length_map]
      have := size (p ++ s)
      rw [List.length_append] at this
      omega
    rw [List.length_append] at enough
    rcases show p.length - (spaced u).length = 0 ∨ p.length - (spaced u).length = 1 by omega with a|a
    · simp [a]
    · cases v with
      | nil => rw [show spaced ([] : Word β) = [] from rfl,List.length_nil] at enough;omega
      | cons x v => rw [a];rfl
  refine ⟨_,Finset.mem_image_of_mem _ hu,?_,?_⟩
  · rw [same];exact List.take_prefix ..
  · rw [same];simp

theorem grouped_stagger (A : Advice (α × α) β) :
    (grouped (stagger A)).map Prod.snd = A := by
  have eq : grouped (stagger A) = A.map (default,·) := by
    apply advice_eq_iff
    funext w
    apply expand_injective
    rw [expand_grouped]
    change mask β (serialize A (expand w)) = _
    rw [serialize_expand]
    have full := mask_copies (A w) (2*w.length)
    rw [List.take_of_length_le (by simp [copies,length]),
      List.take_of_length_le (by simp [spaced,length])] at full
    exact full
  rw [eq]
  apply advice_eq_iff
  funext w
  simp

theorem restartable_of_stagger [Alphabet α] (h : Fractional.WithRestarts (stagger A)) :
    Fractional.WithRestarts A :=
  grouped_stagger A ▸ (grouped_restartable h).map Prod.snd

end PairCoding

namespace Advice

open Fractional PairCoding Separation.Blocks

private def Covers (bounds : ℕ → ℕ → Prop)
    (goal : ∀ (σ : Type) [Alphabet σ], Advice σ Bool → Prop) (α : Type) [Alphabet α] :=
  ∀ A : Advice α Bool, A.rt_closed → ∀ K c, bounds K c → A.HasPrefixMenu K c → goal α A

private theorem covers_all {bounds : ℕ → ℕ → Prop}
    {goal : ∀ (σ : Type) [Alphabet σ], Advice σ Bool → Prop} (h : Covers bounds goal Bool)
    (lift : ∀ {σ τ} [Alphabet σ] [Alphabet τ] {A : Advice σ Bool} (e : τ → σ),
      goal σ A → goal τ (A.lift e))
    (pair : ∀ σ [Alphabet σ], Covers bounds goal σ → Covers bounds goal (σ × σ))
    (α : Type) [Alphabet α] : Covers bounds goal α := by
  let P := fun σ => ∃ i : Alphabet σ, @Covers bounds goal σ i
  have step {σ : Type} [Alphabet σ] (s : P σ) : P (σ × σ) := by
    obtain ⟨i,cover⟩ := s
    exact ⟨@ProductAlphabet σ σ i i,@pair σ i cover⟩
  obtain ⟨σ,e,d,⟨inst,cover⟩,left⟩ := coding (P := P) ⟨_,h⟩ step α
  intro A cl K c bound menu
  have lifted : (A.lift d).rt_closed := rt_closed_compose_rt_closed _ A
    (UniformLocal.letterwise_simulatable d).toRtClosed cl
  have eq : (A.lift d).lift e = A := by
    apply advice_eq_iff
    funext w
    change A ((w.map e).map d) = _
    rw [List.map_map,left.id,List.map_id]
  rw [← eq]
  exact lift e (cover _ lifted _ _ bound (menu.lift d))

/-- A binary-output assertion transports to arbitrary finite input
alphabets if it is stable under input relabeling and reflects staggering. -/
theorem zero_slack_transfer {K : ℕ} (goal : ∀ (σ : Type) [Alphabet σ], Advice σ Bool → Prop)
    (lift : ∀ {σ τ} [Alphabet σ] [Alphabet τ] {A : Advice σ Bool} (e : τ → σ),
      goal σ A → goal τ (A.lift e))
    (pair : ∀ {σ} [Alphabet σ] {A : Advice (σ × σ) Bool}, goal σ (stagger A) → goal _ A)
    (bits : ∀ B : Advice Bool Bool, B.rt_closed → B.HasPrefixMenu K 0 → goal Bool B)
    {α : Type} [Alphabet α] (A : Advice α Bool) (cl : A.rt_closed) (m : A.HasPrefixMenu K 0) :
    goal α A := by
  have cover : Covers (fun k c => k = K ∧ c = 0) goal Bool := by
    rintro B closed _ _ ⟨rfl,rfl⟩ menu
    exact bits B closed menu
  refine covers_all cover lift ?_ α A cl _ _ ⟨rfl,rfl⟩ m
  rintro σ _ h B closed _ _ ⟨rfl,rfl⟩ menu
  exact pair (h _ (stagger_closed closed).some _ _ ⟨rfl,rfl⟩ (stagger_menu menu))

private theorem of_tests {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}
    (cl : A.rt_closed) {K c : ℕ} (m : A.HasPrefixMenu K c)
    (h : ∀ B : Advice α Bool, B.rt_closed → B.HasPrefixMenu K c → WithRestarts B) : A.IsChunked := by
  apply restartable_iff_chunked.mp
  refine restartable_iff_tests.mpr fun y => ?_
  let test := fun x => decide (x = y)
  exact h _ (rt_closed_compose_rt_closed _ _ cl
    (UniformLocal.letterwise_simulatable test).toRtClosed) (m.map test)

theorem chunked_menu_iff_binary :
    (∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β),
      A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c) ↔
    (∀ A : Advice Bool Bool, A.rt_closed → ∀ K c, A.HasPrefixMenu K c → A.IsChunked) := by
  constructor
  · exact fun all A cl K c h => (all Bool Bool A).mpr ⟨⟨cl⟩,K,c,h⟩
  intro bits α β _ _ A
  refine ⟨IsChunked.closed_and_menu,?_⟩
  rintro ⟨⟨cl⟩,K,c,menu⟩
  have cover : Covers (fun _ _ => True) (fun _ _ A => WithRestarts A) Bool :=
    fun B closed k d _ m => restartable_iff_chunked.mpr (bits B closed k d m)
  refine of_tests cl menu fun B closed m => covers_all cover (fun e h => h.lift e)
    ?_ α B closed K c trivial m
  exact fun _ _ h _ closed _ _ _ m => restartable_of_serialize
    (h _ (serialize_closed closed).some _ _ trivial (serialize_menu m))

theorem zero_slack_converse_iff_binary (K : ℕ) :
    (∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β),
      A.rt_closed → A.HasPrefixMenu K 0 → A.IsChunked) ↔
    (∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu K 0 → A.IsChunked) := by
  refine ⟨fun all => all Bool Bool,fun bits α β _ _ A cl menu => ?_⟩
  exact of_tests cl menu (zero_slack_transfer (fun _ _ B => WithRestarts B)
    (fun e h => h.lift e) restartable_of_stagger
    (fun B closed m => restartable_iff_chunked.mpr (bits B closed m)))

end Advice
end CellularAutomata
