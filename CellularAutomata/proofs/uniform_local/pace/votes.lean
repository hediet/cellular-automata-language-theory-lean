import CellularAutomata.proofs.uniform_local.pace.archive
import CellularAutomata.proofs.advice_theory.chunks.balance

/-!
# Reading frequent answers without knowing the continuation

Count votes from the entire bank, not just from successful tables.
Every distinct affordable prefix supplies a different (time, table)
pair. Hence a fixed positive fraction of agreeing prefixes earns a
place on a short list even if every other reading is wrong.
-/

namespace CellularAutomata.UniformLocal.Pace

open CellAutomaton

variable {α β I Y : Type}

namespace Votes

variable [Alphabet α] [Alphabet I] [Alphabet Y]

def support (n : ℕ) (v : ℕ → I → Y) (y : Y) :=
  (Finset.range n ×ˢ (Finset.univ : Finset I)).filter fun z => v z.1 z.2 = y

private def weight (b : ℕ) (y : Y) (r : I → Y) :=
  List.replicate (b*(Finset.univ.filter (fun i => r i = y)).card) ()

private theorem count (b : ℕ) (v : ℕ → I → Y) (y : Y) (n : ℕ) :
    (((List.range n).map v).flatMap (weight b y)).length = b*(support n v y).card := by
  have sum (m : ℕ) : (((List.range m).map v).flatMap (weight b y)).length =
      b * ∑ t ∈ Finset.range m, (Finset.univ.filter (fun i => v t i = y)).card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.flatMap_append,List.length_append,ih,
        List.map_singleton,List.flatMap_singleton,weight,List.length_replicate,
        Finset.sum_range_succ,Nat.mul_add]
  rw [sum,support,Finset.card_filter,Finset.sum_product]
  simp only [Finset.card_filter]

private theorem bound (b : ℕ) (v : ℕ → I → Y) (n : ℕ) (pos : 0 < n) (s : Finset Y)
    (each : ∀ y ∈ s, n ≤ b*(support n v y).card) : s.card ≤ b*Fintype.card I := by
  have disjoint : (s : Set Y).PairwiseDisjoint (support n v) := by
    intro x _ y _ ne
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      ne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    s.card*n = ∑ _ ∈ s, n := by simp
    _ ≤ ∑ y ∈ s, b*(support n v y).card := Finset.sum_le_sum each
    _ = b*(s.biUnion (support n v)).card := by rw [Finset.card_biUnion disjoint,Finset.mul_sum]
    _ ≤ b*(Finset.range n ×ˢ (Finset.univ : Finset I)).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card
        (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..))
    _ = _ := by rw [Finset.card_product,Finset.card_range,Finset.card_univ,mul_comm n,mul_assoc]

theorem collect (b : ℕ) (V : CArtTransducer α (I → Y)) :
    ∃ M : CArtTransducer α (Finset Y), ∀ p : Word α, p ≠ [] →
      let s := M.trace p (p.length-1)
      s.card ≤ b*Fintype.card I ∧
        ∀ y, y ∈ s ↔ p.length ≤ b*(support p.length (V.trace p) y).card := by
  choose C ok using fun y : Y =>
    ℒ_CA_rt_iff.mp (Chunks.Balance.length_ge_rt (weight (I := I) b y))
  let D := ProdCA fun y => (C y).toCellAutomaton
  let M := (D.compose_trace_rt V).map_project (fun r => Finset.univ.filter (fun y => r y = true))
  refine ⟨M,fun p ne => ?_⟩
  have pos := List.length_pos_of_ne_nil ne
  have value : (D.compose_trace_rt V).trace p (p.length-1) =
      D.trace (V.trace_rt p) (p.length-1) := by
    have eq := congrFun (compose_trace_rt_spec D V) p
    have atEnd := congrArg (fun w => w[p.length-1]?) eq
    simpa only [Function.comp_apply,trace_rt,List.length_map,List.length_range,
      List.getElem?_map,List.getElem?_range (show p.length-1 < p.length by omega),
      Option.map_some,Option.some.injEq] using atEnd
  have mem (y) : y ∈ M.trace p (p.length-1) ↔
      p.length ≤ b*(support p.length (V.trace p) y).card := by
    unfold M
    rw [trace_of_map_project,Function.comp_apply,value,Finset.mem_filter]
    unfold D
    rw [trace_eq_comp,ProdCA.comp]
    change _ ∧ (C y).trace (V.trace_rt p) (p.length-1) = true ↔ _
    rw [and_iff_right (Finset.mem_univ _),← trace_rt_len V p,trace_L,ok,Set.mem_ofPred_eq,
      trace_rt_len,← count]
    rfl
  exact ⟨bound b _ _ pos _ (fun y h => (mem y).mp h),mem⟩

end Votes

def Frequent (A : Advice α β) (c b : ℕ) (D : CArtTransducer (α × β) Y)
    (p s : Word α) (y : Y) : Prop :=
  ∃ lengths : Finset ℕ, p.length ≤ b*lengths.card ∧
    ∀ r ∈ lengths, 0 < r ∧ r+c*s.length ≤ p.length ∧
      D.trace ((A.retainInput (p ++ s)).take r) (r-1) = y

def FrequentLists (A : Advice α β) (c b K : ℕ) : Prop :=
  ∀ (Y : Type) [Alphabet Y] (D : CArtTransducer (α × β) Y),
    ∃ M : CArtTransducer α (Finset Y), ∀ p : Word α, p ≠ [] →
      let answers := M.trace p (p.length-1)
      answers.card ≤ K ∧ ∀ s y, Frequent A c b D p s y → y ∈ answers

variable [Alphabet α] [Alphabet β] {A : Advice α β}

theorem Archives.lists [Alphabet I] {c : ℕ} {F : I → Table (Option α) (Option (α × β))}
    (read : Archives A 2 c F) (b : ℕ) : FrequentLists A c b (b*Fintype.card I) := by
  intro Y _ D
  let V := ProdCA (fun i => (F i).compile D)
  obtain ⟨M,out⟩ := Votes.collect b V
  refine ⟨M,fun p ne => ⟨(out p ne).1,fun s y h => ?_⟩⟩
  obtain ⟨lengths,size,good⟩ := h
  apply ((out p ne).2 y).mpr
  apply size.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_surjOn (fun z : ℕ × I =>
    (endpoint (F z.2) (p.take (z.1+1))).payload.length)
  intro r hr
  obtain ⟨pos,paid,vote⟩ := good r hr
  obtain ⟨x,le,late,i,hit⟩ := read p s r paid
  have nonzero : 0 < x := by have := List.length_pos_of_ne_nil ne;omega
  let v := (A.retainInput (p ++ s)).take r
  have len : v.length = r := by simp [v];omega
  refine ⟨(x-1,i),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by dsimp;omega),Finset.mem_univ _⟩,?_⟩,?_⟩
  · have exactVote := congrArg (fun t => D.project (t.eval D)) hit
    change D.project ((endpoint (F i) _).eval D) = D.project ((root v).eval D) at exactVote
    rw [endpoint_eval,List.length_take_of_le le,eval_root _ _ (List.ne_nil_of_length_pos
      (by omega)),len] at exactVote
    change V.trace p (x-1) i = y
    unfold V
    rw [trace_eq_comp,ProdCA.comp,← vote,← exactVote,trace_eq_comp]
    exact LocalHorizon.comp_eq_take_of_cone _ p (x-1) 0 x (by omega)
  · change (endpoint (F i) (p.take (x-1+1))).payload.length = r
    rw [Nat.sub_add_cancel nonzero,hit]
    change (root v).payload.length = r
    rw [root,tip_payload _ _ (by omega),len]

/-- The suffix slope and the number of slots per tick are fixed *before*
choosing either the frequency threshold or the observation alphabet. -/
theorem frequent_lists (h : A.IsUniformlyLocallySimulatable) :
    ∃ c > 0, ∃ K, ∀ b, FrequentLists A c b (b*K) := by
  obtain ⟨c,pos,I,_,_,read⟩ := archive h 2
  exact ⟨c,pos,Fintype.card I,read.lists⟩

end CellularAutomata.UniformLocal.Pace
