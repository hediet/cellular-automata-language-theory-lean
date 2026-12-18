import CellularAutomata.proofs.uniform_local.pace.archive
import CellularAutomata.proofs.advice_theory.chunks.balance
import CellularAutomata.proofs.advice_theory.chunks.inverse
import Mathlib.Algebra.BigOperators.Intervals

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

def window (j n : ℕ) (v : ℕ → I → Y) (y : Y) :=
  (Finset.Ico j n ×ˢ (Finset.univ : Finset I)).filter fun z => v z.1 z.2 = y

private theorem scaled {X : Type} [Alphabet X] (q : ℕ) (hq : 0 < q) (f : X → Word Unit) :
    MenuTests.Test fun w => q*w.length ≤ (w.flatMap f).length := by
  let read (x : Option X) := x.elim [] f
  let pad (x : X) := some x :: List.replicate (q-1) none
  have blank : (List.replicate (q-1) (none : Option X)).flatMap read = [] := by
    simp [List.flatMap_eq_nil_iff,read]
  refine ((MenuTests.Test.iff_rt.mpr (Chunks.Balance.length_ge_rt read)).flatMap pad).congr
    fun w => ?_
  have size : (w.flatMap pad).length = q*w.length := by
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [pad,List.length_cons,List.length_replicate,Nat.mul_succ]
      omega
  have value : (w.flatMap pad).flatMap read = w.flatMap f := by
    rw [List.flatMap_assoc]
    simp only [pad,List.flatMap_cons,blank,List.append_nil,read,Option.elim_some]
  rw [size,value]

private def weight (q b : ℕ) (y : Y) (r : Bool × (I → Y)) :=
  List.replicate (if r.1 then b*(Finset.univ.filter (fun i => r.2 i = y)).card else q) ()

private theorem count (q b : ℕ) (v : ℕ → Bool × (I → Y)) (y : Y) (j n : ℕ)
    (le : j ≤ n) (on : ∀ t < n, (v t).1 = decide (j ≤ t)) :
    (((List.range n).map v).flatMap (weight q b y)).length =
      q*j + b*(window j n (fun t => (v t).2) y).card := by
  have sum (m : ℕ) : (((List.range m).map v).flatMap (weight q b y)).length =
      ∑ t ∈ Finset.range m, (weight q b y (v t)).length := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.flatMap_append,List.length_append,ih,
        List.map_singleton,List.flatMap_singleton,Finset.sum_range_succ]
  rw [sum,← Finset.sum_range_add_sum_Ico _ le,window,Finset.card_filter,Finset.sum_product,
    Finset.mul_sum]
  congr 1
  · calc
      _ = ∑ _ ∈ Finset.range j, q := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have lt := Finset.mem_range.mp ht
        simp [weight,on t (lt.trans_le le),lt.not_ge]
      _ = q*j := by simp [mul_comm]
  · refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ht
    simp only [weight,on t hi,decide_eq_true lo,ite_true,List.length_replicate,Finset.card_filter]

private theorem bound (q b : ℕ) (v : ℕ → I → Y) (j n : ℕ) (pos : j < n) (s : Finset Y)
    (each : ∀ y ∈ s, q*(n-j) ≤ b*(window j n v y).card) : q*s.card ≤ b*Fintype.card I := by
  have disjoint : (s : Set Y).PairwiseDisjoint (window j n v) := by
    intro x _ y _ ne
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      ne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt pos)
  calc
    q*s.card*(n-j) = ∑ _ ∈ s, q*(n-j) := by simp [mul_comm q s.card,mul_assoc]
    _ ≤ ∑ y ∈ s, b*(window j n v y).card := Finset.sum_le_sum each
    _ = b*(s.biUnion (window j n v)).card := by rw [Finset.card_biUnion disjoint,Finset.mul_sum]
    _ ≤ b*(Finset.Ico j n ×ˢ (Finset.univ : Finset I)).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card
        (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..))
    _ = _ := by rw [Finset.card_product,Nat.card_Ico,Finset.card_univ,mul_comm (n-j),mul_assoc]

theorem trace_compose {X : Type} [Alphabet X] (D : CArtTransducer X Y)
    (V : CArtTransducer α X) (p : Word α) (t : ℕ) (lt : t < p.length) :
    (D.compose_trace_rt V).trace p t = D.trace (V.trace_rt p) t := by
  have eq := congrArg (fun w => w[t]?) (congrFun (compose_trace_rt_spec D V) p)
  simpa only [Function.comp_apply,trace_rt,List.length_map,List.length_range,
    List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.some.injEq] using eq

/-- Idle ticks pay exactly `q` units each, cancelling that part of the
scaled deadline. Only votes from the first enabled tick onwards count. -/
theorem gated (q b : ℕ) (hq : 0 < q) (G : CArtTransducer α Bool) (V : CArtTransducer α (I → Y)) :
    ∃ M : CArtTransducer α (Finset Y), ∀ (p : Word α) (j : ℕ), j < p.length →
      (∀ t < p.length, G.trace p t = decide (j ≤ t)) →
      let s := M.trace p (p.length-1)
      q*s.card ≤ b*Fintype.card I ∧
        ∀ y, y ∈ s ↔ q*(p.length-j) ≤ b*(window j p.length (V.trace p) y).card := by
  choose C ok using fun y : Y => scaled q hq (weight (I := I) q b y)
  let D := ProdCA fun y => (C y).toCellAutomaton
  let U := G ⨂ V
  let M := (D.compose_trace_rt U).map_project (fun r => Finset.univ.filter (fun y => r y = true))
  refine ⟨M,fun p j pos on => ?_⟩
  have mem (y) : y ∈ M.trace p (p.length-1) ↔
      q*(p.length-j) ≤ b*(window j p.length (V.trace p) y).card := by
    unfold M
    rw [trace_of_map_project,Function.comp_apply,trace_compose _ _ _ _ (by omega),Finset.mem_filter]
    unfold D
    rw [trace_eq_comp,ProdCA.comp]
    change _ ∧ (C y).trace (U.trace_rt p) (p.length-1) = true ↔ _
    rw [and_iff_right (Finset.mem_univ _),← trace_rt_len U p,trace_L,ok]
    dsimp only
    rw [trace_rt_len,trace_rt,count q b _ _ j _ pos.le (by simpa [U,ca_zip_trac] using on)]
    simp only [U,ca_zip_trac,Nat.mul_sub,Nat.sub_le_iff_le_add,add_comm (q*j)]
  exact ⟨bound q b _ _ _ pos _ (fun y h => (mem y).mp h),mem⟩

theorem collect (b : ℕ) (V : CArtTransducer α (I → Y)) :
    ∃ M : CArtTransducer α (Finset Y), ∀ p : Word α, p ≠ [] →
      let s := M.trace p (p.length-1)
      s.card ≤ b*Fintype.card I ∧
        ∀ y, y ∈ s ↔ p.length ≤ b*(support p.length (V.trace p) y).card := by
  let G := (ca_trace_id_word α).map_project fun _ => true
  obtain ⟨M,h⟩ := gated 1 b (by decide) G V
  refine ⟨M,fun p ne => ?_⟩
  simpa only [one_mul,Nat.sub_zero,window,Nat.Ico_zero_eq_range,support] using
    h p 0 (List.length_pos_of_ne_nil ne) (by simp [G,trace_of_map_project])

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

variable [Alphabet I] {c : ℕ} {F : I → Table (Option α) (Option (α × β))}

/-- The same table/tick pairs answer every probe; the consumer is not
used to decide which pairs witness a prefix. -/
theorem Archives.slots (read : Archives A 2 c F) (p s : Word α) (ne : p ≠ [])
    (lengths : Finset ℕ) (good : ∀ r ∈ lengths, 0 < r ∧ r+c*s.length ≤ p.length) :
    ∃ sites : Finset (ℕ × I), lengths.card ≤ sites.card ∧
      ∀ z ∈ sites, z.1 < p.length ∧ ∃ r ∈ lengths,
        endpoint (F z.2) (p.take (z.1+1)) = root ((A.retainInput (p ++ s)).take r) := by
  classical
  let sites := (Finset.range p.length ×ˢ (Finset.univ : Finset I)).filter fun z =>
    ∃ r ∈ lengths, endpoint (F z.2) (p.take (z.1+1)) = root ((A.retainInput (p ++ s)).take r)
  refine ⟨sites,?_,fun _ hz => ?_⟩
  case refine_2 =>
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hz
    exact ⟨Finset.mem_range.mp (Finset.mem_product.mp mem).1,hit⟩
  apply Finset.card_le_card_of_surjOn (fun z : ℕ × I =>
    (endpoint (F z.2) (p.take (z.1+1))).payload.length)
  intro r hr
  obtain ⟨pos,paid⟩ := good r hr
  obtain ⟨x,le,late,i,hit⟩ := read p s r paid
  have nonzero : 0 < x := by have := List.length_pos_of_ne_nil ne;omega
  let v := (A.retainInput (p ++ s)).take r
  have len : v.length = r := by simp [v];omega
  refine ⟨(x-1,i),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by dsimp;omega),Finset.mem_univ _⟩,r,hr,?_⟩,?_⟩
  · simpa only [Nat.sub_add_cancel nonzero] using hit
  · change (endpoint (F i) (p.take (x-1+1))).payload.length = r
    rw [Nat.sub_add_cancel nonzero,hit]
    change (root v).payload.length = r
    rw [root,tip_payload _ _ (by omega),len]

omit [Alphabet α] [Alphabet β] in
theorem Votes.answer [Alphabet Y] (F : I → Table (Option α) (Option (α × β)))
    (D : CArtTransducer (α × β) Y) {p : Word α} {t r : ℕ} {i : I} {v : Word (α × β)}
    (lt : t < p.length) (pos : 0 < r) (len : v.length = r)
    (hit : endpoint (F i) (p.take (t+1)) = root v) :
    (ProdCA fun j => (F j).compile D).trace p t i = D.trace v (r-1) := by
  have exactVote := congrArg (fun e => D.project (e.eval D)) hit
  rw [endpoint_eval,List.length_take_of_le lt,eval_root _ _ (List.ne_nil_of_length_pos
    (by omega)),len] at exactVote
  rw [trace_eq_comp,ProdCA.comp,← exactVote,trace_eq_comp]
  exact LocalHorizon.comp_eq_take_of_cone _ p t 0 (t+1) (by omega)

theorem Archives.lists (read : Archives A 2 c F) (b : ℕ) :
    FrequentLists A c b (b*Fintype.card I) := by
  intro Y _ D
  obtain ⟨M,out⟩ := Votes.collect b (ProdCA fun i => (F i).compile D)
  refine ⟨M,fun p ne => ⟨(out p ne).1,fun s y h => ?_⟩⟩
  obtain ⟨lengths,size,good⟩ := h
  obtain ⟨sites,many,ok⟩ := read.slots p s ne lengths fun r hr => ⟨(good r hr).1,(good r hr).2.1⟩
  apply ((out p ne).2 y).mpr
  apply size.trans
  apply Nat.mul_le_mul_left
  apply many.trans
  apply Finset.card_le_card
  intro z hz
  obtain ⟨lt,r,hr,hit⟩ := ok z hz
  obtain ⟨pos,paid,vote⟩ := good r hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr lt,Finset.mem_univ _⟩,
    (Votes.answer F D lt pos (by simp;omega) hit).trans vote⟩

/-- The suffix slope and the number of slots per tick are fixed *before*
choosing either the frequency threshold or the observation alphabet. -/
theorem frequent_lists (h : A.IsUniformlyLocallySimulatable) :
    ∃ c > 0, ∃ K, ∀ b, FrequentLists A c b (b*K) := by
  obtain ⟨c,pos,I,_,_,read⟩ := archive h 2
  exact ⟨c,pos,Fintype.card I,read.lists⟩

end CellularAutomata.UniformLocal.Pace
