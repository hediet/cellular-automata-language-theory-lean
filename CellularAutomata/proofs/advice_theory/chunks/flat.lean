import CellularAutomata.proofs.advice_theory.chunks.dump
import CellularAutomata.proofs.advice_theory.chunks.tier_agenda

/-!
# A flat output criterion for unary chunking

The request tape is generated unconditionally. Only its filled letters
are needed, with no boundary marks: in increasing order of deadline,
last letter first within a request. Conversely a chunk reader can dump
the very same tape in linear time by keeping its registers reversed.
-/

namespace CellularAutomata.Advice.Unary

variable {X B Q S : Type}

namespace Clock

theorem pair [Alphabet Q] [Alphabet S] {u : ℕ → ℕ → Q} {v : ℕ → ℕ → S}
    (a : Clock u) (b : Clock v) : Clock (fun n p => (u n p,v n p)) := by
  have input := From.input (fun _ => 0) (fun n p => (u n p,v n p))
  exact ⟨a.start.pair b.start,
    (Local.trans (input.map Prod.fst) a.tick).pair (Local.trans (input.map Prod.snd) b.tick)⟩

theorem stride [Alphabet Q] {v : ℕ → ℕ → Q} (h : Clock v) (k : ℕ) :
    Clock (fun n => v (k*n)) := by
  have many (c : ℕ) : Local v (fun n => v (n+c)) := by
    induction c with
    | zero => exact From.input _ _
    | succ c ih => exact Local.trans ih (h.tick.specialize fun n => n+c)
  refine ⟨by simpa using h.start,?_⟩
  simpa only [Function.comp_def,Nat.mul_succ] using (many k).specialize (fun n => k*n)

end Clock

theorem From.prepend [Alphabet B] {s : X → ℕ} {v : X → ℕ → Q} {w : X → Word B}
    (h : From s v (fun x => tape (w x))) (a : Word B) :
    From s v (fun x => tape (a ++ w x)) := by
  induction a with
  | nil => exact h
  | cons z _ ih => exact ih.push (.const z)

variable {β : Type} [Alphabet β] {A : Advice Unit β}

private theorem reversed (h : A.IsChunked) :
    ∃ (Q : Type) (_ : Alphabet Q) (v : ℕ → ℕ → Q), Clock v ∧
      Local v (fun n => Edges.raw (Tiers.answers A (n+1)).reverse) := by
  obtain ⟨k,_,I,_,last,u,Y,_,C,m,empty,done,step⟩ := (paced_iff_chunked _).mpr h
  obtain ⟨Q,_,v,clk,obs⟩ := Clock.unary C
  let bank (n p : ℕ) (i : I) := tape (u n i).reverse p
  let row (n p : ℕ) := (v (k*n) p,bank n p)
  have input := From.input (fun _ => 0) row
  have time : Local row (fun n => v (k*n)) := input.map Prod.fst
  have seen : Local row (fun n _ => C.trace ray (k*n)) :=
    Local.trans time (obs.specialize fun n => k*n)
  have reg (i) : Local row (fun n => tape (u n i).reverse) := input.map fun z => z.2 i
  have next (i) : Local row (fun n => tape (u (n+1) i).reverse) := by
    let put (y : Y) (n : ℕ) := tape ((m y i).2.reverse ++ (u n (m y i).1).reverse)
    refine (From.select (f := put) (fun y =>
      (reg (m y i).1).prepend (m y i).2.reverse) seen).congr ?_
    intro n p
    simp only [put,step,List.reverse_append]
  refine ⟨_,inferInstance,row,⟨?_,?_⟩,?_⟩
  · have z : Built (fun _ => bank 0) :=
      (From.const (fun _ : I => (none : Option β))).congr fun _ p => by
        funext i; simp [bank,empty,tape]
    exact (clk.stride k).start.pair z
  · exact (Local.trans time (clk.stride k).tick).pair (From.pi next)
  exact ((next last).map (fun z => z.getD default)).congr fun n p => by
    rw [done]; rfl

def requests (d : ℕ → ℕ) := Clock.gather (fun n => d n+1) (fun _ p => decide (0 < p))

def suffixes (A : Advice Unit β) (d : ℕ → ℕ) :=
  Clock.gather d (fun n => Edges.raw (Tiers.answers A (n+1)).reverse)

theorem request_record (d : ℕ → ℕ) (n : ℕ) :
    requests d (n+1) = requests d n ++ false :: List.replicate (d (n+1)) true := by
  simp [requests,Clock.gather,List.range_succ_eq_map,List.map_map,Function.comp_def,
    List.map_const']

theorem suffix_record (d : ℕ → ℕ) (n : ℕ) (fit : d (n+1) ≤ n+1) :
    suffixes A d (n+1) =
      suffixes A d n ++ ((Tiers.answers A (n+1)).drop (n+1-d (n+1))).reverse := by
  have len : (Tiers.answers A (n+1)).length = n+1 := by simp [Tiers.answers]
  rw [suffixes,Clock.gather]
  apply congrArg (_ ++ ·)
  rw [List.reverse_drop,len,Nat.sub_sub_self fit]
  apply List.ext_getElem (by simp [len]; omega)
  intro j hj _
  rw [List.length_map,List.length_range] at hj
  simp [Edges.raw,List.getElem?_eq_getElem (by simp [len];omega :
    j < (Tiers.answers A (n+1)).reverse.length)]

def Flat (A : Advice Unit β) (d : ℕ → ℕ) :=
  Printable (fun b => suffixes A d (4*b-1))

variable {d : ℕ → ℕ} {v : ℕ → ℕ → Q} [Alphabet Q]

theorem Clock.requests (h : Clock v) (len : Local v (fun t => segment (d (t+1)))) (C : ℕ)
    (bound : ∀ N, ∑ i ∈ Finset.range (N+1), d i ≤ C*N) :
    Printable (fun b => requests d (4*b-1)) := by
  have marks : Local v (fun _ p => decide (0 < p)) :=
    ((From.input _ v).gate (fun _ l _ _ => l.isSome)).congr fun _ p => by cases p <;> rfl
  refine h.dump (d := fun n => d n+1) (len.increase 1) marks (C+1) ?_
  intro N
  have := bound N
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
    Nat.mul_one,Nat.succ_mul,Nat.mul_succ]
  omega

theorem Clock.flat (h : Clock v) (len : Local v (fun t => segment (d (t+1)))) (C : ℕ)
    (bound : ∀ N, ∑ i ∈ Finset.range (N+1), d i ≤ C*N) (chunk : A.IsChunked) :
    Flat A d := by
  obtain ⟨S,_,u,clk,data⟩ := reversed chunk
  have input := From.input (fun _ => 0) (fun n p => (v n p,u n p))
  exact (h.pair clk).dump (Local.trans (input.map Prod.fst) len)
    (Local.trans (input.map Prod.snd) data) C
    (fun N => (bound N).trans (Nat.mul_le_mul_left C (Nat.le_succ N)))

namespace Edges

variable {I : Type} [Alphabet I] {e : Edges I β}

def lengths (e : Edges I β) (n : ℕ) := (e.label n).length

omit [Alphabet β] [Alphabet I] in
theorem fits (ok : e.Valid) (empty : e.label 0 = []) (n : ℕ) : e.lengths n ≤ n := by
  cases n with
  | zero => simp [lengths,empty]
  | succ n =>
    have h := ok.length (n+1) (by omega)
    rw [answer,List.length_append] at h
    unfold lengths
    omega

omit [Alphabet I] in
theorem stock_eq (ok : e.Valid) (empty : e.label 0 = [])
    (correct : ∀ n, 0 < n → e.answer n = Tiers.answers A n) (n : ℕ) :
    e.stock n = suffixes A e.lengths n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have len := ok.length (n+1) (by omega)
    rw [answer,List.length_append] at len
    rw [stock,ih,suffix_record _ _ (fits ok empty _),← correct _ (by omega),answer,lengths,
      show n+1-(e.label (n+1)).length = (e.stem (n+1)).length by omega,
      List.drop_left]

attribute [local instance] MenuLinks.pieceAlphabet

theorem Agenda.criterion {R W C : ℕ} (h : Agenda e v) (ok : e.Valid) (empty : e.label 0 = [])
    (correct : ∀ n, 0 < n → e.answer n = Tiers.answers A n)
    (pos : 0 < R) (width : e.Width R W)
    (bound : ∀ N, ∑ i ∈ Finset.range (N+1), e.lengths i ≤ C*N) :
    Printable (fun b => requests e.lengths (4*b-1)) ∧ (A.IsChunked ↔ Flat A e.lengths) := by
  have clk : Clock v := ⟨h.start,h.tick⟩
  have len : Local v (fun t => Unary.segment (e.lengths (t+1))) := h.counters.map Prod.fst
  refine ⟨clk.requests len C bound,clk.flat len C bound,fun flat => ?_⟩
  have data : Supplied e := (From.map flat (fun x => x.getD default)).congr fun b p => by
    rw [stock_eq ok empty correct]; rfl
  exact (h.plannable ok pos width ⟨C,bound⟩ data).chunked move .out fun b n hn lt =>
    (playback ok pos empty (fun _ => colors width _) b n hn lt).trans (correct _ hn)

end Edges

theorem flat_criterion (h : A.IsUniformlyLocallySimulatable) :
    ∃ (d : ℕ → ℕ) (C : ℕ), (∀ n, d n ≤ n) ∧
      (∀ N, ∑ i ∈ Finset.range (N+1), d i ≤ C*N) ∧
      Printable (fun b => requests d (4*b-1)) ∧ (A.IsChunked ↔ Flat A d) := by
  obtain ⟨c,K,w,d⟩ := Tiers.of_uniform h
  obtain ⟨_,_,_,agenda⟩ := d.agenda
  obtain ⟨ok,width,correct,total⟩ := d.plan
  let e := Tiers.edges (Tiers.answers A) c K w
  have empty : e.label 0 = [] := by simp [e,Tiers.edges,Tiers.answers]
  have cost (N : ℕ) : ∑ i ∈ Finset.range (N+1), e.lengths i ≤ Tiers.rate c K*(K*K)*N := by
    rw [Nat.mul_assoc, Nat.mul_comm (K*K)]
    exact total N
  exact ⟨e.lengths,_,Edges.fits ok empty,cost,
    agenda.criterion ok empty correct (by unfold Tiers.rate; positivity) width cost⟩

end CellularAutomata.Advice.Unary
