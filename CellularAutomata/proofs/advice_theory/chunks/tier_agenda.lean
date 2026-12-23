import CellularAutomata.proofs.advice_theory.chunks.ages
import CellularAutomata.proofs.advice_theory.chunks.tier_tests

/-!
# A local agenda for the tier decisions

Store the age of each old base already multiplied by `c+1`. At a
save, the scaled age of the preceding base is exactly the omission.
Increasing all surviving counters and redirecting copies takes a
fixed number of steps, even when a date is far in the past.
-/

namespace CellularAutomata.Advice.Tiers

open Unary Classical

variable {β : Type} [Alphabet β] {A : Advice Unit β} {c K : ℕ} {w : ℕ → ℕ × ℕ}

private def scaled (y : ℕ → Word β) (c n j : ℕ) :=
  (c+1)*(n+1-(ledger y c n j).base)

private theorem scaled_le (y : ℕ → Word β) (c n j : ℕ) :
    (ledger y c n j).base ≤ n+1 :=
  (base_order y c n (Nat.zero_le j)).trans (zero y c n).le

private theorem scaled_next (y : ℕ → Word β) (c n j : ℕ) (pos : 0 < j) :
    scaled y c (n+1) j =
      scaled y c n (if Fresh y c (n+1) j then j-1 else j) + (c+1) := by
  simp only [scaled,ledger,update,ite_eq_right pos.ne',Fresh,before,Nat.add_sub_cancel,
    Nat.zero_lt_succ,true_and]
  split
  · have := scaled_le y c n (j-1)
    rw [← Nat.mul_succ]
    congr 1
    dsimp only
    omega
  have := scaled_le y c n j
  rw [← Nat.mul_succ]
  congr 1
  omega

private theorem omitted (h : Decisions A c K w) (n : ℕ) (i : Cell K) :
    (edges (answers A) c K w).omission (n+1) i =
      if Fresh (answers A) c (n+1) i.1.val ∧ i.2.val = i.1.val then
        scaled (answers A) c n (i.1.val-1) else 0 := by
  have len : ∀ m, (answers A m).length = m := by simp [answers]
  simp only [Edges.omission,Edges.bill,Edges.debt,Edges.limit,label_size len,
    show (edges (answers A) c K w).save = record (answers A) c K w by rfl,record,Fresh]
  split
  next fresh =>
    split
    next eq =>
      have hit := new_edge (h.wins (n+1) (by omega)) fresh
      have bound := scaled_le (answers A) c n (i.1.val-1)
      rw [ite_eq_left (And.intro fresh eq)]
      simp only [Sum.elim_inr,id_eq,offset,charge,scaled,cap,before,Nat.add_sub_cancel,Nat.succ_mul]
      simp only [before,Nat.add_sub_cancel,cap] at hit
      omega
    next diff => simp [diff]
  next notFresh =>
    simp only [notFresh,false_and,ite_false,Sum.elim_inl,Nat.sub_self]

private def indexStep (a : Clock.Bits K) (i : Cell K) : Option (Cell K) :=
  if a i.1 then
    if i.2.val = i.1.val then none else some (Clock.prev K i.1,i.2)
  else some i

private theorem header_step (y : ℕ → Word β) (c K : ℕ) (w : ℕ → ℕ × ℕ) (n : ℕ) :
    (edges y c K w).header n =
      (atWin K w n,indexStep (flags y c K n)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  have lower : Clock.prev K i.1 = index K (i.1.val-1) := by
    apply Fin.ext
    simp [Clock.prev,index]
  simp only [Edges.header,edges,record,indexStep,flags,lamp,Fresh,decide_eq_true_eq,lower]
  split_ifs <;> rfl

theorem Decisions.agenda (h : Decisions A c K w) :
    ∃ (Q : Type) (_ : Alphabet Q) (v : ℕ → ℕ → Q),
      Edges.Agenda (edges (answers A) c K w) v := by
  let y := answers A
  obtain ⟨C,ok⟩ := Chunks.trace_of_tests _ (h.parent.pair h.writes)
  obtain ⟨Q,_,v,clk,obs⟩ := Unary.Clock.observe
    (u := fun n => (atWin K w n,flags y c K n)) C ok
  let data (n p : ℕ) (j : Ix K) := Unary.segment (scaled y c n j.val) p
  let row (n p : ℕ) := (v n p,data n p)
  have input := From.input (fun _ => 0) row
  have first : Local row v := input.map Prod.fst
  have log := Local.trans first obs
  have counters (j : Ix K) : Local row (fun n => Unary.segment (scaled y c n j.val)) :=
    input.map fun z => z.2 j
  have lit (j : Ix K) : Local row (fun n _ => flags y c K (n+1) j) :=
    log.map (fun z => z.2 j)
  have advance (j : Ix K) : Local row (fun n => Unary.segment (scaled y c (n+1) j.val)) := by
    by_cases z : j.val = 0
    · exact (From.const false).congr fun n p => by simp [scaled,z,zero,Unary.segment]
    refine (From.branch (b := fun n => flags y c K (n+1) j) (lit j)
      ((counters (Clock.prev K j)).increase (c+1))
      ((counters j).increase (c+1))).congr ?_
    intro n p
    rw [scaled_next _ _ _ _ (Nat.pos_of_ne_zero z)]
    by_cases inst : Fresh y c (n+1) j.val <;> simp [flags,lamp,inst,Clock.prev]
  have time : Unary.Clock row := by
    refine ⟨clk.start.pair (From.pi fun j => Built.fixed (scaled y c 0 j.val)),
      (Local.trans first clk.tick).pair (From.pi advance)⟩
  apply Edges.watch h.plan.1 time
  · exact (log.map (fun z => (z.1,indexStep z.2))).congr fun n _ => (header_step ..).symm
  intro i
  refine ((lit i.1).combine (counters (Clock.prev K i.1))
    (fun a z => if a ∧ i.2.val = i.1.val then z else false)).congr ?_
  intro n p
  rw [omitted h]
  simp only [flags,lamp,decide_eq_true_eq,Clock.prev,y]
  split <;> simp [Unary.segment]

end CellularAutomata.Advice.Tiers
