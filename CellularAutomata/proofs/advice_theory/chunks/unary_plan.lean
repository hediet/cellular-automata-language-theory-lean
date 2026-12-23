import CellularAutomata.proofs.advice_theory.chunks.tier_tests
import CellularAutomata.proofs.advice_theory.chunks.horizon
import CellularAutomata.proofs.uniform_local.packing.batch

/-!
# Finite data for a unary plan

The decoder has no argument for the advice, menu, witness words,
successful table slots, or coloring. Its inputs are one endpoint
machine, the packet kit and two constants. The column budget below
is distinct from an elapsed-time bound for a physical producer.
-/

namespace CellularAutomata.Advice.Unary

open Tiers UniformLocal.Pace.Packing

structure Recipe (β : Type) [Alphabet β] where
  c : ℕ
  K : ℕ
  control : CArtTransducer Unit (Cell K × Clock.Bits K)
  kit : Kit β

namespace Recipe

variable {β : Type} [Alphabet β] (P : Recipe β)

def note (n : ℕ) := P.control.trace (List.replicate n ()) (n-1)

def date (n : ℕ) (j : Ix P.K) (r : ℕ) :=
  track P.K (fun t => (P.note t).2) r (n-1) (some j)

def base (n : ℕ) (j : Ix P.K) :=
  if j.val = 0 then n else P.date n j 1

def anchor (n : ℕ) :=
  let i := (P.note n).1
  if n = 0 then 0 else cap P.c (P.base n i.1) (P.date n i.1 i.2.val)

def demand (n : ℕ) := n-P.anchor n

def store (n : ℕ) (i : Cell P.K) : Cell P.K ⊕ ℕ :=
  let lower := Clock.prev P.K i.1
  if (P.note n).2 i.1 then
    if i.2.val = i.1.val then .inr (cap P.c (P.base n lower) n - P.anchor n)
    else .inl (lower,i.2)
  else .inl i

noncomputable def data : Edges (Cell P.K) β where
  parent n := (P.note n).1
  label n := P.kit.suffix (Blocks.size n) n (P.demand n)
  save := P.store

abbrev speed := rate P.c P.K
abbrev width := P.K*P.K
abbrev Lane := Fin (P.width+1)

noncomputable def paint (b : ℕ) := P.data.coloring P.speed P.width (2*b-1)

noncomputable def plan := P.data.plan P.speed P.paint

structure Sound (A : Advice Unit β) : Prop where
  valid : P.data.Valid
  width_le : P.data.Width P.speed P.width
  sizes : ∀ n, (P.data.label n).length = P.demand n
  answers : ∀ n, 0 < n → P.data.answer n = Tiers.answers A n
  linear : ∃ B, P.kit.Linear B

variable {P} {A : Advice Unit β} {w : ℕ → ℕ × ℕ}

private def Emits (P : Recipe β) (A : Advice Unit β) (w : ℕ → ℕ × ℕ) :=
  ∀ n, P.note n = (atWin P.K w n,flags (answers A) P.c P.K n)

private theorem old (h : P.Emits A w) (n : ℕ) (j : Ix P.K) (r : ℕ) :
    P.date n j r = (before (answers A) P.c n j.val).time r := by
  simp only [date,h _,track_eq,before]

private theorem base_eq (h : P.Emits A w) {n : ℕ} (pos : 0 < n) (i : Ix P.K) :
    P.base n i = (before (answers A) P.c n i.val).base := by
  rw [base]
  split
  next z => rw [before,z,zero,Nat.sub_add_cancel pos]
  exact (old h n i 1).trans (first_date _ _ _ _ (by omega))

private theorem attached (h : P.Emits A w) (decisions : Decisions A P.c P.K w) (n : ℕ) :
    P.anchor n = (attachment (answers A) P.c w n).length := by
  by_cases z : n = 0
  · subst n
    have init (j r : ℕ) : (before (answers A) P.c 0 j).time r = 0 := rfl
    simp [anchor,attachment,held,init,answers]
  have pos := Nat.pos_of_ne_zero z
  have won := decisions.wins n pos
  have len : ∀ m, (answers A m).length = m := by simp [answers]
  simp only [anchor,ite_eq_right z,base_eq h pos,old h,h n,atWin,index,
    min_eq_left won.bound,min_eq_left (won.index.2.trans won.bound),
    attachment,before,held_length len won.index.1 won.index.2]

private theorem saved (h : P.Emits A w) (d : Decisions A P.c P.K w) (n : ℕ) (i : Cell P.K) :
    P.store n i = record (answers A) P.c P.K w n i := by
  simp only [store,h n,flags,lamp,decide_eq_true_eq,Fresh,record]
  split
  next active =>
    have lower : Clock.prev P.K i.1 = index P.K (i.1.val-1) := by
      apply Fin.ext
      simp [Clock.prev,index]
    simp only [base_eq h active.1,attached h d n,offset]
    split
    · rfl
    rw [lower]
  rfl

private theorem sound (h : P.Emits A w) (d : Decisions A P.c P.K w)
    (budget : ∃ B, P.kit.Linear B)
    (exactRead : ∀ H n k, H ≤ n → n ≤ 2*H → k ≤ n →
      P.kit.suffix H n k = (answers A n).drop (n-k)) : P.Sound A := by
  let e := edges (answers A) P.c P.K w
  have len : ∀ n, (answers A n).length = n := by simp [answers]
  have label (n : ℕ) : P.kit.suffix (Blocks.size n) n (P.demand n) = e.label n := by
    by_cases z : n = 0
    · subst n
      apply List.eq_nil_of_length_eq_zero (by simp [Kit.suffix,demand]) |>.trans
      symm
      apply List.eq_nil_of_length_eq_zero
      simp [e,label_size len,charge]
    have range := Blocks.range n
    have le : (attachment (answers A) P.c w n).length ≤ n :=
      (d.wins n (Nat.pos_of_ne_zero z)).prefixOf.length_le.trans_eq (len n)
    rw [exactRead _ _ (P.demand n) (range.2.2 (by omega)) range.2.1.le (Nat.sub_le ..),demand,
      attached h d,Nat.sub_sub_self le]
    rfl
  have same : P.data = e := by
    have par : (fun n => (P.note n).1) = atWin P.K w := by funext n; rw [h n]
    rw [data,par,funext label,funext (fun n => funext (saved h d n))]
    rfl
  obtain ⟨valid,width,done,_⟩ := d.plan
  refine ⟨same.symm ▸ valid,same.symm ▸ width,fun n => ?_,same.symm ▸ done,budget⟩
  rw [same,label_size len,demand,attached h d]
  rfl

theorem exists_sound (h : A.IsUniformlyLocallySimulatable) : ∃ P : Recipe β, P.Sound A := by
  obtain ⟨c,K,w,d⟩ := Tiers.of_uniform h
  obtain ⟨C,ok⟩ := Chunks.trace_of_tests _ (d.parent.pair d.writes)
  obtain ⟨kit,B,bill,read⟩ := Kit.batch h
  let P : Recipe β := ⟨c,K,C,kit⟩
  refine ⟨P,sound (w := w) ?_ d ⟨B,bill⟩ read⟩
  intro n
  simpa [P,note] using ok (List.replicate n ())

namespace Sound

variable (h : P.Sound A)
include h

theorem empty : P.data.label 0 = [] :=
  List.eq_nil_of_length_eq_zero ((h.sizes 0).trans (Nat.zero_sub ..))

theorem colors (b : ℕ) : P.data.Colors P.speed (2*b-1) (P.paint b) :=
  Edges.colors h.width_le _

theorem play (b n : ℕ) (pos : 0 < n) (le : n < 2*b) :
    Blocks.bank Edges.move P.plan b n .out = Tiers.answers A n :=
  (Edges.playback h.valid (by unfold speed rate; positivity) h.empty h.colors b n pos le).trans
    (h.answers _ pos)

theorem of_producer {Q : Type} [Alphabet Q]
    (M : Producer Q (Blocks.Signal (MenuLinks.Move
      (Edges.Slot (Cell P.K) P.Lane) β P.speed)))
    (fast : M.Prints (Blocks.signal P.plan)) : A.IsChunked :=
  Edges.of_producer h.valid (by unfold speed rate; positivity) h.empty h.answers h.colors M fast

attribute [local instance] MenuLinks.pieceAlphabet

theorem of_plan (fast : Plannable P.plan) : A.IsChunked :=
  fast.chunked Edges.move .out h.play

end Sound
end Recipe
end CellularAutomata.Advice.Unary
