import CellularAutomata.proofs.uniform_local.pace.arrival
import CellularAutomata.proofs.uniform_local.pace.sampler

/-!
# Restoring an exact endpoint from a high tip

Number a cone by its right edge `n` (a prefix length) and height `t`.
Before the left edge crosses the border, run at unit speed. Afterwards
compute height `3*t+1-n`. The left and middle neighbours are then exactly
one and two levels behind. Two old values and one value on the adjacent
diagonal suffice to fill the resulting triangle. The empty cone runs its
own changing exterior, not a fixed blank state.

Finally freeze the first height `n-1` on each incoming diagonal. Neither
table is told `n`, `t`, or the amount of height lost in the original query.
-/

namespace CellularAutomata.UniformLocal.Pace.Retime

open CellAutomaton

variable {α β X : Type}

private inductive Lane where
  | top | prev | older | side
  deriving Fintype, DecidableEq, Inhabited

private def block (a b c d : X) : Lane → X
  | .top => a
  | .prev => b
  | .older => c
  | .side => d

private structure Flags where
  fresh : Bool
  blank : Bool
  crossed : Bool
  deriving Fintype, DecidableEq, Inhabited

private def flags (t n : ℕ) : Flags := ⟨decide (t = 0),decide (n = 0),decide (n ≤ 2*t)⟩

private def advance (δ : X → X → X → X) (l m r : Flags) (x y z : Lane → X) : Lane → X :=
  if r.blank then
    let a := δ (z .top) (z .top) (z .top)
    let b := δ a a a
    block (δ b b b) b a b
  else if l.crossed = false then
    block (δ (x .top) (y .top) (z .top)) (z .top) (z .prev) (y .top)
  else if m.blank then
    let a := δ (x .prev) (y .prev) (z .top)
    let b := δ (x .top) (y .top) a
    let c := δ (y .top) (y .top) (y .top)
    block (δ c c b) b a c
  else
    let a := if m.crossed then δ (x .older) (y .prev) (z .top)
      else if r.fresh then z .top else δ (x .older) (y .prev) (z .prev)
    let b := δ (x .prev) (y .top) a
    let c := δ (x .side) (x .prev) (y .top)
    block (δ (x .top) c b) b a c

private abbrev rise (α : Type) : Table (Option α) (Option α) where
  Control := Flags
  Slot := Lane
  start u :=
    let a := Term.leaf (.inl u)
    (⟨true,u.isNone,u.isNone⟩,block (if u.isNone then .node a a a else a) a a a)
  step d :=
    let read := fun i j => Term.leaf (.inr (i,j))
    (⟨false,(d 2).blank,(d 0).crossed⟩,advance .node (d 0) (d 1) (d 2) (read 0) (read 1) (read 2))
  read _ := .leaf (.inr .top)

private def clock (t n : ℕ) := t + (2*t+1-n)

private def cells (h : ℕ) (v : Word α) :=
  block (tip h v) (tip (h-1) v) (tip (h-2) v) (if h = 0 then tip 0 v else tip (h-1) v.dropLast)

private theorem triangle (t : ℕ) (v : Word α) :
    advance .node (flags t v.dropLast.dropLast.length) (flags t v.dropLast.length) (flags t v.length)
      (cells (clock t v.dropLast.dropLast.length) v.dropLast.dropLast)
      (cells (clock t v.dropLast.length) v.dropLast) (cells (clock t v.length) v) =
    cells (clock (t+1) v.length) v := by
  simp only [List.length_dropLast]
  by_cases empty : v.length = 0
  · rw [List.eq_nil_of_length_eq_zero empty]
    simp only [List.length_nil,List.dropLast_nil,Nat.zero_sub,
      show clock (t+1) 0 = clock t 0+3 by unfold clock;omega]
    rfl
  by_cases single : v.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp single
    simp only [List.length_singleton, Nat.sub_self,Nat.zero_sub,
      show clock t 0 = 3*t+1 by unfold clock;omega,
      show clock t 1 = 3*t by unfold clock;omega,
      show clock (t+1) 1 = 3*t+3 by unfold clock;omega]
    rfl
  by_cases far : 2*t+2 < v.length
  · rw [show clock (t+1) v.length = t+1 by unfold clock;omega,
      show clock t (v.length-1-1) = t by unfold clock;omega,
      show clock t (v.length-1) = t by unfold clock;omega,
      show clock t v.length = t by unfold clock;omega]
    simp only [advance,flags,decide_eq_true_eq,ite_eq_right empty,
      decide_eq_false_iff_not,ite_eq_left (by omega : ¬v.length-1-1 ≤ 2*t)]
    rfl
  by_cases rim : v.length = 2*t+2
  · rw [show clock (t+1) v.length = t+2 by unfold clock;omega,
      show clock t (v.length-1-1) = t+1 by unfold clock;omega,
      show clock t (v.length-1) = t by unfold clock;omega,
      show clock t v.length = t by unfold clock;omega]
    simp only [advance,flags,decide_eq_true_eq,ite_eq_right empty,
      decide_eq_false_iff_not,
      ite_eq_right (by omega : ¬¬v.length-1-1 ≤ 2*t),
      ite_eq_right (by omega : v.length-1 ≠ 0),ite_eq_right (by omega : ¬v.length-1 ≤ 2*t)]
    cases t <;> rfl
  rw [show clock (t+1) v.length = clock t v.length+3 by unfold clock;omega,
    show clock t (v.length-1-1) = clock t v.length+2 by unfold clock;omega,
    show clock t (v.length-1) = clock t v.length+1 by unfold clock;omega]
  simp only [advance,flags,decide_eq_true_eq,ite_eq_right empty,
    decide_eq_false_iff_not,
    ite_eq_right (by omega : ¬¬v.length-1-1 ≤ 2*t),ite_eq_right (by omega : v.length-1 ≠ 0),
    ite_eq_left (by omega : v.length-1 ≤ 2*t)]
  rfl

private theorem raised (C : CArtTransducer α β) (t : ℕ) (v : Word α) :
    (tip t v).eval ((rise α).compile C) =
      (flags t v.length,fun i => (cells (clock t v.length) v i).eval C) := by
  induction t generalizing v with
  | zero =>
    cases v with
    | nil => exact Prod.ext rfl (by funext i;cases i <;> rfl)
    | cons a v =>
      rw [show clock 0 (a::v).length = 0 by simp [clock]]
      have last := List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil a v)
      simp only [cells,tip,Term.eval,last]
      exact Prod.ext (by simp [rise,Table.compile,Table.map,flags])
        (by funext i;cases i <;> rfl)
  | succ t ih =>
    rw [tip,Term.eval,ih,ih,ih]
    refine Prod.ext ?_ ?_
    · change Flags.mk false _ (flags t v.dropLast.dropLast.length).crossed = _
      simp only [flags,List.length_dropLast]
      congr 1
      simp
      omega
    funext i
    rw [← triangle]
    generalize flags t v.dropLast.dropLast.length = l
    generalize flags t v.dropLast.length = m
    generalize flags t v.length = r
    change (advance Term.node l m r (fun j => .leaf (.inr ((0 : Fin 3),j)))
      (fun j => .leaf (.inr (1,j))) (fun j => .leaf (.inr (2,j))) i).plug C _ = _
    unfold advance
    split_ifs <;> cases i <;> rfl

/-- Retiming also works at every register, not just the endpoint. The
same table and slot assignment serve all physical times and positions. -/
theorem registers [Alphabet β] (T : Table (Option α) (Option β)) :
    ∃ (U : Table (Option α) (Option β)) (f : T.Slot → U.Slot),
      Function.Injective f ∧
      ∀ w t p i h v, Holds T w t p i h v → 2*v.length ≤ 3*h+2 →
        Diagonal.Stored U w t p (f i) v := by
  refine ⟨T.comp (rise β),fun i => (i,Lane.top),fun _ _ eq => congrArg Prod.fst eq,
    fun w t p i h v hit high =>
    ⟨clock h v.length,?_,by unfold clock;omega⟩⟩
  apply Probe.identify
  intro C
  rw [← Mesh.selected]
  change (((Mesh.selectSlot T i).comp (rise β)).compile C).comp w t p = _
  rw [← (Table.comp_hom (rise β) C _).some.comp_eq,Mesh.selected]
  unfold Holds at hit
  rw [hit,raised]
  rfl

private abbrev freeze (α : Type) : Table (Option α) (Option α) where
  Control := Bool
  Slot := Bool
  start a := (a.isNone,fun _ => .leaf (.inl a))
  step d :=
    let ref := fun j => Term.leaf (.inr (j,false))
    (d 1,fun i => if i && d 1 then .leaf (.inr (2,true)) else .node (ref 0) (ref 1) (ref 2))
  read _ := .leaf (.inr true)

private theorem frozen (C : CArtTransducer α β) (t : ℕ) (v : Word α) :
    let s := (tip t v).eval ((freeze α).compile C)
    s.1 = decide (v.length ≤ t) ∧ s.2 false = (tip t v).eval C ∧
      s.2 true = (tip (min t (v.length-1)) v).eval C := by
  induction t generalizing v with
  | zero =>
    have eq : v.getLast?.isNone = decide (v.length ≤ 0) := by
      cases v with
      | nil => rfl
      | cons a v => simp [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil a v)]
    exact ⟨eq,rfl,rfl⟩
  | succ t ih =>
    let s := fun w => (tip t w).eval ((freeze α).compile C)
    have main : ((tip (t+1) v).eval ((freeze α).compile C)).2 false = (tip (t+1) v).eval C := by
      rw [tip,Term.eval,Term.eval]
      change C.δ ((s _).2 false) ((s _).2 false) ((s _).2 false) = _
      rw [(ih _).2.1,(ih _).2.1,(ih _).2.1]
    refine ⟨?_,main,?_⟩
    · change (s v.dropLast).1 = _
      rw [(ih _).1,List.length_dropLast]
      simp only [decide_eq_decide];omega
    change (if true && (s v.dropLast).1 then Term.leaf (.inr ((2 : Fin 3),true)) else
        .node (.leaf (.inr (0,false))) (.leaf (.inr (1,false))) (.leaf (.inr (2,false)))).plug C _ = _
    rw [Bool.true_and,apply_ite (Term.plug C _)]
    change (if (s v.dropLast).1 then (s v).2 true
      else ((tip (t+1) v).eval ((freeze α).compile C)).2 false) = _
    rw [(ih _).1,List.length_dropLast,(ih _).2.2,main]
    split
    · rename_i h
      have := of_decide_eq_true h
      rw [min_eq_right (by omega),min_eq_right (by omega)]
    · rename_i h
      simp only [decide_eq_true_eq] at h
      rw [min_eq_left (by omega)]

def restore (T : Table (Option α) (Option β)) := (T.comp (rise β)).comp (freeze β)

theorem restored [Alphabet β] (T : Table (Option α) (Option β)) (w : Word α) {t : ℕ}
    {v : Word β} (eq : endpoint T w = tip t v) (high : 2*v.length ≤ 3*t+2) :
    endpoint (restore T) w = root v := by
  apply Probe.identify
  intro C
  rw [endpoint_eval,restore,← (Table.comp_hom (freeze β) C _).some.trace_eq,
    ← (Table.comp_hom (rise β) _ T).some.trace_eq,← endpoint_eval,eq,raised]
  let D := (freeze β).compile C
  change C.project (((tip (clock t v.length) v).eval D).2 true) = _
  rw [(frozen _ _ _).2.2,min_eq_right (by unfold clock;omega)]
  rfl

private def Padded (f : α → Option β) (u : Word α) (v : Word β) :=
  ∃ d, u.map f = List.replicate d none ++ v.map some

private theorem pop {f : α → Option β} {u : Word α} {v : Word β} (h : Padded f u v) :
    u.getLast?.bind f = v.getLast? ∧ Padded f u.dropLast v.dropLast := by
  obtain ⟨d,eq⟩ := h
  have last : u.getLast?.bind f = (u.map f).getLast?.getD none := by
    rw [List.getLast?_map]
    cases u.getLast? <;> rfl
  rw [last,eq,Padded,List.map_dropLast,eq]
  cases v using List.reverseRecOn with
  | nil =>
    refine ⟨?_,d-1,by simp [List.dropLast_eq_take,List.take_replicate]⟩
    cases d <;> simp [List.getLast?_eq_getElem?]
  | append_singleton v x =>
    simp only [List.map_append,List.map_singleton,← List.append_assoc]
    exact ⟨by simp,d,by simp⟩

/-- Treat leading blanks as genuine exterior and freeze at the deadline
of the remaining word. The table is not given the length of the padding. -/
def unpad (f : α → Option β) : Table (Option α) (Option β) where
  Control := Bool
  Slot := Bool
  start a := (freeze β).start (a.bind f)
  step := (freeze β).step
  read := (freeze β).read

private theorem unpadded (f : α → Option β) (C : CArtTransducer β Bool) (t : ℕ)
    {u : Word α} {v : Word β} (h : Padded f u v) :
    (tip t u).eval ((unpad f).compile C) = (tip t v).eval ((freeze β).compile C) := by
  induction t generalizing u v with
  | zero =>
    change ((freeze β).compile C).embed (u.getLast?.bind f) = _
    rw [(pop h).1];rfl
  | succ t ih =>
    rw [tip,Term.eval,ih (pop (pop h).2).2,ih (pop h).2,ih h]
    rfl

theorem remove [Alphabet β] {σ : Type} (T : Table (Option σ) (Option α)) (f : α → Option β)
    {w : Word σ} {u : Word α} {v : Word β} {d : ℕ}
    (eq : endpoint T w = root u) (pad : u.map f = List.replicate d none ++ v.map some) :
    endpoint (T.comp (unpad f)) w = root v := by
  have size := congrArg List.length pad
  simp only [List.length_map,List.length_append,List.length_replicate] at size
  apply Probe.identify
  intro C
  rw [endpoint_eval,← (Table.comp_hom (unpad f) C T).some.trace_eq,← endpoint_eval,eq,
    root,unpadded f C _ (v := v) ⟨_,pad⟩]
  change C.project (((tip (u.length-1) v).eval ((freeze β).compile C)).2 true) = _
  rw [(frozen _ _ _).2.2,min_eq_right (by omega)]
  rfl

end CellularAutomata.UniformLocal.Pace.Retime
