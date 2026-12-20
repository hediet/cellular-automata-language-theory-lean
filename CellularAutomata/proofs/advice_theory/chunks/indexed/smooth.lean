import CellularAutomata.proofs.advice_theory.chunks.indexed.points

/-!
# Computing the smoothed menu and its cumulative clock

Only constantly many paths reach each depth. Counting vertices one
depth at a time avoids encoding a whole tree in a table of words.
-/

namespace CellularAutomata.Indexed

open Advice.Smoothing Advice.MenuLinks UniformLocal

set_option linter.concreteInstances false

variable {α β X : Type} [Alphabet β] [Collapsed] {m : Source α β} {L : Point α β}

private theorem prefixes [Alphabet X] {v : Word X → Word β} (x : Row v) :
    Search fun w => chain (v w) := by
  refine (Search.range x.length.succ (fun w i => {(v w).take i}) fun π i =>
    Search.single ((x.lift π).take i)).congr fun w => ?_
  ext y
  simp only [mem_chain,Finset.mem_biUnion,Finset.mem_range,Finset.mem_singleton,Nat.lt_succ_iff]
  exact ⟨fun ⟨i,_,eq⟩ => eq.symm ▸ List.take_prefix i (v w),
    fun pre => ⟨_,pre.length_le,List.prefix_iff_eq_take.mp pre⟩⟩

namespace Family

theorem tree (h : Family m.menu) (l : Endpoint L) : Family (m.tree L) :=
  fun v => ((h v).bind (F := fun _ x => chain x) fun _ x => prefixes x).filter
    fun π x => x.length.le (l (v.lift π) x)

theorem leaves (h : Family m.menu) (l : Endpoint L) : Family (m.leaves L) :=
  fun v => (h.tree l v).filter fun π x =>
    (h.tree l (v.lift π)).all fun σ y =>
      ((x.lift σ).pre y).imp (y.length.le ((x.lift σ).length))

theorem weight [Alphabet X] (h : Family m.menu) (l : Endpoint L)
    {p : Word X → Word α} (v : Row p) : Qty fun w => m.weight L (p w) := by
  let slice := fun w i => (m.tree L (p w)).filter fun x => x.length = i
  have small (w i) : (slice w i).card ≤ m.capacity := by
    apply le_trans _ (m.size (p w))
    apply Finset.card_le_card_of_surjOn (fun x => x.take i)
    intro x hx
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hx
    obtain ⟨y,hy,pre⟩ := m.path mem
    exact ⟨y,hy,by rw [← eq];exact (List.prefix_iff_eq_take.mp pre).symm⟩
  have count := v.length.succ.histogram m.capacity (fun w i => (slice w i).card) small
    fun j => fun π i => ((h.tree l (v.lift π)).filter fun σ x => x.length.eq (i.lift σ)).more j
  refine (count.sub (Qty.const 1)).congr fun w _ => ?_
  unfold Source.weight
  congr 1
  symm
  apply Finset.card_eq_sum_card_fiberwise (f := List.length)
  intro x hx
  obtain ⟨_,mem,pre⟩ := m.path hx
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (pre.length_le.trans (m.short _ _ mem)))

structure Timed (V : Meter α β) : Prop where
  point : Endpoint V.point
  clock : ∀ {X} [Alphabet X] {p : Word X → Word α}, Row p → Qty fun w => V.clock (p w)

omit [Alphabet β] [Collapsed] in
private theorem ground_timed : Timed (ground : Meter α β) :=
  ⟨fun _ _ => Qty.zero,fun _ => Qty.zero⟩

private theorem rising (h : Family m.menu) {V : Meter α β} (t : Timed V) (l : Endpoint L) :
    Timed (m.rising V L) :=
  ⟨l,fun v => ((v.length.mul _).add ((t.clock v).mul 2)).sub (h.weight l v)⟩

private theorem falling (h : Family m.menu) {V : Meter α β} (t : Timed V) (l : Endpoint L) :
    Timed (m.falling V L) :=
  ⟨l,fun v => ((t.clock v).mul 2).add (h.weight l v)⟩

variable [Alphabet α]

private theorem split (h : Family m.menu) (k i : ℕ) {U V : Meter α β}
    (lo : Timed U) (hi : Timed V) : ∀ Z ∈ m.split k i U V, Timed Z := by
  induction k generalizing i U V with
  | zero => simp [Source.split,lo,hi]
  | succ k ih =>
    have pivot : Endpoint (m.pivot i U.point V.point) := h.pivot i lo.point hi.point
    intro Z mem
    rw [Source.split] at mem
    exact (List.mem_append.mp mem).elim
      (ih (i+1) lo (h.rising lo pivot) Z)
      (ih i (h.falling hi (h.gate pivot hi.point)) hi Z)

theorem points (h : Family m.menu) : ∀ Z ∈ m.points, Timed Z :=
  h.split _ _ ground_timed (h.rising ground_timed h.outer)

theorem clock [Alphabet X] (h : Family m.menu) {p : Word X → Word α} (v : Row p) :
    Qty fun w => m.clock (p w) :=
  (v.length.mul m.speed).add (Qty.list m.points (fun w Z => Z.clock (p w))
    fun Z hz => (h.points Z hz).clock v)

theorem smooth (h : Family m.menu) : Family m.smooth := by
  intro X _ p v
  have trees (S : List (Meter α β)) (ok : ∀ Z ∈ S, Timed Z) :
      Search fun w => S.foldr (fun Z s => m.leaves Z.point (p w) ∪ s) ∅ := by
    induction S with
    | nil => exact Search.empty
    | cons Z S ih =>
      exact (h.leaves (ok Z List.mem_cons_self).point v).union
        (ih fun Y hy => ok _ (List.mem_cons_of_mem _ hy))
  have outer := h.leaves h.outer v
  have forks := outer.bind
    (F := fun w x => (m.leaves m.outer (p w)).image (fork x))
    fun π x => (outer.lift π).image (f := fun w => fork _) fun σ y => (x.lift σ).meet y
  refine (trees m.points h.points).union (forks.congr fun w => ?_)
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_product,Prod.exists]
  grind

end Family
end CellularAutomata.Indexed
