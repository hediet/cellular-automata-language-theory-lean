import CellularAutomata.proofs.advice_theory.chunks.indexed.counts
import CellularAutomata.proofs.advice_theory.chunks.smoothing.menu

/-!
# Evaluating moving endpoints

The chase is a bounded quantifier formula on earlier cuts. It does not
require iterating the real-time menu algorithm once per input letter.
-/

namespace CellularAutomata.Indexed

open Advice.Smoothing Advice.MenuLinks

set_option linter.concreteInstances false

variable {α β X : Type} [Alphabet β] {m : Source α β} {L U : Point α β}

def Family (M : Word α → Finset (Word β)) :=
  ∀ {X} [Alphabet X] {p : Word X → Word α}, Row p → Search fun w => M (p w)

def Endpoint (L : Point α β) :=
  ∀ {X} [Alphabet X] {p : Word X → Word α} {r : Word X → Word β}, Row p → Row r →
    Qty fun w => L (p w) (r w)

private theorem Qty.later [Alphabet X] [Collapsed] {n i : Word X → ℕ}
    {P : Word X → ℕ → Prop} (h : Qty n) (a : Qty i) (t : Queries P) :
    MenuTests.Test fun w => ∀ j, i w < j → j ≤ n w → P w j :=
  (h.all_le (P := fun w j => i w < j → P w j) fun π j =>
    ((a.lift π).lt j).imp (t π j)).congr fun _ =>
      forall_congr' fun _ => ⟨fun g x y => g y x,fun g x y => g y x⟩

namespace Family

variable [Collapsed] [Alphabet X] {p : Word X → Word α} {r : Word X → Word β}
  {j : Word X → ℕ}

theorem best (h : Family m.menu) (v : Row p) (z : Row r) :
    Qty fun w => m.best (p w) (r w) := by
  refine Qty.of_lt v.length (fun w => Finset.sup_le fun x hx =>
    m.short _ _ (Finset.mem_filter.mp hx).1) ?_
  intro Y _ d π hd
  refine ((h (v.lift π)).ex (P := fun w x => x <+: r (w.map π) ∧ d w < x.length)
    fun σ x => (x.pre ((z.lift π).lift σ)).conj ((hd.lift σ).lt x.length)).congr fun w => ?_
  simp only [Source.best,Finset.lt_sup_iff,Finset.mem_filter,and_assoc]

variable [Alphabet α]

theorem demand (h : Family m.menu) (v : Row p) (z : Row r) :
    Qty fun w => m.demand (p w) (r w) := by
  refine Qty.of_lt v.length (fun w => ?_) ?_
  · obtain ⟨_,mem,_,le⟩ := m.match_demand (p w) (r w)
    exact le.trans (m.short _ _ mem)
  intro Y _ d π hd
  have u := v.lift π
  simp only [Nat.lt_iff_add_one_le,m.le_demand]
  refine u.length.all_le fun σ i => ?_
  have a := u.lift σ
  exact (hd.succ.lift σ).le ((h.best (a.take i) ((z.lift π).lift σ)).add
    ((a.length.sub i).mul m.speed))

theorem past (h : Family m.menu) (v : Row p) : Search fun w => m.past (p w) :=
  Search.range v.length.succ (fun w i => m.menu ((p w).take i)) fun π i =>
    h ((v.lift π).take i)

theorem request (h : Family m.menu) (v : Row p) (x : Row r) (k : Qty j) :
    Qty fun w => m.request (p w) (r w) (j w) := by
  refine Qty.of_lt k (fun _ => m.request_le ..) ?_
  intro Y _ d π hd
  have u := v.lift π
  simp only [Source.request,Finset.lt_sup_iff,Finset.mem_filter,and_assoc]
  refine (h.past u).ex fun σ z => ?_
  have common := ((x.lift π).lift σ).common z
  exact (common.le ((k.lift π).lift σ)).conj
    ((hd.lift σ).lt ((h.demand (u.lift σ) z).min common))

omit [Alphabet X] in
theorem outer (h : Family m.menu) : Endpoint m.outer :=
  fun v r => h.request v r r.length

omit [Alphabet X] [Alphabet α] in
theorem rank (h : Family m.menu) (i : ℕ) : Endpoint (m.rank i) := by
  intro X _ p r v x
  refine Qty.of_lt x.length (fun w => ?_) ?_
  · exact le_of_eq_of_le (m.rank_clip i (p w) (List.prefix_rfl (l := r w))) (min_le_left ..)
  intro Y _ d π hd
  simp only [m.lt_rank]
  exact ((h (v.lift π)).filter fun σ y =>
    (hd.succ.lift σ).le (((x.lift π).lift σ).common y)).more i

omit [Alphabet X] in
theorem pivot (h : Family m.menu) (i : ℕ) (l : Endpoint L) (u : Endpoint U) :
    Endpoint (m.pivot i L U) := by
  intro X _ p r v x
  refine Qty.of_lt ((l v x).add (u v x)) (fun w =>
    (m.pivot_bounds ..).2.trans (max_le (Nat.le_add_right ..)
      ((min_le_left ..).trans (Nat.le_add_left ..)))) ?_
  intro Y _ d π hd
  have a := v.lift π
  have b := x.lift π
  simp only [Source.pivot,Nat.lt_iff_add_one_le,le_chase]
  refine a.length.ex_le fun σ t => ?_
  have f := a.lift σ
  have g := b.lift σ
  have d' := hd.succ.lift σ
  refine (d'.le ((l (f.take t) g).add ((f.length.sub t).mul m.speed))).conj ?_
  refine f.length.later t fun τ j => ?_
  have cut := (f.lift τ).take j
  have y := g.lift τ
  exact (d'.lift τ).le
    (((u cut y).min (h.rank i cut y)).add (((f.lift τ).length.sub j).mul m.speed))

omit [Alphabet X] in
theorem gate (h : Family m.menu) (l : Endpoint L) (u : Endpoint U) :
    Endpoint (m.gate L U) := by
  intro X _ p r v x
  refine Qty.of_lt (u v x) (fun _ => le_of_not_gt fun lt => lt_irrefl _ (m.lt_gate.mp lt).1) ?_
  intro Y _ j π hj
  simp only [m.lt_gate]
  exact (hj.lt ((u v x).lift π)).conj
    ((h.request (v.lift π) (x.lift π) hj).le ((l v x).lift π))

end Family
end CellularAutomata.Indexed
