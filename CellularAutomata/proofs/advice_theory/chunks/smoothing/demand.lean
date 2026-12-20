import CellularAutomata.proofs.advice_theory.chunks.linked

/-!
# The demand on a path through a sequence of prefix menus

For a hypothetical answer `z`, the best match at each earlier cut gives a
speed limit on today's demand. Projecting those demands onto a reference
word gives intervals that must be hit. Despite the quantification over
arbitrary answers, only entries of earlier menus need to be inspected.
-/

namespace CellularAutomata.Advice.Smoothing

open MenuLinks

variable {α β : Type}

structure Source (α β : Type) where
  menu : Word α → Finset (Word β)
  capacity : ℕ
  speed : ℕ
  size : ∀ w, (menu w).card ≤ capacity
  short : ∀ w, ∀ v ∈ menu w, v.length ≤ w.length
  root : ∀ w, [] ∈ menu w

abbrev Point (α β : Type) := Word α → Word β → ℕ

def Clips (X : Point α β) :=
  ∀ w, ∀ {r s}, r <+: s → X w r = min r.length (X w s)

variable [DecidableEq β]

def common (r z : Word β) := (fork r z).length

theorem common_clip {r s : Word β} (pre : r <+: s) (z : Word β) :
    common r z = min r.length (common s z) := by
  obtain ⟨a,b⟩ := sides r z
  obtain ⟨c,d⟩ := sides s z
  refine le_antisymm (le_min a.length_le (prefix_fork.mpr ⟨a.trans pre,b⟩).length_le) ?_
  rcases List.prefix_or_prefix_of_prefix pre c with h|h
  · exact (min_le_left ..).trans (prefix_fork.mpr ⟨List.prefix_rfl,h.trans d⟩).length_le
  · exact (min_le_right ..).trans (prefix_fork.mpr ⟨h,d⟩).length_le

theorem common_right {v z : Word β} (pre : v <+: z) (r : Word β) :
    common r v = min v.length (common r z) := by
  simpa only [common,fork_comm v r,fork_comm z r] using common_clip pre r

namespace Source

variable (m : Source α β)

def best (w : Word α) (z : Word β) :=
  ((m.menu w).filter (· <+: z)).sup List.length

def demand (w : Word α) (z : Word β) :=
  (Finset.range (w.length+1)).inf' ⟨0,Finset.mem_range.mpr (by omega)⟩
    fun i => m.best (w.take i) z + m.speed * (w.length-i)

theorem le_demand {w : Word α} {z : Word β} {d : ℕ} :
    d ≤ m.demand w z ↔
    ∀ i ≤ w.length, d ≤ m.best (w.take i) z + m.speed * (w.length-i) := by
  simp only [demand,Finset.le_inf'_iff,Finset.mem_range,Nat.lt_succ_iff]

theorem match_demand (w : Word α) (z : Word β) :
    ∃ v ∈ m.menu w, v <+: z ∧ m.demand w z ≤ v.length := by
  obtain ⟨v,hv,eq⟩ := Finset.exists_mem_eq_sup ((m.menu w).filter (· <+: z))
    ⟨[],Finset.mem_filter.mpr ⟨m.root w,List.nil_prefix⟩⟩ List.length
  obtain ⟨mem,pre⟩ := Finset.mem_filter.mp hv
  refine ⟨v,mem,pre,?_⟩
  have h := (m.le_demand.mp (le_refl (m.demand w z))) w.length le_rfl
  simpa [best,eq] using h

theorem demand_step (w : Word α) (a : α) (z : Word β) :
    m.demand (w ++ [a]) z ≤ m.demand w z + m.speed := by
  apply Nat.sub_le_iff_le_add.mp
  apply m.le_demand.mpr
  intro i hi
  have h := (m.le_demand.mp (le_refl (m.demand (w ++ [a]) z))) i (by simp;omega)
  rw [List.take_append_of_le_length hi,List.length_append,List.length_singleton,
    show w.length+1-i = w.length-i+1 by omega,Nat.mul_succ] at h
  omega

def past (w : Word α) :=
  (Finset.range (w.length+1)).biUnion fun i => m.menu (w.take i)

/-- A longest previously seen prefix preserves *all* the earlier matches. -/
theorem representative (w : Word α) (z : Word β) :
    ∃ u ∈ m.past w, u <+: z ∧ m.demand w u = m.demand w z := by
  have mem (i) (hi : i ≤ w.length) : m.menu (w.take i) ⊆ m.past w :=
    fun _ hv => Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hv⟩
  obtain ⟨u,hu,top⟩ := ((m.past w).filter (· <+: z)).exists_max_image List.length
    ⟨[],Finset.mem_filter.mpr ⟨mem 0 (Nat.zero_le _) (m.root _),List.nil_prefix⟩⟩
  obtain ⟨seen,pre⟩ := Finset.mem_filter.mp hu
  refine ⟨u,seen,pre,?_⟩
  have same (i) (hi : i ≤ w.length) : m.best (w.take i) u = m.best (w.take i) z := by
    unfold best
    congr 1
    apply Finset.filter_congr
    intro v hv
    exact ⟨fun h => h.trans pre,fun h => List.prefix_of_prefix_length_le h pre
      (top v (Finset.mem_filter.mpr ⟨mem i hi hv,h⟩))⟩
  exact eq_of_forall_le_iff fun d => by
    rw [le_demand,le_demand]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]

def request (w : Word α) (r : Word β) (j : ℕ) :=
  ((m.past w).filter fun z => common r z ≤ j).sup fun z => min (m.demand w z) (common r z)

theorem request_spec (w : Word α) (r : Word β) (j : ℕ) :
    ∃ z, common r z ≤ j ∧ m.request w r j ≤ m.demand w z ∧
      m.request w r j ≤ common r z := by
  by_cases pos : 0 < m.request w r j
  · obtain ⟨z,hz,h⟩ := (Finset.le_sup_iff (show (⊥ : ℕ) < m.request w r j from pos)).mp
      (le_refl (m.request w r j))
    exact ⟨z,(Finset.mem_filter.mp hz).2,le_min_iff.mp h⟩
  exact ⟨[],(sides r []).2.length_le.trans (Nat.zero_le _),by omega,by omega⟩

theorem le_request (w : Word α) {r z : Word β} {j : ℕ} (le : common r z ≤ j) :
    min (m.demand w z) (common r z) ≤ m.request w r j := by
  obtain ⟨u,mem,pre,eq⟩ := m.representative w z
  obtain ⟨v,_,sub,long⟩ := m.match_demand w u
  have := long.trans sub.length_le
  refine Finset.le_sup_of_le (b := u) (Finset.mem_filter.mpr
    ⟨mem,by rw [common_right pre];omega⟩) ?_
  rw [common_right pre,eq]
  omega

theorem request_le (w : Word α) (r : Word β) (j : ℕ) : m.request w r j ≤ j := by
  obtain ⟨_,a,_,b⟩ := m.request_spec w r j
  exact b.trans a

theorem request_step (w : Word α) (a : α) (r : Word β) (j : ℕ) :
    m.request (w ++ [a]) r j ≤ m.request w r j + m.speed := by
  obtain ⟨z,le,h,k⟩ := m.request_spec (w ++ [a]) r j
  have := m.le_request w le
  have := m.demand_step w a z
  omega

theorem request_clip (w : Word α) {r s : Word β} (pre : r <+: s) {j : ℕ} (lt : j < r.length) :
    m.request w r j = m.request w s j := by
  unfold request
  have same : ((m.past w).filter fun z => common r z ≤ j) =
      ((m.past w).filter fun z => common s z ≤ j) := by
    apply Finset.filter_congr
    intro z _
    rw [common_clip pre]
    omega
  rw [same]
  apply Finset.sup_congr rfl
  intro z hz
  have := (Finset.mem_filter.mp hz).2
  rw [common_clip pre,min_eq_right (this.trans lt.le)]

def outer : Point α β := fun w r => m.request w r r.length

theorem outer_step (w : Word α) (a : α) (r : Word β) :
    m.outer (w ++ [a]) r ≤ m.outer w r + m.speed := m.request_step ..

theorem outer_clip : Clips m.outer := by
  intro w r s pre
  have lower (v z : Word β) : min (m.demand w z) (common v z) ≤ m.outer w v :=
    m.le_request w (sides v z).1.length_le
  obtain ⟨x,_,a,b⟩ := m.request_spec w r r.length
  obtain ⟨y,_,c,d⟩ := m.request_spec w s s.length
  have := lower s x
  have h := lower r y
  rw [common_clip pre] at b h
  unfold outer at *
  omega

theorem outer_witness {w : Word α} {r : Word β} (h : r.length ≤ m.outer w r) :
    ∃ z, r <+: z ∧ r.length ≤ m.demand w z := by
  obtain ⟨z,_,a,b⟩ := m.request_spec w r r.length
  exact ⟨z,((sides r z).1.eq_of_length_le (h.trans b)) ▸ (sides r z).2,h.trans a⟩

theorem outer_le (w : Word α) (r : Word β) : m.outer w r ≤ w.length := by
  obtain ⟨z,_,a,_⟩ := m.request_spec w r r.length
  obtain ⟨v,hv,_,b⟩ := m.match_demand w z
  exact a.trans (b.trans (m.short w _ hv))

theorem inside_outer {w : Word α} {x z : Word β} (pre : x <+: z)
    (le : x.length ≤ m.demand w z) : x.length ≤ m.outer w x :=
  (le_min le (prefix_fork.mpr ⟨List.prefix_rfl,pre⟩).length_le).trans
    (m.le_request w (sides x z).1.length_le)

private def above (w : Word α) (r : Word β) (d : ℕ) :=
  (m.menu w).filter fun v => d ≤ common r v

/-- Projected menu depths, in descending order with multiplicities.
Missing ranks have depth zero. -/
def rank (i : ℕ) : Point α β := fun w r =>
  ((Finset.range (r.length+1)).filter fun d => i < (m.above w r d).card).sup id

private theorem le_rank {w : Word α} {r : Word β} {d i : ℕ} (pos : 0 < d) :
    d ≤ m.rank i w r ↔ i < (m.above w r d).card := by
  unfold rank
  rw [Finset.le_sup_iff pos]
  constructor
  · rintro ⟨e,mem,le⟩
    refine (Finset.mem_filter.mp mem).2.trans_le (Finset.card_le_card ?_)
    exact Finset.monotone_filter_right _ fun _ _ h => le.trans h
  intro h
  obtain ⟨v,hv⟩ := Finset.card_pos.mp ((Nat.zero_le i).trans_lt h)
  have bound := (Finset.mem_filter.mp hv).2.trans (sides r v).1.length_le
  exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le bound),h⟩,le_rfl⟩

theorem lt_rank {w : Word α} {r : Word β} {d i : ℕ} :
    d < m.rank i w r ↔ i < ((m.menu w).filter fun v => d+1 ≤ common r v).card :=
  m.le_rank (Nat.succ_pos d)

theorem rank_anti {i j : ℕ} (le : i ≤ j) (w : Word α) (r : Word β) :
    m.rank j w r ≤ m.rank i w r := by
  by_cases pos : 0 < m.rank j w r
  · exact (m.le_rank pos).mpr (le.trans_lt ((m.le_rank pos).mp le_rfl))
  omega

theorem rank_clip (i : ℕ) : Clips (m.rank i) := by
  intro w r s pre
  apply eq_of_forall_le_iff
  intro d
  by_cases pos : 0 < d
  · rw [le_min_iff,m.le_rank pos,m.le_rank pos]
    by_cases le : d ≤ r.length
    · have same : m.above w r d = m.above w s d := by
        apply Finset.filter_congr
        intro v _
        rw [common_clip pre,le_min_iff,and_iff_right le]
      rw [same,and_iff_right le]
    have empty : m.above w r d = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      exact fun v h => le ((Finset.mem_filter.mp h).2.trans (sides r v).1.length_le)
    simp [le,empty]
  omega

theorem rank_hits (w : Word α) (r : Word β) (j : ℕ) (pos : 0 < m.request w r j) :
    ∃ i < m.capacity, m.request w r j ≤ m.rank i w r ∧ m.rank i w r ≤ j := by
  obtain ⟨z,le,a,b⟩ := m.request_spec w r j
  obtain ⟨v,hv,pre,len⟩ := m.match_demand w z
  have high : m.request w r j ≤ common r v := by
    rw [common_right pre]
    exact le_min (a.trans len) b
  have low : common r v ≤ j := by rw [common_right pre];omega
  let i := (m.above w r (j+1)).card
  have lt : i < (m.above w r (m.request w r j)).card := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨v,Finset.mem_filter.mpr ⟨hv,high⟩,?_⟩
    · exact Finset.monotone_filter_right _ fun _ _ h => by omega
    exact fun h => (Nat.not_succ_le_self j) ((Finset.mem_filter.mp h).2.trans low)
  exact ⟨i,lt.trans_le ((Finset.card_filter_le ..).trans (m.size w)),(m.le_rank pos).mpr lt,
    le_of_not_gt fun gt => (Nat.lt_irrefl i) ((m.le_rank (Nat.succ_pos j)).mp gt)⟩

end Source
end CellularAutomata.Advice.Smoothing
