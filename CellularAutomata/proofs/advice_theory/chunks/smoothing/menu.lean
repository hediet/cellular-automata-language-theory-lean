import CellularAutomata.proofs.advice_theory.chunks.smoothing.budget

/-!
# One smoothed menu for all branches

Keep the leaves of each endpoint tree and the forks of the outer leaves.
The latter retain a path projection when another branch continues past it.
Every new entry needs just one old entry and a run of appends or pops.
-/

namespace CellularAutomata.Advice.Smoothing

open MenuLinks

variable {α β : Type}

def Edit (d : ℕ) (old new : Word β) :=
  (old <+: new ∧ new.length ≤ old.length+d) ∨ (new <+: old ∧ old.length ≤ new.length+d)

namespace Source

variable [DecidableEq β] (m : Source α β)

private def collect (w : Word α) (S : List (Meter α β)) :=
  S.foldr (fun X s => m.leaves X.point w ∪ s) ∅

private theorem mem_collect (w : Word α) (S : List (Meter α β)) (x : Word β) :
    x ∈ m.collect w S ↔ ∃ X ∈ S, x ∈ m.leaves X.point w := by
  induction S with
  | nil => simp [collect]
  | cons X S ih =>
    change x ∈ m.leaves X.point w ∪ m.collect w S ↔ _
    simp [ih]

private theorem collect_bound (w : Word α) (S : List (Meter α β)) :
    (m.collect w S).card ≤ S.length*m.capacity := by
  induction S with
  | nil => simp [collect]
  | cons X S ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (m.leaves_bound X.point w) ih)

def smooth (w : Word α) :=
  let s := m.leaves m.outer w
  m.collect w m.points ∪ (s ×ˢ s).image fun p => fork p.1 p.2

def width := m.points.length*m.capacity + m.capacity*m.capacity

theorem size_smooth (w : Word α) : (m.smooth w).card ≤ m.width := by
  refine (Finset.card_union_le ..).trans (Nat.add_le_add (m.collect_bound ..)
    (Finset.card_image_le.trans ?_))
  rw [Finset.card_product]
  exact Nat.mul_le_mul (m.leaves_bound ..) (m.leaves_bound ..)

variable {m} {w : Word α} {r s x z : Word β} {X : Meter α β}

theorem mem_smooth : x ∈ m.smooth w ↔
    (∃ X ∈ m.points, x ∈ m.leaves X.point w) ∨
    ∃ r ∈ m.leaves m.outer w, ∃ s ∈ m.leaves m.outer w, fork r s = x := by
  simp only [smooth,Finset.mem_union,mem_collect,Finset.mem_image,Prod.exists,
    Finset.mem_product]
  grind

theorem leaf_mem (h : X ∈ m.points) (hx : x ∈ m.leaves X.point w) : x ∈ m.smooth w :=
  mem_smooth.mpr (.inl ⟨_,h,hx⟩)

theorem fork_mem (hr : r ∈ m.leaves m.outer w) (hs : s ∈ m.leaves m.outer w) :
    fork r s ∈ m.smooth w :=
  mem_smooth.mpr (.inr ⟨_,hr,_,hs,rfl⟩)

theorem inside (hx : x ∈ m.smooth w) : x ∈ m.tree m.outer w := by
  rcases mem_smooth.mp hx with ⟨Y,h,mem⟩|⟨u,hu,v,_,rfl⟩
  · exact (m.points_layout.valid Y h).shape.sub (Finset.mem_filter.mp mem).1
  exact (m.outer_shape.along (sides u v).1).mpr ((sides u v).1.length_le.trans
    (m.outer_shape.mem.mp (Finset.mem_filter.mp hu).1))

theorem projection (h : X ∈ m.points) (hr : r ∈ m.leaves m.outer w) :
    r.take (X.point w r) ∈ m.smooth w := by
  have sh := (m.points_layout.valid X h).shape
  let v := r.take (X.point w r)
  have tip : v ∈ m.tree X.point w := sh.tip w r
  by_cases leaf : ∀ y ∈ m.tree X.point w, v <+: y → y.length ≤ v.length
  · exact leaf_mem h (Finset.mem_filter.mpr ⟨tip,leaf⟩)
  push Not at leaf
  obtain ⟨y,hy,pre,lt⟩ := leaf
  obtain ⟨u,hu,sub⟩ := m.extend_leaf (sh.sub hy)
  have len : v.length = X.point w r := List.length_take_of_le (sh.length_le ..)
  have eq : v = fork r u := by
    apply (prefix_fork.mpr ⟨List.take_prefix ..,pre.trans sub⟩).eq_of_length_le
    obtain ⟨a,b⟩ := sides r u
    rcases List.prefix_or_prefix_of_prefix b sub with le|le
    · have mem := (sh.along le).mpr (le.length_le.trans (sh.mem.mp hy))
      exact ((sh.along a).mp mem).trans_eq len.symm
    exact (lt.not_ge (((sh.along (le.trans a)).mp hy).trans_eq len.symm)).elim
  exact mem_smooth.mpr (.inr ⟨r,hr,u,hu,eq.symm⟩)

variable (m)

theorem cover (w : Word α) (z : Word β) :
    ∃ x ∈ m.smooth w, x <+: z ∧ m.demand w z ≤ x.length := by
  obtain ⟨_,_,pre,len⟩ := m.match_demand w z
  let u := z.take (m.demand w z)
  have eq : u.length = m.demand w z := List.length_take_of_le (len.trans pre.length_le)
  have mem : u ∈ m.tree m.outer w :=
    m.outer_shape.mem.mpr (m.inside_outer (List.take_prefix ..) eq.le)
  obtain ⟨v,hv,sub⟩ := m.extend_leaf mem
  have lower : m.demand w z ≤ common v z :=
    eq.ge.trans (prefix_fork.mpr ⟨sub,List.take_prefix ..⟩).length_le
  obtain ⟨Y,hY,lo,hi⟩ := m.hit w v (common v z)
  have sh := (m.points_layout.valid Y hY).shape
  have size := List.length_take_of_le (sh.length_le w v)
  refine ⟨_,projection hY hv,(List.prefix_of_prefix_length_le (List.take_prefix ..)
    (sides v z).1 (size.le.trans hi)).trans (sides v z).2,?_⟩
  exact (le_min le_rfl lower).trans
    ((m.le_request w (le_refl (common v z))).trans (lo.trans_eq size.symm))

theorem empty (w : Word α) : [] ∈ m.smooth w := by
  obtain ⟨x,hx,pre,_⟩ := m.cover w []
  exact pre.eq_of_length_le (Nat.zero_le _) ▸ hx

theorem short_smooth (w : Word α) (x : Word β) (hx : x ∈ m.smooth w) :
    x.length ≤ w.length := (m.outer_shape.mem.mp (inside hx)).trans (m.outer_le ..)

variable {m} {a : α}

private theorem support (hx : x ∈ m.tree m.outer (w ++ [a])) :
    ∃ y ∈ m.smooth w, (x <+: y ∨ y <+: x) ∧ x.length ≤ y.length + m.speed := by
  obtain ⟨v,pre,d⟩ := m.outer_witness (m.outer_shape.mem.mp hx)
  obtain ⟨y,mem,sub,len⟩ := m.cover w v
  exact ⟨y,mem,List.prefix_or_prefix_of_prefix pre sub,
    d.trans ((m.demand_step ..).trans (Nat.add_le_add_right len _))⟩

private theorem leaf_edit (h : X ∈ m.points) (hx : x ∈ m.leaves X.point (w ++ [a])) :
    ∃ y ∈ m.smooth w, Edit (m.clock (w ++ [a]) - m.clock w) y x := by
  obtain ⟨today,stop⟩ := Finset.mem_filter.mp hx
  have sh := (m.points_layout.valid X h).shape
  have cost := m.clock_step w a
  have paid := cost.2 X h
  unfold changes at paid
  by_cases old : x ∈ m.tree m.outer w
  · by_cases saved : x ∈ m.tree X.point w
    · obtain ⟨y,hy,pre⟩ := m.extend_leaf saved
      have len := sh.distance (Finset.mem_filter.mp hy).1 (s := m.tree X.point (w ++ [a]))
        (d := x.length) fun z hz sub =>
          (List.prefix_or_prefix_of_prefix sub pre).elim (·.length_le) (stop z hz)
      exact ⟨y,leaf_mem h hy,.inr ⟨pre,by omega⟩⟩
    obtain ⟨v,hv,pre⟩ := m.extend_leaf old
    have short := lt_of_not_ge (mt (sh.along pre).mpr saved)
    have len := sh.distance today (s := m.tree X.point w) (d := X.point w v)
      fun _ mem sub => (sh.along (sub.trans pre)).mp mem
    have size := List.length_take_of_le (sh.length_le w v)
    exact ⟨_,projection h hv,.inl ⟨List.prefix_of_prefix_length_le (List.take_prefix ..)
      pre (size.le.trans short.le),by omega⟩⟩
  obtain ⟨y,hy,cmp,len⟩ := support (sh.sub today)
  rcases cmp with pre|pre
  · exact (old ((m.outer_shape.along pre).mpr
      (pre.length_le.trans (m.outer_shape.mem.mp (inside hy))))).elim
  exact ⟨y,hy,.inl ⟨pre,by have := cost.1;omega⟩⟩

/-- Either we already have an affordable prefix of the fork, or the old
outer tree continues strictly past it in this particular direction. -/
private theorem arm (hx : x <+: r) (hr : r ∈ m.leaves m.outer (w ++ [a]))
    (lt : x.length < r.length) :
    (∃ y ∈ m.smooth w, y <+: x ∧ x.length ≤ y.length+m.speed) ∨
    ∃ u ∈ m.leaves m.outer w, x.length < common r u := by
  obtain ⟨y,hy,cmp,len⟩ := support (Finset.mem_filter.mp hr).1
  obtain ⟨u,hu,pre⟩ := m.extend_leaf (inside hy)
  rcases cmp with le|le
  · exact .inr ⟨_,hu,lt.trans_le (prefix_fork.mpr ⟨List.prefix_rfl,le.trans pre⟩).length_le⟩
  by_cases short : y.length ≤ x.length
  · exact .inl ⟨_,hy,List.prefix_of_prefix_length_le le hx short,lt.le.trans len⟩
  exact .inr ⟨_,hu,(not_le.mp short).trans_le (prefix_fork.mpr ⟨le,pre⟩).length_le⟩

private theorem fork_unchanged {u v : Word β}
    (left : common r s < common r u) (right : common r s < common s v) :
    fork u v = fork r s := by
  have same (a b c : Word β) (lt : common a b < common a c) : common c b = common a b := by
    have h := common_clip (sides a c).1 b
    rw [common_clip (sides a c).2 b] at h
    change min (common a c) (common c b) = min (common a c) (common a b) at h
    omega
  have eq : common u v = common r s := by
    have h := same r s u left
    have g : common s u < common s v := by
      rw [show common s u = common u s by simp only [common,fork_comm s u],h]
      exact right
    rw [show common u v = common v u by simp only [common,fork_comm u v],same s u v g,
      show common s u = common u s by simp only [common,fork_comm s u],h]
  have le : fork r s <+: u :=
    (List.prefix_of_prefix_length_le (sides r s).1 (sides r u).1 left.le).trans (sides r u).2
  have ge : fork r s <+: v :=
    (List.prefix_of_prefix_length_le (sides r s).2 (sides s v).1 right.le).trans (sides s v).2
  exact ((prefix_fork.mpr ⟨le,ge⟩).eq_of_length_le eq.le).symm

theorem edit (hx : x ∈ m.smooth (w ++ [a])) :
    ∃ y ∈ m.smooth w, Edit (m.clock (w ++ [a]) - m.clock w) y x := by
  rcases mem_smooth.mp hx with ⟨Y,h,mem⟩|⟨u,hu,v,hv,rfl⟩
  · exact leaf_edit h mem
  obtain ⟨l,r⟩ := sides u v
  by_cases left : u.length ≤ (fork u v).length
  · rw [l.eq_of_length_le left]
    exact leaf_edit m.points_layout.upper hu
  by_cases right : v.length ≤ (fork u v).length
  · rw [r.eq_of_length_le right]
    exact leaf_edit m.points_layout.upper hv
  have := (m.clock_step w a).1
  rcases arm l hu (not_le.mp left) with ⟨y,h,pre,len⟩|⟨p,hp,one⟩
  · exact ⟨y,h,.inl ⟨pre,by omega⟩⟩
  rcases arm r hv (not_le.mp right) with ⟨y,h,pre,len⟩|⟨q,hq,two⟩
  · exact ⟨y,h,.inl ⟨pre,by omega⟩⟩
  exact ⟨_,fork_unchanged one two ▸ fork_mem hp hq,.inl ⟨List.prefix_rfl,by omega⟩⟩

end Source

def Predicts (A : Advice α β) (c : ℕ) (M : Word α → Finset (Word β)) :=
  ∀ p s, ∃ x ∈ M p, x <+: A (p ++ s) ∧ p.length - c*s.length ≤ x.length

variable [DecidableEq β] {A : Advice α β} {c K : ℕ} {M : Word α → Finset (Word β)}

/-- The input need not contain the root and may give guesses longer
than the cut, as in `HasPrefixMenu`. -/
def normalize (c : ℕ) (size : ∀ w, (M w).card ≤ K) : Source α β where
  menu w := insert [] ((M w).image (List.take w.length))
  capacity := K+1
  speed := c+1
  size w := (Finset.card_insert_le ..).trans (Nat.succ_le_succ (Finset.card_image_le.trans (size w)))
  short w x hx := by
    rcases Finset.mem_insert.mp hx with rfl|mem
    · exact Nat.zero_le _
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp mem
    exact List.length_take_le ..
  root _ := Finset.mem_insert_self ..

theorem Predicts.normalized (h : Predicts A c M) (size : ∀ w, (M w).card ≤ K) :
    Predicts A c (normalize c size).menu := by
  intro p s
  obtain ⟨x,hx,pre,len⟩ := h p s
  exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx),
    (List.take_prefix ..).trans pre,by rw [List.length_take];omega⟩

namespace Source

variable {m : Source α β}

theorem required (speed : m.speed = c+1) (predict : Predicts A c m.menu) (p s : Word α) :
    p.length - c*s.length ≤ m.demand p (A (p ++ s)) := by
  apply m.le_demand.mpr
  intro i hi
  obtain ⟨x,hx,pre,len⟩ := predict (p.take i) (p.drop i ++ s)
  rw [← List.append_assoc,List.take_append_drop] at pre
  have hit : x.length ≤ m.best (p.take i) (A (p ++ s)) :=
    Finset.le_sup (f := List.length) (Finset.mem_filter.mpr ⟨hx,pre⟩)
  rw [List.length_take_of_le hi,List.length_append,List.length_drop,Nat.mul_add] at len
  rw [speed,Nat.succ_mul]
  omega

theorem preserves (speed : m.speed = c+1) (predict : Predicts A c m.menu) :
    Predicts A c m.smooth := by
  intro p s
  obtain ⟨x,hx,pre,len⟩ := m.cover p (A (p ++ s))
  exact ⟨x,hx,pre,(required speed predict p s).trans len⟩

theorem exact_answer (speed : m.speed = c+1) (predict : Predicts A c m.menu) (w : Word α) :
    A w ∈ m.smooth w := by
  obtain ⟨x,hx,pre,len⟩ := preserves speed predict w []
  rw [List.append_nil] at pre
  rwa [← pre.eq_of_length_le (by simpa using len)]

end Source

/-- The same slope, with a directly indexed cumulative clock. All new
words share its one-step allowance, so paying it once per slot still
costs at most `width * rate * n` letters on a word of length `n`. -/
theorem smoothing (size : ∀ w, (M w).card ≤ K) (predict : Predicts A c M) :
    let m := normalize c size
    Predicts A c m.smooth ∧
    (∀ w, A w ∈ m.smooth w ∧ (m.smooth w).card ≤ m.width ∧ m.clock w ≤ m.rate*w.length) ∧
    ∀ w a, m.clock w ≤ m.clock (w ++ [a]) ∧
      ∀ x ∈ m.smooth (w ++ [a]), ∃ y ∈ m.smooth w, Edit (m.clock (w ++ [a])-m.clock w) y x := by
  intro m
  have h : Predicts A c m.menu := predict.normalized size
  have speed : m.speed = c+1 := rfl
  exact ⟨Source.preserves speed h,
    fun w => ⟨Source.exact_answer speed h w,m.size_smooth w,m.clock_bound w⟩,
    fun w a => ⟨(Nat.le_add_right ..).trans (m.clock_step w a).1,fun _ hx => Source.edit hx⟩⟩

end CellularAutomata.Advice.Smoothing
