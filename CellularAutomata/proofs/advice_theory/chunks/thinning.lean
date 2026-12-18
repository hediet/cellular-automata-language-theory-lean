import CellularAutomata.proofs.advice_theory.chunks.linked

/-!
# Thinning a finite tree of predictions

In a tree closed under common prefixes, count only the ancestors that
are present. Retain the root and one sparse residue class of these ranks.
Between two retained levels there are boundedly many descendants of
each retained node, even if edges skip arbitrarily many letters.
-/

namespace CellularAutomata.Advice.MenuLinks.Tree

variable {β : Type} [DecidableEq β] {s t : Finset (Word β)} {x y : Word β}

def Closed (s : Finset (Word β)) :=
  ∀ x ∈ s, ∀ y ∈ s, fork x y ∈ s

omit [DecidableEq β] in
private theorem shorter (hx : x <+: y) {z : Word β} (hz : z <+: y)
    (le : x.length ≤ z.length) : x <+: z := by
  rcases List.prefix_or_prefix_of_prefix hx hz with h|h
  · exact h
  · rw [h.eq_of_length_le le]

private theorem fork_right (h : y <+: x) : fork x y = y :=
  (sides x y).2.eq_of_length_le (prefix_fork.mpr ⟨h,List.prefix_rfl⟩).length_le

private theorem adjoin (cl : Closed t) (x : Word β) (live : t.Nonempty) :
    ∃ y ∈ t, Closed (insert x (insert (fork x y) t)) := by
  obtain ⟨y,hy,hi⟩ := t.exists_max_image (fun v => (fork x v).length) live
  let z := fork x y
  let r := insert x (insert z t)
  have sub : t ⊆ r := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hz : z ∈ r := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have old (v) (hv : v ∈ t) : fork x v ∈ r := by
    have pre : fork x v <+: y :=
      (shorter (sides x v).1 (sides x y).1 (hi v hv)).trans (sides x y).2
    rcases fork_split y x v with eq|eq
    · rw [← fork_right pre,eq,fork_comm];exact hz
    · rw [← fork_right pre,eq];exact sub (cl y hy v hv)
  have both (v) (hv : v ∈ t) (w) (hw : w ∈ r) : fork w v ∈ r := by
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact old v hv
    rcases Finset.mem_insert.mp h with rfl|h
    · rw [fork_comm]
      rcases fork_split v x y with eq|eq
      · rw [eq,fork_comm];exact old v hv
      · rw [eq];exact sub (cl v hv y hy)
    exact sub (cl w h v hv)
  refine ⟨y,hy,show Closed r from fun a ha b hb => ?_⟩
  by_cases ha' : a ∈ t
  · rw [fork_comm];exact both a ha' b hb
  by_cases hb' : b ∈ t
  · exact both b hb' a ha
  have pair (v) (hv : v ∈ r) (no : v ∉ t) : v = x ∨ v = z := by
    simpa [r,no] using hv
  rcases pair a ha ha' with h|h <;> rcases pair b hb hb' with k|k <;> rw [h,k]
  · rw [fork_right List.prefix_rfl];exact Finset.mem_insert_self ..
  · rw [fork_right (sides x y).1];exact hz
  · rw [fork_comm,fork_right (sides x y).1];exact hz
  · rw [fork_right List.prefix_rfl];exact hz

/-- Closing a subset inside the tree costs at most one new fork per vertex. -/
theorem close (cl : Closed s) (sub : t ⊆ s) :
    ∃ r, t ⊆ r ∧ r ⊆ s ∧ Closed r ∧ r.card ≤ 2*t.card := by
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Closed]⟩
  | @insert x t out ih =>
    rw [Finset.card_insert_of_notMem out]
    obtain ⟨hx,ht⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨r,incl,bound,closed,small⟩ := ih ht
    by_cases live : r.Nonempty
    · obtain ⟨y,hy,ok⟩ := adjoin closed x live
      refine ⟨_,Finset.insert_subset (Finset.mem_insert_self ..)
        (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (incl h))),
        Finset.insert_subset hx (Finset.insert_subset (cl x hx y (bound hy)) bound),ok,?_⟩
      have := Finset.card_insert_le x (insert (fork x y) r)
      have := Finset.card_insert_le (fork x y) r
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp live] at incl
    rw [Finset.subset_empty.mp incl]
    refine ⟨{x},by simp,by simpa,?_,by simp⟩
    simp [Closed,fork_right List.prefix_rfl]

private def ancestors (s : Finset (Word β)) (x : Word β) := s.filter (· <+: x)

private def level (s : Finset (Word β)) (x : Word β) := (ancestors s x).card

private theorem mono (s : Finset (Word β)) (pre : x <+: y) :
    ancestors s x ⊆ ancestors s y := by
  intro v hv
  obtain ⟨h,p⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨h,p.trans pre⟩

private theorem higher (hy : y ∈ s) (pre : x <+: y) (ne : x ≠ y) :
    level s x < level s y := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (mono s pre)).mpr
    ⟨y,Finset.mem_filter.mpr ⟨hy,List.prefix_rfl⟩,?_⟩
  exact fun h => ne (pre.eq_of_length_le (Finset.mem_filter.mp h).2.length_le)

private theorem at_level (hy : y ∈ s) {n : ℕ} (pos : 0 < n) (le : n ≤ level s y) :
    ∃ v ∈ s, v <+: y ∧ level s v = n := by
  let a := (ancestors s y).filter fun x => n ≤ level s x
  obtain ⟨x,hx,lo⟩ := a.exists_min_image (level s)
    ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy,List.prefix_rfl⟩,le⟩⟩
  obtain ⟨mem,ge⟩ := Finset.mem_filter.mp hx
  obtain ⟨inS,pre⟩ := Finset.mem_filter.mp mem
  refine ⟨x,inS,pre,le_antisymm (le_of_not_gt fun lt => ?_) ge⟩
  let p := (ancestors s x).erase x
  have size : n ≤ p.card := by
    rw [show p = (ancestors s x).erase x from rfl,
      Finset.card_erase_of_mem (show x ∈ ancestors s x from
        Finset.mem_filter.mpr ⟨inS,List.prefix_rfl⟩)]
    exact Nat.le_sub_one_of_lt lt
  obtain ⟨v,hv,long⟩ := p.exists_max_image List.length (Finset.card_pos.mp (pos.trans_le size))
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
  have sub : p ⊆ ancestors s v := by
    intro w hw
    obtain ⟨h,pre⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
    exact Finset.mem_filter.mpr ⟨h,shorter pre (Finset.mem_filter.mp mem).2 (long w hw)⟩
  exact (higher inS (Finset.mem_filter.mp mem).2 ne).not_ge (lo v
    (Finset.mem_filter.mpr ⟨mono s pre mem,size.trans (Finset.card_le_card sub)⟩))

private def below (s : Finset (Word β)) (m : ℕ) (x : Word β) :=
  s.filter fun y => x <+: y ∧ level s y < level s x + m

private theorem first (cl : Closed s) (w : Word β) (live : ∃ v ∈ s, w <+: v) :
    ∃ x ∈ s, w <+: x ∧ ∀ y ∈ s, w <+: y → x <+: y := by
  obtain ⟨v,hv,p⟩ := live
  obtain ⟨x,hx,lo⟩ := (s.filter (w <+: ·)).exists_min_image List.length
    ⟨v,Finset.mem_filter.mpr ⟨hv,p⟩⟩
  obtain ⟨h,pre⟩ := Finset.mem_filter.mp hx
  refine ⟨x,h,pre,fun y hy py => ?_⟩
  have eq := (sides x y).1.eq_of_length_le (lo _
    (Finset.mem_filter.mpr ⟨cl x h y hy,prefix_fork.mpr ⟨pre,py⟩⟩))
  exact eq ▸ (sides x y).2

def width (β : Type) [Fintype β] : ℕ → ℕ
  | 0 => 0
  | m+1 => Fintype.card β * width β m + 1

variable [Fintype β]

private theorem below_card (cl : Closed s) (m : ℕ) (x : Word β) :
    (below s m x).card ≤ width β m := by
  induction m generalizing x with
  | zero =>
    have empty : below s 0 x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨_,pre,lt⟩ := Finset.mem_filter.mp hv
      exact lt.not_ge (Finset.card_le_card (mono s pre))
    simp [empty,width]
  | succ m ih =>
    choose! child mem pre least using fun b : β => first cl (x ++ [b])
    let part := fun b => below s m (child b)
    have sub : below s (m+1) x ⊆ insert x (Finset.univ.biUnion part) := by
      intro v hv
      obtain ⟨h,⟨t,rfl⟩,lt⟩ := Finset.mem_filter.mp hv
      cases t with
      | nil => simp
      | cons b t =>
        have p : x ++ [b] <+: x ++ b :: t := ⟨t,by simp⟩
        have live := show ∃ v ∈ s, x ++ [b] <+: v from ⟨_,h,p⟩
        have q := pre b live
        have rank := higher (mem b live) ((List.prefix_append ..).trans q)
          (fun eq => by have := q.length_le;simp [← eq] at this)
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨b,Finset.mem_univ _,Finset.mem_filter.mpr ⟨h,least b live _ h p,by omega⟩⟩)
    refine (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans ?_)
    rw [width,← Finset.card_univ]
    exact Nat.succ_le_succ (Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => ih _)

private theorem next_rank {m i : ℕ} (a : ℕ) (hi : i < m) :
    ∃ n, a < n ∧ n ≤ a+m ∧ n % m = i := by
  have lt := Nat.mod_lt a (show 0 < m by omega)
  have shift (d) : (a+d) % m = (a%m+d) % m :=
    (show a ≡ a%m [MOD m] from (Nat.mod_mod a m).symm).add_right d
  by_cases h : a%m < i
  · exact ⟨a+(i-a%m),by omega,by omega,by rw [shift,Nat.add_sub_of_le h.le,Nat.mod_eq_of_lt hi]⟩
  exact ⟨a+(m+i-a%m),by omega,by omega,by
    rw [shift,Nat.add_sub_of_le (by omega),Nat.add_mod_left,Nat.mod_eq_of_lt hi]⟩

/-- Store a sparse grid unconditionally. Below the last grid point on
any branch, one bounded set suffices to store the rest of that branch. -/
theorem grid (cl : Closed s) (root : [] ∈ s) {m h : ℕ} (pos : 0 < m) (size : s.card ≤ m*h) :
    ∃ (g : Finset (Word β)) (near : Word β → Finset (Word β)),
      [] ∈ g ∧ g ⊆ s ∧ g.card ≤ h+1 ∧ (∀ x, near x ⊆ s) ∧
      (∀ x, (near x).card ≤ width β m) ∧
      ∀ x ∈ g, ∀ y ∈ s, x <+: y → (∀ z ∈ g, z <+: y → z.length ≤ x.length) → y ∈ near x := by
  let f := fun x => level s x % m
  have maps : Set.MapsTo f s (Finset.range m) :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ pos)
  have sum : ∑ i ∈ Finset.range m, (s.filter (fun x => f x = i)).card ≤
      ∑ _i ∈ Finset.range m, h := by
    rw [← Finset.card_eq_sum_card_fiberwise maps,Finset.sum_const,Finset.card_range,smul_eq_mul]
    exact size
  obtain ⟨i,hi,small⟩ := Finset.exists_le_of_sum_le
    (show (Finset.range m).Nonempty from ⟨0,Finset.mem_range.mpr pos⟩) sum
  let g := s.filter fun x => f x = i
  refine ⟨insert [] g,below s m,Finset.mem_insert_self ..,
    Finset.insert_subset root (Finset.filter_subset ..),
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ small),
    fun _ => Finset.filter_subset ..,below_card cl m,?_⟩
  intro x _ y hy pre top
  refine Finset.mem_filter.mpr ⟨hy,pre,lt_of_not_ge fun long => ?_⟩
  obtain ⟨n,lt,le,res⟩ := next_rank (level s x) (Finset.mem_range.mp hi)
  obtain ⟨v,hv,p,e⟩ := at_level hy (by omega : 0 < n) (le.trans long)
  have len := top v (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv,by
    unfold f;rw [e,res]⟩)) p
  exact lt.not_ge (e ▸ (show level s v ≤ level s x from
    Finset.card_le_card (mono s (shorter p pre len))))

end CellularAutomata.Advice.MenuLinks.Tree
