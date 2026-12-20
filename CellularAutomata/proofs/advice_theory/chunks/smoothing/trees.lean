import CellularAutomata.proofs.advice_theory.chunks.smoothing.split

/-!
# From pathwise movement to the edit cost of a tree

A clipped point gives one prefix-closed subtree of the outer tree. Count a
new vertex just once, even when several reference paths go through it.
-/

namespace CellularAutomata.Advice.Smoothing.Source

open UniformLocal (trie mem_trie)

variable {α β : Type} [DecidableEq β] (m : Source α β)

structure Shape (X : Point α β) : Prop where
  clip : Clips X
  bound : ∀ w r, X w r ≤ m.outer w r

theorem outer_shape : m.Shape m.outer := ⟨m.outer_clip,fun _ _ => le_rfl⟩

theorem zero_shape : m.Shape (fun _ _ => 0) :=
  ⟨fun _ _ _ _ => (min_eq_right (Nat.zero_le _)).symm,fun _ _ => Nat.zero_le _⟩

def tree (X : Point α β) (w : Word α) :=
  (trie (m.menu w)).filter fun x => x.length ≤ X w x

def leaves (X : Point α β) (w : Word α) :=
  (m.tree X w).filter fun x => ∀ y ∈ m.tree X w, x <+: y → y.length ≤ x.length

def weight (X : Point α β) (w : Word α) := (m.tree X w).card - 1

def changes (X : Point α β) (w : Word α) (a : α) :=
  (m.tree X (w ++ [a]) \ m.tree X w).card + (m.tree X w \ m.tree X (w ++ [a])).card

theorem root_mem (X : Point α β) (w : Word α) : [] ∈ m.tree X w :=
  Finset.mem_filter.mpr ⟨mem_trie.mpr ⟨_,m.root w,List.prefix_rfl⟩,Nat.zero_le _⟩

theorem path {X : Point α β} {w : Word α} {x : Word β} (h : x ∈ m.tree X w) :
    ∃ v ∈ m.menu w, x <+: v := mem_trie.mp (Finset.mem_filter.mp h).1

theorem extend_leaf {X : Point α β} {w : Word α} {x : Word β} (h : x ∈ m.tree X w) :
    ∃ v ∈ m.leaves X w, x <+: v := by
  obtain ⟨v,hv,top⟩ := ((m.tree X w).filter (x <+: ·)).exists_max_image List.length
    ⟨x,Finset.mem_filter.mpr ⟨h,List.prefix_rfl⟩⟩
  obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hv
  exact ⟨v,Finset.mem_filter.mpr ⟨mem,fun y hy pre =>
    top y (Finset.mem_filter.mpr ⟨hy,sub.trans pre⟩)⟩,sub⟩

theorem leaves_bound (X : Point α β) (w : Word α) :
    (m.leaves X w).card ≤ m.capacity := by
  choose f mem pre using fun x : ↥(m.leaves X w) => m.path (Finset.mem_filter.mp x.property).1
  have maximal (x y : ↥(m.leaves X w)) (le : x.val <+: y.val) : x = y :=
    Subtype.ext (le.eq_of_length_le ((Finset.mem_filter.mp x.property).2 _
      (Finset.mem_filter.mp y.property).1 le))
  have inj : Function.Injective f := by
    intro x y eq
    rcases List.prefix_or_prefix_of_prefix (pre x) (eq.symm ▸ pre y : y.val <+: f x) with h|h
    · exact maximal _ _ h
    exact (maximal _ _ h).symm
  have card := Fintype.card_le_of_injective (fun x => (⟨f x,mem x⟩ : ↥(m.menu w)))
    (fun _ _ eq => inj (congrArg Subtype.val eq))
  exact le_trans (by simpa using card) (m.size w)

theorem weight_bound (X : Point α β) (w : Word α) :
    m.weight X w ≤ m.capacity*w.length := by
  let slots := m.menu w ×ˢ Finset.range w.length
  have sub : m.tree X w ⊆ insert [] (slots.image fun p => p.1.take (p.2+1)) := by
    intro x hx
    obtain ⟨v,hv,pre⟩ := m.path hx
    by_cases e : x = []
    · exact Finset.mem_insert.mpr (.inl e)
    have pos := List.length_pos_of_ne_nil e
    have len := pre.length_le.trans (m.short w _ hv)
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(v,x.length-1),
      Finset.mem_product.mpr ⟨hv,Finset.mem_range.mpr (by omega)⟩,?_⟩)
    simpa only [Nat.sub_add_cancel pos] using (List.prefix_iff_eq_take.mp pre).symm
  have cap : slots.card ≤ m.capacity*w.length := by
    rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ (m.size w)
  have := (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans cap)))
  unfold weight
  omega

theorem balance (X : Point α β) (w : Word α) (a : α) :
    m.weight X (w ++ [a]) + (m.tree X w \ m.tree X (w ++ [a])).card =
      m.weight X w + (m.tree X (w ++ [a]) \ m.tree X w).card := by
  have h := Finset.card_sdiff_add_card (m.tree X w) (m.tree X (w ++ [a]))
  rw [Finset.union_comm,← Finset.card_sdiff_add_card] at h
  have pos (v) := Finset.card_pos.mpr ⟨[],m.root_mem X v⟩
  have := pos w
  have := pos (w ++ [a])
  unfold weight
  omega

variable {m} {X Y : Point α β} {w : Word α} {x y : Word β}

theorem Shape.mem (h : m.Shape X) : x ∈ m.tree X w ↔ x.length ≤ X w x := by
  refine ⟨fun hx => (Finset.mem_filter.mp hx).2,fun le => Finset.mem_filter.mpr ⟨?_,le⟩⟩
  obtain ⟨z,pre,need⟩ := m.outer_witness (le.trans (h.bound w x))
  obtain ⟨v,hv,sub,len⟩ := m.match_demand w z
  exact mem_trie.mpr ⟨v,hv,List.prefix_of_prefix_length_le pre sub (need.trans len)⟩

theorem Shape.along (h : m.Shape X) (pre : x <+: y) :
    x ∈ m.tree X w ↔ x.length ≤ X w y := by
  rw [h.mem,h.clip w pre,le_min_iff,and_iff_right le_rfl]

theorem Shape.sub (h : m.Shape X) : m.tree X w ⊆ m.tree m.outer w :=
  fun x hx => m.outer_shape.mem.mpr ((h.mem.mp hx).trans (h.bound w x))

theorem Shape.length_le (h : m.Shape X) (w : Word α) (r : Word β) : X w r ≤ r.length :=
  (h.bound w r).trans (m.request_le ..)

theorem Shape.tip (h : m.Shape X) (w : Word α) (r : Word β) :
    r.take (X w r) ∈ m.tree X w :=
  (h.along (List.take_prefix ..)).mpr (List.length_take_le ..)

/-- Every new vertex either joined the lower tree or lies within `speed`
letters of the old projection on some current menu path. -/
theorem Shape.additions (hx : m.Shape X) (hy : m.Shape Y) (w : Word α) (a : α)
    (sub : ∀ r, Y w r ≤ X w r)
    (rise : ∀ r, X (w ++ [a]) r ≤ max (Y (w ++ [a]) r) (X w r + m.speed)) :
    (m.tree X (w ++ [a]) \ m.tree X w).card ≤ m.changes Y w a + m.capacity*m.speed := by
  let slots := m.menu (w ++ [a]) ×ˢ Finset.range m.speed
  let cut := fun p : Word β × ℕ => p.1.take (X w p.1 + p.2 + 1)
  have cover : m.tree X (w ++ [a]) \ m.tree X w ⊆
      (m.tree Y (w ++ [a]) \ m.tree Y w) ∪ slots.image cut := by
    intro z hz
    obtain ⟨now,old⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨v,hv,pre⟩ := m.path now
    have lo := lt_of_not_ge (mt (hx.along pre).mpr old)
    have hi := ((hx.along pre).mp now).trans (rise v)
    rw [Finset.mem_union]
    by_cases low : z.length ≤ Y (w ++ [a]) v
    · exact .inl (Finset.mem_sdiff.mpr ⟨(hy.along pre).mpr low,fun h =>
        lo.not_ge (((hy.along pre).mp h).trans (sub v))⟩)
    refine .inr (Finset.mem_image.mpr ⟨(v,z.length-X w v-1),
      Finset.mem_product.mpr ⟨hv,Finset.mem_range.mpr (by omega)⟩,?_⟩)
    dsimp only [cut]
    rw [show X w v+(z.length-X w v-1)+1 = z.length by omega]
    exact (List.prefix_iff_eq_take.mp pre).symm
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (Nat.le_add_right ..) (Finset.card_image_le.trans ?_)))
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ (m.size _)

theorem Shape.deletions (hx : m.Shape X) (hy : m.Shape Y) (w : Word α) (a : α)
    (sub : ∀ r, X w r ≤ Y w r)
    (keep : ∀ r, min (Y (w ++ [a]) r) (X w r) ≤ X (w ++ [a]) r) :
    (m.tree X w \ m.tree X (w ++ [a])).card ≤ m.changes Y w a := by
  refine le_trans (Finset.card_le_card ?_) (Nat.le_add_left (m.tree Y w \ m.tree Y (w ++ [a])).card _)
  intro z hz
  obtain ⟨old,now⟩ := Finset.mem_sdiff.mp hz
  have le := hx.mem.mp old
  exact Finset.mem_sdiff.mpr ⟨hy.mem.mpr (le.trans (sub z)),fun h =>
    now (hx.mem.mpr ((le_min (hy.mem.mp h) le).trans (keep z)))⟩

/-- Charge an entire suffix of a path to the set difference. -/
theorem Shape.distance (h : m.Shape X) (mem : x ∈ m.tree X w) {s : Finset (Word β)} {d : ℕ}
    (stop : ∀ y ∈ s, y <+: x → y.length ≤ d) :
    x.length ≤ d + (m.tree X w \ s).card := by
  have bound : (Finset.Ioc d x.length).card ≤ (m.tree X w \ s).card := by
    apply Finset.card_le_card_of_injOn (fun i => x.take i)
    · intro i hi
      obtain ⟨lt,le⟩ := Finset.mem_Ioc.mp hi
      exact Finset.mem_sdiff.mpr ⟨(h.along (List.take_prefix ..)).mpr
        ((List.length_take_le ..).trans (le.trans (h.mem.mp mem))),fun m =>
          lt.not_ge (by simpa only [List.length_take_of_le le] using stop _ m (List.take_prefix ..))⟩
    intro i hi j hj same
    simpa only [List.length_take_of_le (Finset.mem_Ioc.mp hi).2,
      List.length_take_of_le (Finset.mem_Ioc.mp hj).2] using congrArg List.length same
  rw [Nat.card_Ioc] at bound
  omega

end CellularAutomata.Advice.Smoothing.Source
