import Mathlib.Data.Set.Finite.List
import CellularAutomata.proofs.advice_theory.chunks.menu

/-!
# Linking independent prefix menus

At a new prefix, call a word reachable if an old entry can grow to it in
one step. Keep the entries closed under longest common prefixes, so that
reachability is closed under them too. For each prediction in the new
independent menu we need only two reachable words: its longest reachable
prefix and its shortest reachable extension. Pairwise common prefixes of
these choices restore the invariant for the next step.

No test for choosing the links is assumed or produced.
-/

namespace CellularAutomata.Advice

variable {α β I : Type} {A : Advice α β} {K c : ℕ}

def LinkedMenu (A : Advice α β) (c : ℕ) (u : Word α → I → Word β) : Prop :=
  (∀ i, u [] i = []) ∧ (∀ w, ∃ i, u w i = A w) ∧
  ∀ p a i, ∃ j z, z.length ≤ c+1 ∧ u (p ++ [a]) i = u p j ++ z

theorem LinkedMenu.cover {u : Word α → I → Word β}
    (h : A.LinkedMenu c u) (p s : Word α) :
    ∃ j, u p j <+: A (p ++ s) ∧ p.length - c*s.length ≤ (u p j).length := by
  have walk (t : Word α) (i : I) : ∃ j, u p j <+: u (p ++ t) i ∧
      (u (p ++ t) i).length ≤ (u p j).length + (c+1)*t.length := by
    induction t using List.reverseRecOn generalizing i with
    | nil => exact ⟨i,by simp,by simp⟩
    | append_singleton t a ih =>
      obtain ⟨k,z,small,link⟩ := h.2.2 (p ++ t) a i
      obtain ⟨j,pre,len⟩ := ih k
      rw [← List.append_assoc,link]
      refine ⟨j,pre.trans (List.prefix_append ..),?_⟩
      rw [List.length_append,List.length_append,List.length_singleton,Nat.mul_succ]
      omega
  obtain ⟨i,eq⟩ := h.2.1 (p ++ s)
  obtain ⟨j,pre,len⟩ := walk s i
  rw [eq] at pre len
  rw [advice_len,List.length_append,Nat.succ_mul] at len
  exact ⟨j,pre,by omega⟩

theorem LinkedMenu.prefixMenu [Fintype I] {u : Word α → I → Word β}
    (h : A.LinkedMenu c u) : A.HasPrefixMenu (Fintype.card I) c := by
  classical
  intro p
  refine ⟨Finset.univ.image (u p),Finset.card_image_le.trans_eq Finset.card_univ,fun s => ?_⟩
  obtain ⟨j,pre,long⟩ := h.cover p s
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ j),pre,long⟩

namespace MenuLinks

abbrev Piece (β : Type) (c : ℕ) := {z : Word β // z.length ≤ c+1}

noncomputable abbrev pieceAlphabet [Alphabet β] (c : ℕ) : Alphabet (Piece β c) where
  fin := (List.finite_length_le β (c+1)).fintype
  inh := ⟨⟨[],by simp⟩⟩

variable [DecidableEq β]

def fork : Word β → Word β → Word β
  | a :: x, b :: y => if a = b then a :: fork x y else []
  | _, _ => []

theorem prefix_fork {x y z : Word β} : z <+: fork x y ↔ z <+: x ∧ z <+: y := by
  induction x generalizing y z with
  | nil => simp [fork];grind
  | cons a x ih =>
    cases y with
    | nil => simp [fork];grind
    | cons b y =>
      by_cases e : a = b <;> cases z <;> simp [fork,e,ih] <;> grind

theorem sides (x y : Word β) : fork x y <+: x ∧ fork x y <+: y :=
  prefix_fork.mp List.prefix_rfl

theorem fork_comm (x y : Word β) : fork x y = fork y x :=
  antisymm_of List.IsPrefix (prefix_fork.mpr (sides x y).symm) (prefix_fork.mpr (sides y x).symm)

theorem fork_split (x y z : Word β) :
    fork x (fork y z) = fork x y ∨ fork x (fork y z) = fork x z := by
  have h := sides x (fork y z)
  obtain ⟨left,right⟩ := prefix_fork.mp h.2
  rcases List.prefix_or_prefix_of_prefix (sides x y).1 (sides x z).1 with le|le
  · exact .inl (antisymm_of List.IsPrefix (prefix_fork.mpr ⟨h.1,left⟩)
      (prefix_fork.mpr ⟨(sides x y).1,prefix_fork.mpr ⟨(sides x y).2,le.trans (sides x z).2⟩⟩))
  · exact .inr (antisymm_of List.IsPrefix (prefix_fork.mpr ⟨h.1,right⟩)
      (prefix_fork.mpr ⟨(sides x z).1,prefix_fork.mpr ⟨le.trans (sides x y).2,(sides x z).2⟩⟩))

private def pairs (u : I → Word β) (i : I × I) := fork (u i.1) (u i.2)

private theorem pairs_closed (u : I → Word β) (i j : I × I) :
    ∃ k, pairs u k = fork (pairs u i) (pairs u j) := by
  have one (a : I) : ∃ k, pairs u k = fork (pairs u i) (u a) := by
    rw [fork_comm]
    rcases fork_split (u a) (u i.1) (u i.2) with eq|eq
    · exact ⟨(a,i.1),eq.symm⟩
    · exact ⟨(a,i.2),eq.symm⟩
  rcases fork_split (pairs u i) (u j.1) (u j.2) with eq|eq
  · exact eq.symm ▸ one j.1
  · exact eq.symm ▸ one j.2

def Reach (c : ℕ) (u : I → Word β) (x : Word β) :=
  ∃ i, u i <+: x ∧ x.length ≤ (u i).length + (c+1)

theorem reach_closed {u : I → Word β}
    (closed : ∀ i j, ∃ k, u k = fork (u i) (u j)) {x y : Word β}
    (hx : Reach c u x) (hy : Reach c u y) : Reach c u (fork x y) := by
  obtain ⟨i,ix,bx⟩ := hx
  obtain ⟨j,jy,by'⟩ := hy
  obtain ⟨left,right⟩ := sides x y
  rcases List.prefix_or_prefix_of_prefix ix left with le|le
  · exact ⟨i,le,left.length_le.trans bx⟩
  rcases List.prefix_or_prefix_of_prefix jy right with ge|ge
  · exact ⟨j,ge,right.length_le.trans by'⟩
  obtain ⟨k,eq⟩ := closed i j
  have back := sides (u i) (u j)
  have same := antisymm_of List.IsPrefix (prefix_fork.mpr ⟨le,ge⟩)
    (prefix_fork.mpr ⟨back.1.trans ix,back.2.trans jy⟩)
  exact ⟨k,by rw [eq,same],by rw [eq,same];omega⟩

omit [DecidableEq β] in
private theorem best (P Q : Word β → Prop) (cost : Word β → ℕ) (ex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → Q y → Q x ∧ cost x ≤ cost y := by
  classical
  by_cases h : ∃ n, ∃ y, P y ∧ Q y ∧ cost y = n
  · obtain ⟨x,hx,qx,eq⟩ := Nat.find_spec h
    exact ⟨x,hx,fun y hy qy => ⟨qx,eq.le.trans (Nat.find_min' h ⟨y,hy,qy,rfl⟩)⟩⟩
  obtain ⟨x,hx⟩ := ex
  exact ⟨x,hx,fun y hy qy => (h ⟨_,y,hy,qy,rfl⟩).elim⟩

private theorem bracket (P : Word β → Prop) (ex : ∃ x, P x)
    (closed : ∀ {x y}, P x → P y → P (fork x y)) (v : Word β) :
    ∃ f : Bool → Word β, (∀ b, P (f b)) ∧ ∀ y, v <+: y → ∀ x, P x → x <+: y →
      ∃ b, f b <+: y ∧ min v.length x.length ≤ (f b).length := by
  obtain ⟨l,hl,lo⟩ := best P (· <+: v) (fun x => v.length-x.length) ex
  obtain ⟨r,hr,hi⟩ := best P (v <+: ·) List.length ex
  refine ⟨fun b => if b then r else l,by intro b;cases b <;> assumption,?_⟩
  intro y vy x hx xy
  rcases List.prefix_or_prefix_of_prefix xy vy with xv|vx
  · obtain ⟨lv,len⟩ := lo x hx xv
    exact ⟨false,lv.trans vy,show min v.length x.length ≤ l.length by omega⟩
  · have vr := (hi x hx vx).1
    have len := (hi _ (closed hr hx) (prefix_fork.mpr ⟨vr,vx⟩)).2
    have rx := (sides r x).1.eq_of_length_le len
    exact ⟨true,rx ▸ (sides r x).2.trans xy,(min_le_left ..).trans vr.length_le⟩

/-- Bracket all the supplied predictions at once and close the result under forks. -/
theorem brackets {J : Type} (raw : J → Word β) (u : I → Word β) (i : I)
    (closed : ∀ j k, ∃ l, u l = fork (u j) (u k)) (c : ℕ) :
    ∃ v : (J × Bool) × (J × Bool) → Word β,
      (∀ j k, ∃ l, v l = fork (v j) (v k)) ∧
      (∀ j y, raw j <+: y → ∀ x, Reach c u x → x <+: y →
        ∃ l, v l <+: y ∧ min (raw j).length x.length ≤ (v l).length) ∧
      ∀ j, Reach c u (v j) := by
  have ex : ∃ x, Reach c u x := ⟨u i,i,List.prefix_rfl,by omega⟩
  choose f ok cover using fun j => bracket (Reach c u) ex (reach_closed closed) (raw j)
  let v := fun j : J × Bool => f j.1 j.2
  refine ⟨pairs v,pairs_closed v,?_,fun j => reach_closed closed (ok _ _) (ok _ _)⟩
  intro j y pre x hx xy
  obtain ⟨b,sub,long⟩ := cover j y pre x hx xy
  let l := (j,b)
  have same : pairs v (l,l) = f j b :=
    (sides (f j b) (f j b)).1.eq_of_length_le
      (prefix_fork.mpr ⟨List.prefix_rfl,List.prefix_rfl⟩).length_le
  exact ⟨(l,l),by rw [same];exact sub,by rw [same];exact long⟩

def Valid (A : Advice α β) (c : ℕ) (p : Word α) (u : I → Word β) :=
  (∀ i j, ∃ k, u k = fork (u i) (u j)) ∧ ∀ s, ∃ i,
    u i <+: A (p ++ s) ∧ p.length - c*s.length ≤ (u i).length

abbrev Index (K : ℕ) := (Fin K × Bool) × (Fin K × Bool)

def Hits (A : Advice α β) (c : ℕ) (w : Word α) (u : I → Word β) (d : ℕ) (s : Word α) :=
  ∃ i, u i <+: A (w ++ s) ∧ w.length - c*s.length ≤ (u i).length + d

/-- Even an incorrect previous menu can be updated so as to preserve
every request it *did* cover. This makes the choice total on arbitrary
histories, without having to decide validity of the previous menu. -/
theorem preserve (h : A.HasPrefixMenu K c) (w : Word α)
    (u : I → Word β) (i : I) (closed : ∀ j k, ∃ l, u l = fork (u j) (u k)) :
    ∃ v : Index K → Word β, (∀ j k, ∃ l, v l = fork (v j) (v k)) ∧
      (∀ s, Hits A c w u (c+1) s → Hits A c w v 0 s) ∧ ∀ j, Reach c u (v j) := by
  obtain ⟨m,size,hit⟩ := h w
  let raw := fun j : Fin K => m.toList.getD j.val []
  obtain ⟨v,forks,cover,ok⟩ := brackets raw u i closed c
  refine ⟨v,forks,?_,ok⟩
  rintro s ⟨k,old,wide⟩
  obtain ⟨x,hx,pre,len⟩ := hit s
  obtain ⟨n,hn,eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
  let j : Fin K := ⟨n,lt_of_lt_of_le hn (by simpa using size)⟩
  have raw_eq : raw j = x := (List.getD_eq_getElem _ _ hn).trans eq
  let y := A (w ++ s)
  let z := y.take ((u k).length + (c+1))
  have reach : Reach c u z := ⟨k,UniformLocal.prefix_of_shorter old _ (by omega),
    by simp [z]⟩
  obtain ⟨l,sub,long⟩ := cover j y (raw_eq.symm ▸ pre) z reach (List.take_prefix ..)
  refine ⟨l,sub,?_⟩
  apply le_trans _ long
  rw [raw_eq]
  refine le_min len ?_
  simp only [z,y,List.length_take,advice_len,List.length_append]
  omega

theorem Hits.prev (p : Word α) (a : α) (u : I → Word β) (prev : Valid A c p u)
    (s : Word α) : Hits A c (p ++ [a]) u (c+1) s := by
  obtain ⟨k,old,wide⟩ := prev.2 (a :: s)
  rw [List.length_cons,Nat.mul_succ] at wide
  exact ⟨k,by simpa using old,by rw [List.length_append,List.length_singleton];omega⟩

theorem advance (h : A.HasPrefixMenu K c) (p : Word α) (a : α)
    (u : I → Word β) (prev : Valid A c p u) :
    ∃ v : Index K → Word β, Valid A c (p ++ [a]) v ∧ ∀ i, Reach c u (v i) := by
  obtain ⟨i,_,_⟩ := prev.2 []
  obtain ⟨v,closed,keep,grow⟩ := preserve h (p ++ [a]) u i prev.1
  exact ⟨v,⟨closed,fun s => keep s (Hits.prev p a u prev s)⟩,grow⟩

end MenuLinks

open MenuLinks in
/-- Linking does not increase the slope. Two choices per prediction
and their pairwise common prefixes give at most `4*K²` entries. -/
theorem HasPrefixMenu.link (h : A.HasPrefixMenu K c) :
    ∃ u : Word α → (Fin K × Bool) × (Fin K × Bool) → Word β, A.LinkedMenu c u := by
  classical
  let Row := fun p => {u : Index K → Word β // Valid A c p u}
  obtain ⟨m,size,hit⟩ := h []
  obtain ⟨x,hx,_⟩ := hit []
  let i : Fin K := ⟨0,(Finset.card_pos.mpr ⟨x,hx⟩).trans_le size⟩
  let first : Row [] :=
    ⟨fun _ => [],fun j _ => ⟨j,rfl⟩,fun _ => ⟨((i,false),(i,false)),List.nil_prefix,by simp⟩⟩
  have step (p : Word α) (a : α) (r : Row p) :
      ∃ t : Row (p ++ [a]), ∀ j, Reach c r.val (t.val j) := by
    obtain ⟨v,g,link⟩ := advance h p a r.val r.property
    exact ⟨⟨v,g⟩,link⟩
  choose next link using step
  let rows := List.reverseRec (motive := Row) first next
  refine ⟨fun p => (rows p).val,fun j => by simp [rows,first],fun w => ?_,fun p a j => ?_⟩
  · obtain ⟨j,pre,len⟩ := (rows w).property.2 []
    rw [List.append_nil] at pre
    exact ⟨j,pre.eq_of_length_le (by simpa using len)⟩
  · have reach : Reach c (rows p).val ((rows (p ++ [a])).val j) := by
      simpa only [rows,List.reverseRec_concat] using link p a (rows p) j
    obtain ⟨k,⟨z,eq⟩,len⟩ := reach
    rw [← eq,List.length_append] at len
    exact ⟨k,z,by omega,eq.symm⟩

theorem prefixMenu_iff_linked :
    (∃ K c, A.HasPrefixMenu K c) ↔
    ∃ (I : Type) (_ : Fintype I) (c : ℕ) (u : Word α → I → Word β), A.LinkedMenu c u := by
  constructor
  · rintro ⟨K,c,h⟩
    obtain ⟨u,linked⟩ := h.link
    exact ⟨_,inferInstance,c,u,linked⟩
  · rintro ⟨I,inst,c,u,h⟩
    exact ⟨_,c,h.prefixMenu⟩

end CellularAutomata.Advice
