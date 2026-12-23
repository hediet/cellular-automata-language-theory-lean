import CellularAutomata.proofs.advice_theory.chunks.menu

/-!
# Width of reverse coalescence

Time is measured in microticks. An answer at deadline `n` must already
have `t - c*n` letters at time `t`. Sweep backwards, merging groups
whenever a single prefix serves both. Distinct groups remember their
separation at every later microtick where both jobs were present.
-/

namespace CellularAutomata.Advice.Coalescence

variable {β : Type} {y : ℕ → Word β} {c p t : ℕ}

abbrev Group := Finset ℕ

def Fits (y : ℕ → Word β) (c t : ℕ) (s : Group) (x : Word β) :=
  ∀ n ∈ s, x <+: y n ∧ t ≤ x.length + c*n

def Apart (y : ℕ → Word β) (c t : ℕ) (s r : Group) :=
  ∀ b ∈ s, ∀ z ∈ r, ∀ q ≥ t, q ≤ (c+1)*b → q ≤ (c+1)*z →
    ∃ l ⊆ s, ∃ h ⊆ r, b ∈ l ∧ z ∈ h ∧ (∃ x, Fits y c q l x) ∧
      (∃ x, Fits y c q h x) ∧ ∀ x, Fits y c q l x → Fits y c q h x → False

def Ready (y : ℕ → Word β) (c t : ℕ) (F : Finset Group) :=
  (∀ s ∈ F, s.Nonempty ∧ (∀ n ∈ s, t ≤ (c+1)*n) ∧ ∃ x, Fits y c t s x) ∧
  ∀ s ∈ F, ∀ r ∈ F, s ≠ r → Apart y c t s r

private def first (s : Group) := if h : s.Nonempty then s.min' h else 0

private theorem earliest {s : Group} (h : s.Nonempty) :
    first s ∈ s ∧ ∀ i ∈ s, first s ≤ i := by
  rw [first,dite_eq_left h]
  exact ⟨s.min'_mem h,fun _ hi => s.min'_le _ hi⟩

private def floorWord (y : ℕ → Word β) (c t : ℕ) (s : Group) :=
  (y (first s)).take (t-c*first s)

private theorem shorten {x v : Word β} (h : x <+: v) {d : ℕ} (le : d ≤ x.length) :
    v.take d <+: x := by
  rw [List.prefix_iff_eq_take.mp h,List.prefix_iff_eq_take,List.take_take,
    List.length_take,min_eq_left (le.trans h.length_le),min_eq_left le]

private theorem floor_spec {F : Finset Group} (ready : Ready y c t F)
    {s : Group} (hs : s ∈ F) :
    Fits y c t s (floorWord y c t s) ∧ (floorWord y c t s).length = t-c*first s := by
  obtain ⟨ne,_,x,fit⟩ := ready.1 s hs
  obtain ⟨mem,least⟩ := earliest ne
  obtain ⟨pre,cap⟩ := fit _ mem
  have le : t-c*first s ≤ x.length := by omega
  have eq : (floorWord y c t s).length = t-c*first s :=
    List.length_take_of_le (le.trans pre.length_le)
  refine ⟨fun i hi => ⟨(shorten pre le).trans (fit i hi).1,?_⟩,eq⟩
  have := Nat.mul_le_mul_left c (least i hi)
  omega

private theorem incompatible {s r : Group} (sep : Apart y c t s r)
    (sne : s.Nonempty) (rne : r.Nonempty) (a : ∀ n ∈ s, t ≤ (c+1)*n)
    (b : ∀ n ∈ r, t ≤ (c+1)*n) {x : Word β}
    (hs : Fits y c t s x) (hr : Fits y c t r x) : False := by
  obtain ⟨i,hi⟩ := sne
  obtain ⟨j,hj⟩ := rne
  obtain ⟨l,sl,h,sh,_,_,_,_,no⟩ := sep i hi j hj t le_rfl (a i hi) (b j hj)
  exact no x (fun n hn => hs n (sl hn)) (fun n hn => hr n (sh hn))

/-- If every earlier job reaching the shallow floor follows `v`, so
does the whole second group. The critical cut can be strictly between
two integer ticks. -/
private theorem propagate {s r : Group} {v : Word β} {b d : ℕ}
    (sep : Apart y c t s r) (hb : b ∈ s) (least : ∀ n ∈ s, b ≤ n)
    (low : t ≤ d + c*b) (cap : v.length ≤ b)
    (early : ∀ i, i ∈ r ∨ i = b → i ≤ b → v <+: y i)
    (start : ∀ i ∈ r, v.take d <+: y i) (le : d ≤ v.length) :
    ∀ i ∈ r, v <+: y i := by
  suffices ∀ u ≥ d, u ≤ v.length → ∀ i ∈ r, v.take u <+: y i by
    simpa using this v.length le le_rfl
  intro u du
  induction u, du using Nat.le_induction with
  | base => exact fun _ => start
  | succ u hu ih =>
    intro uv z hz
    by_cases zb : z ≤ b
    · exact (List.take_prefix ..).trans (early z (.inl hz) zb)
    let q := u+c*b
    have qb : q ≤ (c+1)*b := by rw [Nat.succ_mul]; unfold q; omega
    obtain ⟨l,sl,h,sh,bl,zh,⟨x,fx⟩,⟨w,fw⟩,no⟩ :=
      sep b hb z hz q (by unfold q; omega) qb
        (qb.trans (Nat.mul_le_mul_left _ (by omega)))
    have left : Fits y c q l (v.take u) := by
      obtain ⟨px,lx⟩ := fx b bl
      have bv := early b (.inr rfl) le_rfl
      have sub : v.take u <+: x := by
        have eq : v.take u = (y b).take u := by
          rw [List.prefix_iff_eq_take.mp bv,List.take_take,min_eq_left (by omega)]
        rw [eq]
        exact shorten px (by unfold q at lx; omega)
      intro i hi
      refine ⟨sub.trans (fx i hi).1,?_⟩
      rw [List.length_take,min_eq_left (by omega)]
      have := Nat.mul_le_mul_left c (least i (sl hi))
      unfold q
      omega
    by_cases later : ∀ i ∈ h, b ≤ i
    · exfalso
      apply no _ left
      intro i hi
      refine ⟨ih (by omega) i (sh hi),?_⟩
      have := Nat.mul_le_mul_left c (later i hi)
      rw [List.length_take,min_eq_left (by omega)]
      unfold q
      omega
    push Not at later
    obtain ⟨i,hi,ib⟩ := later
    have vi := early i (.inl (sh hi)) ib.le
    by_cases len : u+1 ≤ w.length
    · have eq : v.take (u+1) = (y i).take (u+1) := by
        rw [List.prefix_iff_eq_take.mp vi,List.take_take,min_eq_left uv]
      rw [eq]
      exact (shorten (fw i hi).1 len).trans (fw z zh).1
    exfalso
    apply no _ left
    intro j hj
    refine ⟨ih (by omega) j (sh hj),?_⟩
    rw [List.length_take,min_eq_left (by omega)]
    have := (fw j hj).2
    omega

variable {F : Finset Group} {N : ℕ}

def Covers (c N t : ℕ) (F : Finset Group) :=
  ∀ i, (∃ s ∈ F, i ∈ s) ↔ i ≤ N ∧ t ≤ (c+1)*i

def Refines (F G : Finset Group) := ∀ s ∈ F, ∃ r ∈ G, s ⊆ r

private def Candidate (y : ℕ → Word β) (c N t : ℕ) (F G : Finset Group) :=
  Covers c N t G ∧ Refines F G ∧
  (∀ s ∈ G, s.Nonempty ∧ ∃ x, Fits y c t s x) ∧
  ∀ s ∈ G, ∀ r ∈ G, s ≠ r → Disjoint s r ∧ Apart y c (t+1) s r

private theorem start (len : ∀ i, (y i).length = i)
    (ready : Ready y c (t+1) F) (cover : Covers c N (t+1) F)
    (dis : ∀ s ∈ F, ∀ r ∈ F, s ≠ r → Disjoint s r) :
    ∃ G, Candidate y c N t F G := by
  let birth := (Finset.range (N+1)).filter fun i => t = (c+1)*i
  let G := F ∪ birth.image (fun i => ({i} : Group))
  have casesG (s) : s ∈ G ↔ s ∈ F ∨ ∃ i, i ≤ N ∧ t = (c+1)*i ∧ s = {i} := by
    simp [G,birth,and_assoc,eq_comm]
  have future (s) (hs : s ∈ G) (i) (hi : i ∈ s) (a : t+1 ≤ (c+1)*i) : s ∈ F := by
    rcases (casesG s).mp hs with h|⟨j,_,eq,rfl⟩
    · exact h
    obtain rfl := Finset.mem_singleton.mp hi
    omega
  refine ⟨G,fun i => ?_,fun s hs => ⟨s,(casesG s).mpr (.inl hs),by rfl⟩,?_,?_⟩
  · constructor
    · rintro ⟨s,hs,hi⟩
      rcases (casesG s).mp hs with h|⟨j,le,eq,rfl⟩
      · obtain ⟨le,a⟩ := (cover i).mp ⟨s,h,hi⟩
        exact ⟨le,by omega⟩
      obtain rfl := Finset.mem_singleton.mp hi
      exact ⟨le,eq.le⟩
    rintro ⟨le,a⟩
    rcases a.eq_or_lt with e|lt
    · exact ⟨{i},(casesG _).mpr (.inr ⟨i,le,e,rfl⟩),by simp⟩
    obtain ⟨s,hs,hi⟩ := (cover i).mpr ⟨le,lt⟩
    exact ⟨s,(casesG _).mpr (.inl hs),hi⟩
  · intro s hs
    rcases (casesG s).mp hs with h|⟨j,_,eq,rfl⟩
    · obtain ⟨ne,_,x,fit⟩ := ready.1 s h
      exact ⟨ne,x,fun i hi => ⟨(fit i hi).1,Nat.le_of_succ_le (fit i hi).2⟩⟩
    refine ⟨by simp,y j,?_⟩
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨List.prefix_rfl,by rw [len,eq,Nat.succ_mul,Nat.add_comm]⟩
  intro s hs r hr ne
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    by_cases a : t+1 ≤ (c+1)*i
    · exact Finset.disjoint_left.mp (dis _ (future s hs i hi a) _ (future r hr i hj a) ne) hi hj
    have single (v) (hv : v ∈ G) (mem : i ∈ v) : v = {i} := by
      rcases (casesG v).mp hv with h|⟨j,_,_,rfl⟩
      · exact (a ((cover i).mp ⟨v,h,mem⟩).2).elim
      rw [Finset.mem_singleton.mp mem]
    exact ne ((single _ hs hi).trans (single _ hr hj).symm)
  intro b hb z hz q tq qb qz
  exact ready.2 _ (future _ hs _ hb (tq.trans qb)) _ (future _ hr _ hz (tq.trans qz))
    ne b hb z hz q tq qb qz

private theorem merge {G : Finset Group} (ok : Candidate y c N t F G)
    {s r : Group} (hs : s ∈ G) (hr : r ∈ G) (ne : s ≠ r)
    {x : Word β} (a : Fits y c t s x) (b : Fits y c t r x) :
    ∃ H, Candidate y c N t F H ∧ H.card < G.card := by
  let H := insert (s ∪ r) ((G.erase s).erase r)
  have old (v) (hv : v ∈ G) : ∃ w ∈ H, v ⊆ w := by
    by_cases vs : v = s
    · exact ⟨s ∪ r,by simp [H],by simp [vs]⟩
    by_cases vr : v = r
    · exact ⟨s ∪ r,by simp [H],by simp [vr]⟩
    exact ⟨v,by simp [H,vs,vr,hv],by rfl⟩
  have source (v) (hv : v ∈ H) (i) (hi : i ∈ v) :
      ∃ w ∈ G, i ∈ w ∧ w ⊆ v := by
    rcases Finset.mem_insert.mp hv with rfl|h
    · rcases Finset.mem_union.mp hi with l|l
      · exact ⟨s,hs,l,Finset.subset_union_left⟩
      exact ⟨r,hr,l,Finset.subset_union_right⟩
    exact ⟨v,(Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2,hi,by rfl⟩
  have distinct {v w} (hv : v ∈ H) (hw : w ∈ H) (diff : v ≠ w)
      {i j : Group} (vi : i ∈ G) (wj : j ∈ G) (iv : i ⊆ v) (jw : j ⊆ w) : i ≠ j := by
    rintro rfl
    obtain ⟨k,hk⟩ := (ok.2.2.1 i vi).1
    have locate (u) (hu : u ∈ H) (sub : i ⊆ u) :
        u = if i = s ∨ i = r then s ∪ r else i := by
      have same (l) (hl : l ∈ G) (mem : k ∈ l) : i = l :=
        by_contra fun h => Finset.disjoint_left.mp (ok.2.2.2 _ vi _ hl h).1 hk mem
      rcases Finset.mem_insert.mp hu with e|h
      · subst u
        rw [ite_eq_left ((Finset.mem_union.mp (sub hk)).imp (same _ hs) (same _ hr))]
      obtain ⟨ur,h⟩ := Finset.mem_erase.mp h
      obtain ⟨us,ug⟩ := Finset.mem_erase.mp h
      rw [same _ ug (sub hk),ite_eq_right (not_or.mpr ⟨us,ur⟩)]
    exact diff ((locate v hv iv).trans (locate w hw jw).symm)
  refine ⟨H,⟨fun i => ?_,?_,?_,?_⟩,?_⟩
  · rw [← ok.1 i]
    constructor
    · rintro ⟨v,hv,hi⟩
      obtain ⟨w,hw,mem,_⟩ := source _ hv _ hi
      exact ⟨w,hw,mem⟩
    rintro ⟨v,hv,hi⟩
    obtain ⟨w,hw,sub⟩ := old _ hv
    exact ⟨w,hw,sub hi⟩
  · intro v hv
    obtain ⟨w,hw,sub⟩ := ok.2.1 v hv
    obtain ⟨u,hu,le⟩ := old _ hw
    exact ⟨u,hu,sub.trans le⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact ⟨(ok.2.2.1 s hs).1.mono Finset.subset_union_left,x,
        fun i hi => (Finset.mem_union.mp hi).elim (a i) (b i)⟩
    exact ok.2.2.1 _ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
  · intro v hv w hw diff
    constructor
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨l,hl,il,lv⟩ := source _ hv _ hi
      obtain ⟨m,hm,im,mw⟩ := source _ hw _ hj
      exact Finset.disjoint_left.mp
        (ok.2.2.2 _ hl _ hm (distinct hv hw diff hl hm lv mw)).1 il im
    intro i hi j hj q tq qi qj
    obtain ⟨l,hl,il,lv⟩ := source _ hv _ hi
    obtain ⟨m,hm,jm,mw⟩ := source _ hw _ hj
    obtain ⟨u,ul,z,zm,rest⟩ :=
      (ok.2.2.2 _ hl _ hm (distinct hv hw diff hl hm lv mw)).2 i il j jm q tq qi qj
    exact ⟨u,ul.trans lv,z,zm.trans mw,rest⟩
  · have mem := Finset.mem_erase.mpr ⟨ne.symm,hr⟩
    have pos := Finset.card_pos.mpr ⟨r,mem⟩
    refine lt_of_le_of_lt (Finset.card_insert_le ..) ?_
    rw [Finset.card_erase_of_mem mem,Finset.card_erase_of_mem hs]
    rw [Finset.card_erase_of_mem hs] at pos
    omega

def Layer (y : ℕ → Word β) (c N t : ℕ) (F : Finset Group) :=
  Covers c N t F ∧ Ready y c t F ∧ ∀ s ∈ F, ∀ r ∈ F, s ≠ r → Disjoint s r

private theorem step (len : ∀ i, (y i).length = i) (h : Layer y c N (t+1) F) :
    ∃ G, Layer y c N t G ∧ Refines F G := by
  classical
  have ex : ∃ k, ∃ G, Candidate y c N t F G ∧ G.card = k := by
    obtain ⟨G,ok⟩ := start len h.2.1 h.1 h.2.2
    exact ⟨_,G,ok,rfl⟩
  obtain ⟨G,ok,eq⟩ := Nat.find_spec ex
  refine ⟨G,⟨ok.1,⟨?_,?_⟩,fun s hs r hr ne => (ok.2.2.2 s hs r hr ne).1⟩,ok.2.1⟩
  · intro s hs
    exact ⟨(ok.2.2.1 s hs).1,fun i hi => ((ok.1 i).mp ⟨s,hs,hi⟩).2,(ok.2.2.1 s hs).2⟩
  intro s hs r hr ne b hb z hz q tq qb qz
  rcases tq.eq_or_lt with rfl|lt
  · refine ⟨s,by rfl,r,by rfl,hb,hz,(ok.2.2.1 s hs).2,(ok.2.2.1 r hr).2,?_⟩
    intro x a b
    obtain ⟨H,hH,small⟩ := merge ok hs hr ne a b
    exact Nat.find_min ex (small.trans_eq eq) ⟨H,hH,rfl⟩
  exact (ok.2.2.2 s hs r hr ne).2 b hb z hz q lt qb qz

/-- The backward choices are made on the whole finite horizon. -/
theorem sweep (len : ∀ i, (y i).length = i) (c N : ℕ) :
    ∃ rows : ℕ → Finset Group, ∀ t, Layer y c N t (rows t) ∧ Refines (rows (t+1)) (rows t) := by
  classical
  let stop := (c+1)*N+1
  have build (m) (hm : m ≤ stop) :
      ∃ rows : ℕ → Finset Group, ∀ t ≥ m,
        Layer y c N t (rows t) ∧ Refines (rows (t+1)) (rows t) := by
    induction hm using Nat.decreasingInduction with
    | self =>
      refine ⟨fun _ => ∅,fun t ht => ⟨⟨fun i => ?_,by simp [Ready],by simp⟩,by simp [Refines]⟩⟩
      simp only [Finset.notMem_empty,false_and,exists_false,false_iff,not_and]
      intro le
      exact Nat.not_le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ le) ht)
    | of_succ m _ ih =>
      obtain ⟨rows,h⟩ := ih
      obtain ⟨G,layer,ref⟩ := step len (h _ le_rfl).1
      refine ⟨fun t => if t = m then G else rows t,fun t ht => ?_⟩
      rcases ht.eq_or_lt with rfl|lt
      · simpa using And.intro layer ref
      simp only [ite_eq_right lt.ne',ite_eq_right (show t+1 ≠ m by omega)]
      exact h t lt
  obtain ⟨rows,h⟩ := build 0 (Nat.zero_le _)
  exact ⟨rows,fun t => h t (Nat.zero_le _)⟩

/-- Forward playback only needs the inherited prefix and the new demand.
Ties can keep the old word. -/
private theorem advance {s r : Group} (ready : Ready y c (t+1) F) (hs : s ∈ F)
    (sub : s ⊆ r) {x : Word β} (fit : Fits y c t r x) :
    ∃ z : Word β, z.length ≤ 1 ∧ Fits y c (t+1) s (x ++ z) := by
  obtain ⟨a,len⟩ := floor_spec ready hs
  have mem := (earliest (ready.1 s hs).1).1
  obtain ⟨pre,cap⟩ := fit _ (sub mem)
  rcases List.prefix_or_prefix_of_prefix pre (a _ mem).1 with grow|keep
  · obtain ⟨z,eq⟩ := grow
    refine ⟨z,?_,by rw [eq]; exact a⟩
    rw [← eq,List.length_append] at len
    omega
  refine ⟨[],by simp,?_⟩
  rw [List.append_nil]
  intro i hi
  exact ⟨(fit i (sub hi)).1,((a i hi).2.trans (Nat.add_le_add_right keep.length_le _))⟩

def Playback (y : ℕ → Word β) (c N : ℕ) (rows : ℕ → Finset Group)
    (u : ℕ → Group → Word β) :=
  (∀ s, u 0 s = []) ∧
  (∀ t, ∀ s ∈ rows (t+1), ∃ r ∈ rows t, s ⊆ r ∧
    ∃ z : Word β, z.length ≤ 1 ∧ u (t+1) s = u t r ++ z) ∧
  ∀ n ≤ N, ∃ s ∈ rows ((c+1)*n), n ∈ s ∧ u ((c+1)*n) s = y n

theorem playback (len : ∀ n, (y n).length = n) {rows : ℕ → Finset Group}
    (ok : ∀ t, Layer y c N t (rows t) ∧ Refines (rows (t+1)) (rows t)) :
    ∃ u, Playback y c N rows u := by
  classical
  let Row := fun t => {v : Group → Word β // ∀ s ∈ rows t, Fits y c t s (v s)}
  let init : Row 0 := ⟨fun _ => [],fun _ _ _ _ => ⟨List.nil_prefix,Nat.zero_le _⟩⟩
  have next (t) (v : Row t) : ∃ w : Row (t+1), ∀ s ∈ rows (t+1),
      ∃ r ∈ rows t, s ⊆ r ∧ ∃ z : Word β, z.length ≤ 1 ∧ w.val s = v.val r ++ z := by
    have one (s) (hs : s ∈ rows (t+1)) :
        ∃ x, Fits y c (t+1) s x ∧ ∃ r ∈ rows t, s ⊆ r ∧
          ∃ z : Word β, z.length ≤ 1 ∧ x = v.val r ++ z := by
      obtain ⟨r,hr,sub⟩ := (ok t).2 s hs
      obtain ⟨z,small,fit⟩ := advance (ok (t+1)).1.2.1 hs sub (v.property r hr)
      exact ⟨_,fit,r,hr,sub,z,small,rfl⟩
    choose! w fit link using one
    exact ⟨⟨w,fit⟩,link⟩
  choose update link using next
  let run := Nat.rec (motive := Row) init update
  refine ⟨fun t => (run t).val,fun _ => rfl,fun t => link t (run t),fun n hn => ?_⟩
  obtain ⟨s,hs,mem⟩ := ((ok ((c+1)*n)).1.1 n).mpr ⟨hn,le_rfl⟩
  obtain ⟨pre,long⟩ := (run _).property s hs n mem
  have atDeadline : (c+1)*n = c*n+n := Nat.succ_mul _ _
  exact ⟨s,hs,mem,pre.eq_of_length_le (by rw [len]; omega)⟩

variable [DecidableEq β] {M : Finset (Word β)}

private def sign (y : ℕ → Word β) (c t : ℕ) (M : Finset (Word β)) (s : Group) :=
  M.filter fun x => floorWord y c t s <+: x

private theorem nested (ready : Ready y c t F)
    (menu : ∀ i, t ≤ (c+1)*i → ∃ x ∈ M, x <+: y i ∧ t ≤ x.length + c*i)
    {s r : Group} (hs : s ∈ F) (hr : r ∈ F)
    (same : sign y c t M s = sign y c t M r) (ord : first r ≤ first s) :
    floorWord y c t s <+: floorWord y c t r := by
  obtain ⟨ne,active,_⟩ := ready.1 s hs
  obtain ⟨x,hx,pre,long⟩ := menu _ (active _ (earliest ne).1)
  have sx : floorWord y c t s <+: x := shorten pre (by omega)
  have mem : x ∈ sign y c t M s := Finset.mem_filter.mpr ⟨hx,sx⟩
  rw [same] at mem
  rcases List.prefix_or_prefix_of_prefix sx (Finset.mem_filter.mp mem).2 with h|h
  · exact h
  have le := Nat.mul_le_mul_left c ord
  have eq := h.eq_of_length_le (by rw [(floor_spec ready hs).2,(floor_spec ready hr).2]; omega)
  rw [eq]

private theorem endpoints (ready : Ready y c t F)
    (menu : ∀ i, t ≤ (c+1)*i → ∃ x ∈ M, x <+: y i ∧ t ≤ x.length + c*i)
    (short : ∀ x ∈ M, ∀ i, t ≤ (c+1)*i → x.length ≤ i)
    {s r a : Group} (hs : s ∈ F) (hr : r ∈ F) (ha : a ∈ F)
    (sr : sign y c t M s = sign y c t M r) (ra : sign y c t M r = sign y c t M a)
    (lo : first a ≤ first r) (hi : first r ≤ first s) : r = s ∨ r = a := by
  by_cases rs : r = s
  · exact .inl rs
  right
  by_contra bad
  obtain ⟨ns,as',_⟩ := ready.1 s hs
  obtain ⟨nr,ar,_⟩ := ready.1 r hr
  obtain ⟨na,aa,_⟩ := ready.1 a ha
  have sub := nested ready menu hs hr sr hi
  have deep := nested ready menu hr ha ra lo
  let v := floorWord y c t a
  let d := (floorWord y c t r).length
  have early (i) (mem : i ∈ r ∨ i = first s) (le : i ≤ first s) : v <+: y i := by
    have prev : floorWord y c t s <+: y i ∧ t ≤ (c+1)*i := by
      rcases mem with h|rfl
      · exact ⟨sub.trans ((floor_spec ready hr).1 i h).1,ar i h⟩
      exact ⟨((floor_spec ready hs).1 _ (earliest ns).1).1,as' _ (earliest ns).1⟩
    obtain ⟨x,hx,pre,long⟩ := menu i prev.2
    have sx : floorWord y c t s <+: x := by
      rcases List.prefix_or_prefix_of_prefix prev.1 pre with h|h
      · exact h
      have := Nat.mul_le_mul_left c le
      rw [h.eq_of_length_le (by rw [(floor_spec ready hs).2]; omega)]
    have hit : x ∈ sign y c t M s := Finset.mem_filter.mpr ⟨hx,sx⟩
    rw [sr,ra] at hit
    exact (Finset.mem_filter.mp hit).2.trans pre
  have cap : v.length ≤ first s := by
    have h := as' _ (earliest ns).1
    obtain ⟨x,hx,pre,long⟩ := menu _ h
    have hit : x ∈ sign y c t M s :=
      Finset.mem_filter.mpr ⟨hx,shorten pre (by omega)⟩
    rw [sr,ra] at hit
    exact (Finset.mem_filter.mp hit).2.length_le.trans (short x hx _ h)
  have low : t ≤ d + c*first s := by
    have := Nat.mul_le_mul_left c hi
    unfold d
    rw [(floor_spec ready hr).2]
    omega
  have start (i) (mem : i ∈ r) : v.take d <+: y i := by
    rw [show v.take d = floorWord y c t r from (List.prefix_iff_eq_take.mp deep).symm]
    exact ((floor_spec ready hr).1 i mem).1
  have all := propagate (ready.2 _ hs _ hr (Ne.symm rs)) (earliest ns).1 (earliest ns).2
    low cap early start deep.length_le
  apply incompatible (ready.2 _ hr _ ha bad) nr na ar aa (x := v) _ (floor_spec ready ha).1
  intro i mem
  exact ⟨all i mem,(((floor_spec ready hr).1 i mem).2.trans
    (Nat.add_le_add_right deep.length_le _))⟩

/-- At any microtick there are at most two groups per menu signature. -/
theorem width (ready : Ready y c t F)
    (menu : ∀ i, t ≤ (c+1)*i → ∃ x ∈ M, x <+: y i ∧ t ≤ x.length + c*i)
    (short : ∀ x ∈ M, ∀ i, t ≤ (c+1)*i → x.length ≤ i) : F.card ≤ 2 * 2^M.card := by
  let f := sign y c t M
  have sub : F.image f ⊆ M.powerset := by
    intro S hS
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  refine le_trans (Finset.card_le_mul_card_image (f := f) F 2 ?_)
    (Nat.mul_le_mul_left _ (by simpa using Finset.card_le_card sub))
  intro S hS
  let fiber := F.filter fun r => f r = S
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hS
  have ne : fiber.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,eq⟩⟩
  obtain ⟨s,hs,largest⟩ := Finset.exists_max_image fiber first ne
  obtain ⟨a,ha,smallest⟩ := Finset.exists_min_image fiber first ne
  refine le_trans (Finset.card_le_card (t := {s,a}) ?_) Finset.card_le_two
  intro r hr
  obtain ⟨ms,es⟩ := Finset.mem_filter.mp hs
  obtain ⟨ma,ea⟩ := Finset.mem_filter.mp ha
  obtain ⟨mr,er⟩ := Finset.mem_filter.mp hr
  simpa only [Finset.mem_insert,Finset.mem_singleton] using
    endpoints ready menu short ms mr ma (es.trans er.symm) (er.trans ea.symm)
      (smallest r hr) (largest r hr)

end CellularAutomata.Advice.Coalescence

namespace CellularAutomata.Advice

open Coalescence

theorem IsUniformlyLocallySimulatable.unary_sweep {β : Type} [Alphabet β]
    {A : Advice Unit β} (h : A.IsUniformlyLocallySimulatable) :
    let y := fun n => A (List.replicate n ())
    ∃ c R, ∀ N, ∃ rows : ℕ → Finset Group, ∃ u, Playback y c N rows u ∧
      ∀ t, Layer y c N t (rows t) ∧ Refines (rows (t+1)) (rows t) ∧ (rows t).card ≤ R := by
  intro y
  obtain ⟨K,c,menus⟩ := h.closed_and_menu.2
  refine ⟨c,2*2^K,fun N => ?_⟩
  obtain ⟨rows,ok⟩ := sweep (y := y) (by simp [y]) c N
  obtain ⟨u,play⟩ := playback (by simp [y]) ok
  refine ⟨rows,u,play,fun t => ⟨(ok t).1,(ok t).2,?_⟩⟩
  let p := (t+c)/(c+1)
  have ceil (i) (hi : t ≤ (c+1)*i) : p ≤ i := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < c+1)).mpr
    rw [Nat.succ_mul,Nat.mul_comm i]
    omega
  have up : t ≤ (c+1)*p := by
    have := Nat.mod_lt (t+c) (by omega : 0 < c+1)
    have eq : (t+c)%(c+1) + (c+1)*p = t+c := Nat.mod_add_div ..
    omega
  obtain ⟨M,size,hit⟩ := menus (List.replicate p ())
  let L := M.image (List.take p)
  have bound : L.card ≤ K := Finset.card_image_le.trans size
  refine le_trans (width (M := L) (ok t).1.2.1 ?_ ?_)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bound))
  · intro i hi
    have le := ceil i hi
    obtain ⟨x,mem,pre,len⟩ := hit (List.replicate (i-p) ())
    rw [← List.replicate_add,Nat.add_sub_of_le le] at pre
    rw [List.length_replicate,List.length_replicate] at len
    refine ⟨_,Finset.mem_image_of_mem _ mem,(List.take_prefix ..).trans pre,?_⟩
    rw [List.length_take]
    rw [Nat.succ_mul] at up
    rw [Nat.mul_sub] at len
    have := Nat.mul_le_mul_left c le
    omega
  intro x hx i hi
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
  rw [List.length_take]
  exact (min_le_left ..).trans (ceil i hi)

end CellularAutomata.Advice
