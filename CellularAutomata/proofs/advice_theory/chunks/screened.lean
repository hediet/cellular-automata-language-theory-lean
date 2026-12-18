import CellularAutomata.proofs.advice_theory.chunks.dictionary
import CellularAutomata.proofs.advice_theory.chunks.sparse
import CellularAutomata.proofs.advice_theory.chunks.thinning

/-!
# Recovering chunks from bounded RT list covers

Consider all one-step extensions of the previous predictions. Keep a
sparse grid of this tree, and ask about every grid word followed by
one more letter, longest grid words first. If the last grid point on
the answer is too short, that one extra letter still fits the budget.
The screen must therefore retain it. Keep the bounded neighborhoods
below just the retained grid points, then restore closure under forks.

Only the finite prefix order of the candidates, not their lengths, is
needed to set up this dictionary. In particular the screen's list bound
is fixed *before* choosing the number of slots for the new predictions.
-/

namespace CellularAutomata.Advice

open MenuTests MenuLanguage.Dictionary

namespace MenuLinks.Screen

variable {α β X I D : Type} {A : Advice α β} {c r : ℕ}

private def Chooses (ok : Word X → D → Prop) :=
  ∃ f : Word X → D, (∀ d, Test fun w => f w = d) ∧ ∀ w, ok w (f w)

private theorem constant [Alphabet X] {ok : Word X → D → Prop} (d : D) (h : ∀ w, ok w d) :
    Chooses ok :=
  ⟨fun _ => d,fun e => Test.fold (fun _ _ => ()) () (fun _ => d = e),h⟩

/-- Choose separately in each cell of a finite RT partition. The
representative of a cell need not be computed from the input. -/
private theorem partition [Alphabet X] [Fintype I] {ok : Word X → D → Prop}
    (b : Word X → I → Prop) (check : ∀ i, Test fun w => b w i)
    (within : ∀ v, Chooses fun w d => (∀ i, b w i ↔ b v i) → ok w d) : Chooses ok := by
  classical
  let key := fun w i => decide (b w i)
  have cell (e : I → Bool) : Test fun w => key w = e := by
    have bit (i) : Test fun w => key w i = e i := by
      cases h : e i
      · exact (check i).neg.congr fun w => by simp [key]
      · exact (check i).congr fun w => by simp [key]
    exact (Test.all bit).congr fun _ => funext_iff.symm
  choose f tests works using within
  let sample := Function.invFun key
  refine ⟨fun w => f (sample (key w)) w,fun d => ?_,fun w => works _ w ?_⟩
  · refine (Test.any fun e => (cell e).conj (tests (sample e) d)).congr fun w => ?_
    simp
  intro i
  have eq : key (sample (key w)) = key w := Function.invFun_eq ⟨_,rfl⟩
  simpa [key,decide_eq_decide] using (congrFun eq i).symm

variable [Alphabet β]

attribute [local instance] pieceAlphabet

private abbrev Vertex (I β : Type) (c : ℕ) := I × Piece β c

private def word (u : I → Word β) (i : Vertex I β c) := u i.1 ++ i.2.val

private def Same (c : ℕ) (u v : I → Word β) :=
  (Shape u ↔ Shape v) ∧ (∀ d : Move I β c, Shape (update u d) ↔ Shape (update v d)) ∧
    ∀ i j : Vertex I β c, word u i <+: word u j ↔ word v i <+: word v j

private theorem snapshot [Alphabet X] [Alphabet I] {ok : Word X → D → Prop}
    (c : ℕ) (f : I → X → Word β)
    (within : ∀ v : Word X, Chooses fun w d =>
      Same c (fun i => w.flatMap (f i)) (fun i => v.flatMap (f i)) → ok w d) : Chooses ok := by
  let u := fun (w : Word X) i => w.flatMap (f i)
  let test := fun w (i : Option (Move I β c) ⊕ (Vertex I β c × Vertex I β c)) =>
    match i with
    | .inl none => Shape (u w)
    | .inl (some d) => Shape (update (u w) d)
    | .inr (a,b) => word (u w) a <+: word (u w) b
  refine partition test ?_ fun v => ?_
  · rintro ((_ | d) | ⟨a,b⟩)
    · simpa [test,u] using shape_test f (fun _ => [])
    · exact shape_test (fun i => f (d i).1) (fun i => (d i).2.val)
    · exact Test.prefixEnds _ _ _ _
  obtain ⟨pick,rt,good⟩ := within v
  exact ⟨pick,rt,fun w same => good w
    ⟨same (.inl none),fun d => same (.inl (some d)),fun i j => same (.inr (i,j))⟩⟩

private theorem protect [Alphabet X] (screen : Screens A c r) (π : X → α)
    (g : Finset (Word β)) (copy : Word X → Word β → Word β)
    (rows : ∀ x, Rows fun w => copy w x) :
    ∃ safe : Word X → Finset (Word β), (∀ x, Test fun w => x ∈ safe w) ∧
      (∀ w, (safe w).card ≤ r) ∧ ∀ w t x, x ∈ g → copy w x <+: A (w.map π ++ t) →
        (copy w x).length < (w.map π).length - c*t.length →
        (∀ z ∈ g, copy w z <+: A (w.map π ++ t) → x.length ≤ z.length → z = x) →
        x ∈ safe w := by
  obtain ⟨keep,test,small,hit⟩ := screen π (g ×ˢ Finset.univ)
    (fun i => i.1.length) (fun w i => copy w i.1) Prod.snd (fun i => rows i.1)
  refine ⟨fun w => (keep w).image Prod.fst,fun x => ?_,
    fun w => Finset.card_image_le.trans (small w),?_⟩
  · refine (Test.any fun b => test (x,b)).congr fun w => ?_
    simp [Finset.mem_image]
  rintro w t x hx ⟨s,eq⟩ short top
  cases s with
  | nil =>
    have len := congrArg List.length eq
    simp only [List.append_nil,advice_len,List.length_append] at len
    omega
  | cons b s =>
    have pre : copy w x ++ [b] <+: A (w.map π ++ t) := ⟨s,by simpa using eq⟩
    apply Finset.mem_image_of_mem _ (a := (x,b))
    refine hit w t (x,b) (Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩) pre
      (by simp only [List.length_append,List.length_singleton];omega) ?_
    rintro ⟨z,a⟩ mem ne le p
    have same := top z (Finset.mem_product.mp mem).1 ((List.prefix_append ..).trans p) le
    subst z
    have both := (List.prefix_append_right_inj _).mp
      (show copy w x ++ [a] <+: copy w x ++ b :: s from eq.symm ▸ p)
    obtain ⟨l,h⟩ := both
    exact ne (by simp [(List.cons.inj h).1])

variable [Alphabet I]

private noncomputable def candidates (c : ℕ) (u : I → Word β) :=
  Finset.univ.image (word (c := c) u)

private theorem candidate {u : I → Word β} {x : Word β} :
    x ∈ candidates c u ↔ Reach c u x := by
  rw [candidates,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,z⟩,_,rfl⟩
    exact ⟨i,List.prefix_append ..,by simp only [word,List.length_append];exact Nat.add_le_add_left z.property _⟩
  rintro ⟨i,⟨z,rfl⟩,le⟩
  rw [List.length_append] at le
  exact ⟨(i,⟨z,by omega⟩),Finset.mem_univ _,rfl⟩

private theorem store {u : I → Word β} {s : Finset (Word β)}
    (source : Word β → Vertex I β c) (lookup : ∀ x ∈ candidates c u, word u (source x) = x)
    (cl : Tree.Closed (candidates c u)) (root : [] ∈ s) (sub : s ⊆ candidates c u)
    (size : 2*s.card ≤ Fintype.card I) :
    ∃ d : Move I β c, Shape (update u d) ∧ ∀ x ∈ s, ∃ i, d i = source x := by
  obtain ⟨t,incl,bound,closed,small⟩ := Tree.close cl sub
  have card : Fintype.card t ≤ Fintype.card I := by rw [Fintype.card_coe];exact small.trans size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  let _ : Nonempty ↥t := ⟨⟨[],incl root⟩⟩
  let get := Function.invFun e
  let d := fun i => source (get i).val
  have value (i) : update u d i = (get i).val := lookup _ (bound (get i).property)
  have any (x) (h : x ∈ t) : ∃ i, (get i).val = x ∧ d i = source x := by
    obtain ⟨i,h⟩ := Function.invFun_surjective e.injective (⟨x,h⟩ : t)
    exact ⟨i,by simp [get,d,h]⟩
  have has (x) (h : x ∈ t) : ∃ i, update u d i = x := by
    obtain ⟨i,eq,_⟩ := any x h
    exact ⟨i,(value i).trans eq⟩
  refine ⟨d,⟨has [] (incl root),fun i j => ?_⟩,fun x h => ?_⟩
  · rw [value,value]
    exact has _ (closed _ (get i).property _ (get j).property)
  obtain ⟨i,_,eq⟩ := any x (incl h)
  exact ⟨i,eq⟩

private theorem possible {u : I → Word β} {p t : Word α}
    (old : Hits A c p u (c+1) t) :
    ∃ i : Vertex I β c, word u i <+: A (p ++ t) ∧ p.length - c*t.length ≤ (word u i).length := by
  obtain ⟨j,pre,len⟩ := old
  let v := (A (p ++ t)).take ((u j).length + (c+1))
  have mem : v ∈ candidates c u := candidate.mpr
    ⟨j,UniformLocal.prefix_of_shorter pre _ (by omega),List.length_take_le ..⟩
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
  refine ⟨i,by rw [eq];exact List.take_prefix ..,?_⟩
  rw [eq,List.length_take,advice_len,List.length_append]
  omega

omit [Alphabet I] in
private theorem recover {v : I → Word β} {s g safe : Finset (Word β)}
    {near : Word β → Finset (Word β)} {copy : Word β → Word β} {y : Word β} {n : ℕ}
    (root : [] ∈ g) (sub : g ⊆ s)
    (grid : ∀ x ∈ g, ∀ z ∈ s, x <+: z → (∀ a ∈ g, a <+: z → a.length ≤ x.length) → z ∈ near x)
    (empty : copy [] = [])
    (order : ∀ a ∈ s, ∀ b ∈ s, copy a <+: copy b ↔ a <+: b)
    (hit : ∀ x ∈ g, copy x <+: y → (copy x).length < n →
      (∀ z ∈ g, copy z <+: y → x.length ≤ z.length → z = x) → x ∈ safe)
    (stored : ∀ x ∈ g ∪ safe.biUnion near, ∃ i, v i = copy x)
    (available : ∃ z ∈ s, copy z <+: y ∧ n ≤ (copy z).length) :
    ∃ i, v i <+: y ∧ n ≤ (v i).length := by
  obtain ⟨z,hz,pre,len⟩ := available
  obtain ⟨x,hx,top⟩ := (g.filter fun a => copy a <+: y).exists_max_image List.length
    ⟨[],Finset.mem_filter.mpr ⟨root,by rw [empty];exact List.nil_prefix⟩⟩
  obtain ⟨mem,p⟩ := Finset.mem_filter.mp hx
  by_cases long : n ≤ (copy x).length
  · obtain ⟨i,eq⟩ := stored x (Finset.mem_union_left _ mem)
    exact ⟨i,eq.symm ▸ p,eq.symm ▸ long⟩
  have yes : x ∈ safe := by
    refine hit x mem p (lt_of_not_ge long) fun a ha q le => ?_
    have ge := top a (Finset.mem_filter.mpr ⟨ha,q⟩)
    rcases List.prefix_or_prefix_of_prefix q p with h|h
    · exact ((order a (sub ha) x (sub mem)).mp h).eq_of_length_le le
    exact (((order x (sub mem) a (sub ha)).mp h).eq_of_length_le ge).symm
  have xz : x <+: z := by
    apply (order x (sub mem) z hz).mp
    exact (List.prefix_or_prefix_of_prefix p pre).resolve_right fun e => long (len.trans e.length_le)
  have close := grid x mem z hz xz fun a ha q =>
    top a (Finset.mem_filter.mpr ⟨ha,((order a (sub ha) z hz).mpr q).trans pre⟩)
  obtain ⟨i,eq⟩ := stored z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,yes,close⟩))
  exact ⟨i,eq.symm ▸ pre,eq.symm ▸ len⟩

private theorem policy {m : ℕ} (screen : Screens A c r) (pos : 0 < m)
    (cap : Fintype.card I * Fintype.card (Piece β c) ≤ m * (r * Tree.width β m + 1))
    (slots : 4 * (r * Tree.width β m + 1) ≤ Fintype.card I) : Policy A c I := by
  classical
  intro X _ π f
  let u := fun (w : Word X) i => w.flatMap (f i)
  change Chooses fun w d => Keeps A c (w.map π) (u w) (update (u w) d)
  apply snapshot c f
  intro v
  by_cases shape : Shape (u v)
  case neg => exact constant default fun _ same prev => (shape (same.1.mp prev)).elim
  let s := candidates c (u v)
  have cl : Tree.Closed s := fun _ a _ b =>
    candidate.mpr (reach_closed shape.2 (candidate.mp a) (candidate.mp b))
  have root : [] ∈ s := by
    obtain ⟨i,e⟩ := shape.1
    exact candidate.mpr ⟨i,by rw [e],by simp⟩
  have size : s.card ≤ m * (r * Tree.width β m + 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ,Fintype.card_prod]
    exact cap
  obtain ⟨g,near,zero,sub,small,inside,width,grid⟩ := Tree.grid cl root pos size
  let src := Function.invFun (word (c := c) (u v))
  have lookup (x) (hx : x ∈ s) : word (u v) (src x) = x := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hx
    exact Function.invFun_eq ⟨i,eq⟩
  let copy := fun w x => word (u w) (src x)
  obtain ⟨safe,tests,few,protects⟩ := protect screen π g copy
    (fun x => Rows.basic (f (src x).1) (src x).2.val)
  apply partition (fun w (x : g) => x.val ∈ safe w) (fun x => tests x.val)
  intro sample
  let keep := g ∪ (safe sample).biUnion near
  have fit : 2*keep.card ≤ Fintype.card I := by
    have extra := (Finset.card_biUnion_le_card_mul (safe sample) near (Tree.width β m)
      (fun x _ => width x)).trans (Nat.mul_le_mul_right _ (few sample))
    have total := Finset.card_union_le g ((safe sample).biUnion near)
    unfold keep
    omega
  have bounds : keep ⊆ s := Finset.union_subset sub
    (Finset.biUnion_subset.mpr (fun x _ => inside x))
  obtain ⟨d,fresh,stored⟩ := store src lookup cl (Finset.mem_union_left _ zero) bounds fit
  refine constant d fun w bits same prev => ⟨(same.2.1 d).mpr fresh,fun t old => ?_⟩
  have order (a) (ha : a ∈ s) (b) (hb : b ∈ s) : copy w a <+: copy w b ↔ a <+: b := by
    rw [show copy w a = word (u w) (src a) from rfl,show copy w b = word (u w) (src b) from rfl,
      same.2.2,lookup a ha,lookup b hb]
  have empty : copy w [] = [] := by
    obtain ⟨i,e⟩ := prev.1
    let j : Vertex I β c := (i,⟨[],by simp⟩)
    have p := (same.2.2 (src []) j).mpr (by rw [lookup [] root];exact List.nil_prefix)
    change copy w [] <+: word (u w) j at p
    simpa [word,j,e] using p
  refine recover (v := update (u w) d) (safe := safe sample) zero sub grid empty order
    (fun x hx a b k => (bits ⟨x,hx⟩).mp (protects w t x hx a b k)) ?_ ?_
  · intro x hx
    obtain ⟨i,eq⟩ := stored x hx
    exact ⟨i,by rw [update,eq];rfl⟩
  obtain ⟨j,pre,len⟩ := possible old
  let x := word (u v) j
  have mem : x ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have sameWord : copy w x = word (u w) j := by
    exact antisymm_of List.IsPrefix
      ((same.2.2 (src x) j).mpr (by rw [lookup x mem]))
      ((same.2.2 j (src x)).mpr (by rw [lookup x mem]))
  exact ⟨x,mem,by rwa [sameWord],by rwa [sameWord]⟩

theorem observable [Alphabet α] (unique : RtBoundedImages 1) (screen : Screens A c r) :
    A.HasObservableMenuAt c := by
  let m := 4 * Fintype.card (Piece β c)
  let h := r * Tree.width β m + 1
  have pos : 0 < m := Nat.mul_pos (by decide) Fintype.card_pos
  let _ : NeZero (4*h) := NeZero.of_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
  have moves : Policy A c (Fin (4*h)) := by
    refine policy screen pos ?_ ?_
    · rw [Fintype.card_fin,Nat.mul_right_comm]
    · rw [Fintype.card_fin]
  exact moves.observable (Test.read_log unique)

end MenuLinks.Screen

variable {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β} {c : ℕ}

/-- At positive slope the recovery does not cost an extra output letter. -/
theorem chunkedAt_iff_closed_and_menu_of_listCover (lists : RtListCover 1) (pos : 0 < c) :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ ∃ K, A.HasPrefixMenu K c := by
  refine ⟨fun h => ⟨h.chunked.closed_and_menu.1,h.prefixMenu⟩,?_⟩
  rintro ⟨⟨cl⟩,K,menu⟩
  obtain ⟨r,screen⟩ := screens lists cl pos menu
  exact (MenuLinks.Screen.observable lists.images screen).chunked cl

theorem chunked_iff_closed_and_menu_of_listCover (lists : RtListCover 1) :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c := by
  refine ⟨IsChunked.closed_and_menu,?_⟩
  rintro ⟨cl,K,c,menu⟩
  exact ((chunkedAt_iff_closed_and_menu_of_listCover lists (Nat.succ_pos c)).mpr
    ⟨cl,K,menu.slack (Nat.le_succ c)⟩).chunked

end CellularAutomata.Advice

namespace CellularAutomata

/-- No width bound in the binary two-prediction claim is assumed. -/
theorem listCover_iff_collapse_and_two :
    RtListCover 1 ↔ ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ∧
      ∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu 2 0 → A.IsChunked :=
  ⟨fun lists => ⟨lists.images.collapse Nat.zero_lt_one Bool,fun _ cl menu =>
    (Advice.chunked_iff_closed_and_menu_of_listCover lists).mpr ⟨⟨cl⟩,2,0,menu⟩⟩,
    fun ⟨collapse,two⟩ => listCover_of_zero_slack collapse two Nat.zero_lt_one⟩

theorem RtSeparatesImages.listCover (sep : RtSeparatesImages) (K : ℕ) : RtListCover K :=
  (listCover_iff_collapse_and_two.mpr ⟨sep.collapse Bool,fun _ cl menu =>
    (Advice.chunked_iff_closed_and_menu_of_separation sep).mpr ⟨⟨cl⟩,2,0,menu⟩⟩).of_unique K

end CellularAutomata
