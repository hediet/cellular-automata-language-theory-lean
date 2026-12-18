import CellularAutomata.proofs.advice_theory.chunks.bounded_images

/-!
# Bounded lists for projected relations

In a projected relation, different certificates may give the **same**
answer. A list cover need not decide which answers are genuine. It must
be an RT superlanguage with bounded fibers, still admitting RT tests
after forgetting the answer. Unlike `RtBoundedImages`, the bound here
counts answers *after* the auxiliary certificate has been erased.
-/

namespace CellularAutomata

open MenuTests MenuLanguage Chunks.PackedCopy

def RtListCover (K : ℕ) : Prop :=
  ∀ (X Y : Type) [Alphabet X] [Alphabet Y] (π : X → Y) (L : Language X),
    Projected (· ∈ L) → BoundedFibers π L K →
    ∃ (r : ℕ) (D : Language X), (∀ v ∈ L, v ∈ D) ∧ D ∈ ℒ (CA_rt X) ∧
      BoundedFibers π D r ∧ ImagesIn π D (ℒ (CA_rt Y))

theorem RtListCover.images {K : ℕ} (lists : RtListCover K) : RtBoundedImages K := by
  intro X Y _ _ π L rt bound
  obtain ⟨_,D,sub,_,_,read⟩ := lists X Y π L (.of_test (Test.iff_rt.mpr rt)) bound
  have eq : (D ∩ L : Set (Word X)) = L :=
    Set.inter_eq_self_of_subset_right (fun v => sub v)
  simpa only [eq] using read L rt

private theorem images_of_bounded (unique : RtBoundedImages 1)
    {X Y : Type} [Alphabet X] [Alphabet Y] {π : X → Y} {D : Language X} {r : ℕ}
    (rt : D ∈ ℒ (CA_rt X)) (few : BoundedFibers π D r) : ImagesIn π D (ℒ (CA_rt Y)) := by
  intro T t
  refine unique.of_unique r _ _ π _ ?_ ?_
  · exact Test.iff_rt.mp ((Test.iff_rt.mpr rt).conj (Test.iff_rt.mpr t))
  intro p
  obtain ⟨s,le,hit⟩ := few p
  exact ⟨s,le,fun v ok => hit v ok.1⟩

private theorem has_smaller {X Y : Type} [Alphabet X] [Alphabet Y] (π : X → Y)
    {P : Word X → Prop} (proj : Projected P) {rank : Word X → Word (Fin (Fintype.card X))}
    (cmp : Test fun z : Word (X × X) => rank (z.map Prod.snd) < rank (z.map Prod.fst)) :
    Projected fun w => ∃ u, P u ∧ u.map π = w.map π ∧ rank u < rank w := by
  obtain ⟨Z,_,f,R,t,rfl⟩ := proj
  let pair := Prod.map (id : X → X) f
  have eq : Test fun z : Word (X × Z) =>
      ((z.map Prod.snd).map f).map π = (z.map Prod.fst).map π := by
    simp only [List.map_map]
    simp only [List.map_eq_flatMap]
    exact Test.equal _ _
  refine (((t.pull Prod.snd).conj (eq.conj (cmp.pull pair))).project Prod.fst).congr ?_
  intro w
  have left (z : Word (X × Z)) : (z.map pair).map Prod.fst = z.map Prod.fst :=
    List.map_map
  have right (z : Word (X × Z)) : (z.map pair).map Prod.snd = (z.map Prod.snd).map f := by
    rw [List.map_map,List.map_map]
    rfl
  simp only [left,right]
  constructor
  · rintro ⟨z,⟨ok,same,lt⟩,rfl⟩
    exact ⟨_,⟨_,ok,rfl⟩,same,lt⟩
  rintro ⟨_,⟨v,ok,rfl⟩,same,lt⟩
  have len : v.length = w.length := by simpa using congrArg List.length same
  refine ⟨w ⨂ v,?_⟩
  rw [List.map_fst_zip len.ge,List.map_snd_zip len.le]
  exact ⟨⟨ok,same,lt⟩,rfl⟩

/-- Cover the nonminimum answers first. Removing even a *superset* of
them leaves at most one answer, and the removal is an RT test. -/
theorem RtListCover.of_unique (lists : RtListCover 1) (K : ℕ) : RtListCover K := by
  induction K with
  | zero =>
    intro X Y _ _ π L proj bound
    apply lists _ _ π L proj
    intro w
    obtain ⟨t,size,hit⟩ := bound w
    exact ⟨t,size.trans (Nat.zero_le _),hit⟩
  | succ K ih =>
    intro X Y _ _ π L proj bound
    classical
    obtain ⟨rank,inj,cmp⟩ := wordOrder X
    let rest : Language X := {w | w ∈ L ∧ ∃ u ∈ L, u.map π = w.map π ∧ rank u < rank w}
    have few : BoundedFibers π rest K := by
      intro p
      obtain ⟨t,size,hit⟩ := bound p
      by_cases live : t.Nonempty
      · obtain ⟨v,hv,lo⟩ := t.exists_min_image rank live
        refine ⟨t.erase v,Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hv).trans_le size),?_⟩
        rintro w ⟨ok,u,yes,same,lt⟩ rfl
        exact Finset.mem_erase.mpr ⟨by
          rintro rfl
          exact not_lt.mpr (lo _ (hit u yes same)) lt,hit w ok rfl⟩
      exact ⟨∅,by simp,fun v ok eq => (live ⟨v,hit v ok.1 eq⟩).elim⟩
    obtain ⟨r,B,sub,rt,fewB,_⟩ := ih _ _ π rest (proj.conj (has_smaller π proj cmp)) few
    let first : Language X := {w | w ∈ L ∧ w ∉ B}
    have one : BoundedFibers π first 1 := by
      intro p
      by_cases live : p ∈ List.map π '' first
      · obtain ⟨v,⟨yes,no⟩,rfl⟩ := live
        refine ⟨{v},by simp,?_⟩
        rintro w ⟨ok,out⟩ same
        exact Finset.mem_singleton.mpr (inj (le_antisymm
          (not_lt.mp fun lt => out (sub w ⟨ok,v,yes,same.symm,lt⟩))
          (not_lt.mp fun lt => no (sub v ⟨yes,w,ok,same,lt⟩))))
      exact ⟨∅,by simp,fun v ok eq => (live ⟨v,ok,eq⟩).elim⟩
    obtain ⟨s,D,cover,test,fewD,_⟩ := lists _ _ π first
      (proj.conj (.of_test (Test.iff_rt.mpr rt).neg)) one
    let both : Language X := {v | v ∈ B ∨ v ∈ D}
    have check : both ∈ ℒ (CA_rt X) :=
      Test.iff_rt.mp ((Test.iff_rt.mpr rt).disj (Test.iff_rt.mpr test))
    have count : BoundedFibers π both (r+s) := by
      intro p
      obtain ⟨a,sa,ha⟩ := fewB p
      obtain ⟨b,sb,hb⟩ := fewD p
      refine ⟨a ∪ b,(Finset.card_union_le ..).trans (Nat.add_le_add sa sb),?_⟩
      exact fun v ok eq => Finset.mem_union.mpr (Or.imp (fun h => ha v h eq) (fun h => hb v h eq) ok)
    exact ⟨_,both,fun w ok => or_iff_not_imp_left.mpr fun no => cover w ⟨ok,no⟩,
      check,count,images_of_bounded lists.images check count⟩

namespace MenuLanguage.Certificate

variable {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]
  {π : X → Y} {L : Language Z} {K : ℕ}

private theorem test_guess (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) (k : ℕ)
    {g : Word (Input Z Y) → Word (Option X)} (guess : Chunks.Guess g) :
    Test fun w : Word X => erase (g (front Z (w.map π) (k*w.length))) = w := by
  let lift := fun a : Input Z X => (a.1.map π,a.2)
  obtain ⟨T,_,B,cl,f,eq⟩ := guess.closedExpansion
  have check : Test fun v : Word (Input Z X) =>
      erase (g (v.map lift)) = erase (v.map Prod.fst) := by
    obtain ⟨C,test⟩ := Test.equal (fun a : Input Z X × T => erase (f a.2))
      (fun a => a.1.1.toList)
    let e := cl (Input Z X) lift
    refine ⟨e.map C,fun v => ?_⟩
    rw [e.spec]
    change (B.lift lift).retainInput v ∈ C.L ↔ _
    rw [test]
    dsimp only
    rw [← List.flatMap_map Prod.snd (fun a => erase (f a)),
      ← List.flatMap_map Prod.fst (fun a : Input Z X => a.1.toList),
      Advice.retainInput_snd,Advice.retainInput_fst,← eq]
    simp only [Advice.lift,erase,List.flatMap_assoc,List.flatMap_map]
  refine (unpad collapse check k).congr fun w => ?_
  have same : (front Z w (k*w.length)).map lift = front Z (w.map π) (k*w.length) := by
    simp [front,lift,List.map_map,Function.comp_def]
  have raw : erase ((front Z w (k*w.length)).map Prod.fst) = w := by
    simpa [front,List.map_map,Function.comp_def] using erase_padded w (k*w.length)
  rw [same,raw]

theorem cover_of_chunked (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (f : Z → X) (h : ((answer (π ∘ f) L).map (Option.map f)).IsChunked) :
    ∃ (r : ℕ) (D : Language X), List.map f '' L ⊆ D ∧ D ∈ ℒ (CA_rt X) ∧
      BoundedFibers π D r := by
  obtain ⟨c,hc⟩ := Advice.isChunked_iff_exists_chunkedAt.mp h
  obtain ⟨I,_,u,links,guesses⟩ := hc.observableMenu.guesses
    (Advice.rt_closed_implies_weak_rt_closed h.closed_and_menu.1.some)
  let k := 2*c+1
  let read := fun p : Word Y => fun i => erase (u (front Z p (k*p.length)) i)
  let D : Language X := {w | ∃ i, read (w.map π) i = w}
  refine ⟨Fintype.card I,D,?_,Test.iff_rt.mp (Test.any fun i =>
    (test_guess (π := π) collapse k (guesses i).guess).congr fun w =>
      by simp only [read,List.length_map]),?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    let p := (v.map f).map π
    let w := front Z p (k*p.length)
    let s := suffix Y v
    obtain ⟨i,pre,long⟩ := links.cover w s
    have enough : p.length + v.length ≤ w.length - c*s.length := by
      simp only [p,w,s,front,suffix,List.length_append,List.length_map,List.length_replicate,
        List.length_reverse,k,add_mul,one_mul,mul_add,mul_assoc]
      omega
    exact ⟨i,recover_map f v p _ hv List.map_map.symm pre (enough.trans long)⟩
  · intro p
    refine ⟨Finset.univ.image (read p),Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
    rintro v ⟨i,e⟩ rfl
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩

end MenuLanguage.Certificate

open MenuLanguage.Certificate in
theorem listCover_of_live (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (claim : ∀ A : Advice Bool Bool, A.rt_closed → A.HasLiveMenu false 0 → A.IsChunked) :
    RtListCover 1 := by
  have all := Advice.live_converse_iff_binary.mpr claim
  have unique : RtBoundedImages 1 := by
    intro X Y _ _ π L rt bound
    exact image_of_chunked collapse rt (all _ _ _ none (closed collapse rt).some (live_menu bound))
  intro X Y _ _ π D proj bound
  obtain ⟨Z,_,f,R,test,eq⟩ := proj
  let L : Language Z := {v | R v}
  have same : D = List.map f '' L := Set.ext fun v => iff_of_eq (congrFun eq v)
  subst D
  have rt : L ∈ ℒ (CA_rt Z) := Test.iff_rt.mp test
  have m : ((answer (π ∘ f) L).map (Option.map f)).HasLiveMenu none 0 := by
    apply live_menu_map
    intro p
    obtain ⟨t,size,hit⟩ := bound p
    exact ⟨t,size,fun v hv e => hit _ ⟨v,hv,rfl⟩ (List.map_map.trans e)⟩
  have cl := Advice.rt_closed_compose_rt_closed _ _ (closed (π := π ∘ f) collapse rt).some
    (UniformLocal.letterwise_simulatable (Option.map f)).toRtClosed
  obtain ⟨r,B,sub,check,few⟩ := cover_of_chunked (π := π) (L := L) collapse f (all _ _ _ none cl m)
  exact ⟨r,B,fun _ ok => sub ok,check,few,images_of_bounded unique check few⟩

theorem listCover_of_zero_slack {K : ℕ} (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (claim : ∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu (K+1) 0 → A.IsChunked)
    (pos : 0 < K) : RtListCover K := by
  refine RtListCover.of_unique (listCover_of_live collapse ?_) K
  intro A cl menu
  refine claim A cl fun p => ?_
  obtain ⟨m,size,hit⟩ := menu.prefixMenu p
  exact ⟨m,size.trans (by omega),hit⟩

end CellularAutomata
