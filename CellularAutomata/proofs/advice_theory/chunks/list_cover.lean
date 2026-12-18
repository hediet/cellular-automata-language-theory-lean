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
theorem listCover_of_zero_slack {K : ℕ} (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (claim : ∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu (K+1) 0 → A.IsChunked)
    (pos : 0 < K) : RtListCover K := by
  have unique : RtBoundedImages 1 := by
    intro X Y _ _ π L rt bound
    apply boundedImages_of_zero_slack collapse claim _ _ π L rt
    intro p
    obtain ⟨t,size,hit⟩ := bound p
    exact ⟨t,size.trans pos,hit⟩
  intro X Y _ _ π D proj bound
  obtain ⟨Z,_,f,R,test,eq⟩ := proj
  let L : Language Z := {v | R v}
  have same : D = List.map f '' L := Set.ext fun v => iff_of_eq (congrFun eq v)
  subst D
  have rt : L ∈ ℒ (CA_rt Z) := Test.iff_rt.mp test
  have m : ((answer (π ∘ f) L).map (Option.map f)).HasPrefixMenu (K+1) 0 := by
    apply menu_map
    intro p
    obtain ⟨t,size,hit⟩ := bound p
    exact ⟨t,size,fun v hv e => hit _ ⟨v,hv,rfl⟩ (List.map_map.trans e)⟩
  have cl := Advice.rt_closed_compose_rt_closed _ _ (closed (π := π ∘ f) collapse rt).some
    (UniformLocal.letterwise_simulatable (Option.map f)).toRtClosed
  obtain ⟨r,B,sub,check,few⟩ := cover_of_chunked (π := π) (L := L) collapse f
    ((Advice.zero_slack_converse_iff_binary _).mpr claim _ _ _ cl m)
  refine ⟨r,B,fun _ ok => sub ok,check,few,fun T t => unique.of_unique r _ _ π _ ?_ ?_⟩
  · exact Test.iff_rt.mp ((Test.iff_rt.mpr check).conj (Test.iff_rt.mpr t))
  intro p
  obtain ⟨s,le,hit⟩ := few p
  exact ⟨s,le,fun v ok => hit v ok.1⟩

end CellularAutomata
