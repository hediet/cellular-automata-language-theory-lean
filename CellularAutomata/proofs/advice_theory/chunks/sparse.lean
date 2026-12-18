import CellularAutomata.proofs.advice_theory.chunks.bounded_images
import CellularAutomata.proofs.advice_theory.chunks.converse

/-!
# Prefix menus with sparse continuation tests

First forget only the letters of a suffix, retaining its length. A
constant bound per length suffices for this projection. Test the possible
lengths by inspecting prefixes of a single padded word. The subsequent
choice of a history has just one witness, by minimality at every prefix.

No representative needs to be supplied to the machine. The assumption
on projections is `RtBoundedImages 1`, not separation of arbitrary images.
-/

namespace CellularAutomata

open MenuTests MenuLanguage

namespace MenuTests

variable {X Y D : Type} {R : Word (X ⊕ Y) → Prop} {B : ℕ}

def SparseSuffixes (R : Word (X ⊕ Y) → Prop) (B : ℕ) :=
  ∀ (p : Word X) (n : ℕ), ∃ t : Finset (Word Y), t.card ≤ B ∧
    ∀ s, s.length = n → R (p.map Sum.inl ++ s.map Sum.inr) → s ∈ t

open Chunks.PackedCopy

private theorem padded_prefix (p q : Word X) (k n : ℕ) (pos : 0 < k)
    (h : q.map some ++ List.replicate k none <+: p.map some ++ List.replicate n none) :
    q = p ∧ k ≤ n := by
  have len := h.length_le
  simp only [List.length_append,List.length_map,List.length_replicate] at len
  rw [List.prefix_iff_eq_take,List.length_append,List.length_map,List.length_replicate,
    List.take_append,List.take_replicate,← List.map_take] at h
  have eq := congrArg erase h
  rw [erase_padded,erase_padded] at eq
  have size := congrArg List.length eq
  rw [List.length_take] at size
  exact ⟨eq.trans (List.take_of_length_le (by omega)),by omega⟩

variable [Alphabet X] [Alphabet Y] [Alphabet D]

theorem Test.boundedShortSuffix (unique : RtBoundedImages 1) (test : Test R)
    (bound : SparseSuffixes R B) :
    Test fun p => ∃ s : Word Y, s.length ≤ p.length ∧ R (p.map Sum.inl ++ s.map Sum.inr) := by
  let π := Sum.elim some (fun _ : Y => (none : Option X))
  let L : Language (X ⊕ Y) := {z | Ordered z ∧ R z}
  have image (p : Word X) (s : Word Y) :
      (p.map Sum.inl ++ s.map Sum.inr).map π = p.map some ++ List.replicate s.length none := by
    simp [π,List.map_map,Function.comp_def,List.map_const']
  have fibers : BoundedFibers π L B := by
    intro w
    obtain ⟨t,size,hit⟩ := bound (erase w) (w.length - (erase w).length)
    refine ⟨t.image (fun s => (erase w).map Sum.inl ++ s.map Sum.inr),
      Finset.card_image_le.trans size,?_⟩
    rintro _ ⟨⟨p,s,rfl⟩,ok⟩ rfl
    simp only [image,erase_padded,List.length_append,List.length_map,List.length_replicate,
      Nat.add_sub_cancel_left] at hit ⊢
    exact Finset.mem_image_of_mem _ (hit s rfl ok)
  have proj := Test.iff_rt.mpr (unique.of_unique B _ _ π L (Test.iff_rt.mp (ordered.conj test))
    fibers)
  have search := ((proj.conj (Test.marked Option.isNone)).somePrefix.packed.pull
    (Prod.snd : Tape X → _)).read (copy_closed (unique.collapse Nat.zero_lt_one Bool) X).some
  refine ((test.pull Sum.inl).disj search).congr fun p => ?_
  rw [valid_copy,advice_len,copy,Advice.zip_apply,Advice.identity_apply,List.map_fst_zip (by simp)]
  constructor
  · rintro (ok | ⟨_,pre,_,⟨_,⟨⟨q,s,rfl⟩,ok⟩,rfl⟩,x,hx,blank⟩)
    · exact ⟨[],by simp,by simpa⟩
    rw [image] at pre hx
    have pos : 0 < s.length := by
      rcases List.mem_append.mp hx with h|h
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        contradiction
      exact Nat.pos_of_ne_zero (List.mem_replicate.mp h).1
    obtain ⟨rfl,le⟩ := padded_prefix p q _ _ pos pre
    exact ⟨s,le,ok⟩
  rintro ⟨s,len,ok⟩
  by_cases e : s = []
  · exact .inl (by simpa [e] using ok)
  right
  refine ⟨p.map some ++ List.replicate s.length none,⟨List.replicate (p.length-s.length) none,
    by simp [List.replicate_append_replicate,Nat.add_sub_of_le len]⟩,by simp [e],
    ⟨_,⟨⟨p,s,rfl⟩,ok⟩,image p s⟩,none,by simp [e],rfl⟩

omit [Alphabet Y] in
theorem Test.read_log (unique : RtBoundedImages 1) (log : Word X → Word (X × D))
    (letters : ∀ w, (log w).map Prod.fst = w) (graph : Test fun t => log (t.map Prod.fst) = t)
    (Q : Word (X × D) → Prop) (test : Test Q) : Test fun w => Q (log w) := by
  have one : BoundedFibers Prod.fst {t | log (t.map Prod.fst) = t ∧ Q t} 1 := by
    refine fun w => ⟨{log w},by simp,?_⟩
    rintro t ⟨eq,_⟩ rfl
    exact Finset.mem_singleton.mpr eq.symm
  refine (iff_rt.mpr (unique _ _ _ _ (iff_rt.mp (graph.conj test)) one)).congr fun w => ?_
  constructor
  · rintro ⟨t,⟨eq,hit⟩,rfl⟩
    rwa [eq]
  · exact fun hit => ⟨_,⟨by rw [letters],hit⟩,letters w⟩

end MenuTests

namespace Advice

variable {α β I : Type} {A : Advice α β} {K c : ℕ}

/-- For each short continuation, a no-longer one gives the same answer
on the prefix. A single RT language admits a bounded number of such
representatives per prefix and length, not necessarily in total. -/
def HasSparseFutures (A : Advice α β) :=
  ∃ (B : ℕ) (R : Word (α ⊕ α) → Prop), Test R ∧ SparseSuffixes R B ∧
    ∀ p s, s.length ≤ p.length → ∃ t, t.length ≤ s.length ∧
      R (p.map Sum.inl ++ t.map Sum.inr) ∧ rel_repr A p t = rel_repr A p s

theorem HasSparseFutures.of_length [Alphabet α]
    (h : ∀ p s t, s.length = t.length → rel_repr A p s = rel_repr A p t) :
    A.HasSparseFutures := by
  let mark := Sum.elim (fun _ : α => false) (fun x : α => decide (x ≠ default))
  have spec (p s : Word α) :
      (¬∃ x ∈ p.map Sum.inl ++ s.map Sum.inr, mark x) ↔ ∀ x ∈ s, x = default := by
    simp [mark]
  refine ⟨1,_,(Test.marked mark).neg,fun p n => ⟨{List.replicate n default},by simp,?_⟩,
    fun p s _ => ⟨List.replicate s.length default,by simp,(spec _ _).mpr (by simp),h _ _ _ (by simp)⟩⟩
  rintro s rfl ok
  exact Finset.mem_singleton.mpr (List.eq_replicate_of_mem ((spec _ _).mp ok))

theorem HasSparseFutures.unary [Alphabet α] [Subsingleton α] (A : Advice α β) :
    A.HasSparseFutures := by
  apply of_length
  intro p s t len
  rw [List.ext_getElem len (fun _ _ _ => Subsingleton.elim ..)]

namespace MenuLinks

variable [Alphabet α] [Alphabet β] [Alphabet I]

private def ShortReady (A : Advice α β) (c : ℕ) (p : Word α) (u : I → Word β) :=
  (∀ i, (u i).length ≤ p.length) ∧ Ready A c p u

omit [Alphabet α] [Alphabet I] in
private theorem fork_take (x y : Word β) (n : ℕ) :
    (fork x y).take n = fork (x.take n) (y.take n) := by
  induction x generalizing y n with
  | nil => simp [fork]
  | cons x xs ih =>
    cases y with
    | nil => cases n <;> simp [fork]
    | cons y ys => by_cases e : x = y <;> cases n <;> simp [fork,e,ih]

omit [Alphabet α] [Alphabet I] in
private theorem advance_short (menu : A.HasPrefixMenu K c) (p : Word α) (a : α)
    (u : Slot K → Word β) (prev : ShortReady A c p u) :
    ∃ d : Move (Slot K) β c, ShortReady A c (p ++ [a]) (update u d) := by
  obtain ⟨d,⟨i,empty⟩,forks,hit⟩ := advance_ready menu p a u prev.2
  let n := (p ++ [a]).length
  let clip : Move (Slot K) β c := fun j =>
    ((d j).1,⟨(d j).2.val.take (n - (u (d j).1).length),
      (List.length_take_le' ..).trans (d j).2.property⟩)
  have eq (j) : update u clip j = (update u d j).take n := by
    rw [update,update,List.take_append,List.take_of_length_le
      ((prev.1 (d j).1).trans (by simp [n]))]
  refine ⟨clip,fun j => by rw [eq];exact List.length_take_le ..,
    ⟨i,by rw [eq,empty,List.take_nil]⟩,fun j k => ?_,fun s => ?_⟩
  · obtain ⟨l,e⟩ := forks j k
    exact ⟨l,by rw [eq,eq,eq,e,fork_take]⟩
  obtain ⟨j,pre,len⟩ := hit s
  refine ⟨j,by rw [eq];exact (List.take_prefix ..).trans pre,?_⟩
  rw [eq,List.length_take]
  exact le_min (Nat.sub_le ..) len

attribute [local instance] pieceAlphabet

set_option synthInstance.maxSize 512 in
private theorem ready_test (unique : RtBoundedImages 1) (sparse : A.HasSparseFutures)
    (cl : A.rt_closed) (pos : 0 < c) :
    Test fun t : Word (α × Move I β c) => ShortReady A c (t.map Prod.fst) (play t) := by
  apply test_play (P := ShortReady A c)
  obtain ⟨B,R,test,bound,cover⟩ := sparse
  let X := α × (I → Piece β c)
  let f := fun i (x : X) => (x.2 i).val
  have size (i) : Test fun w : Word X => (w.flatMap (f i)).length ≤ (w.map Prod.fst).length := by
    refine (Test.isPrefix (fun x => (f i x).map (fun _ => ())) (fun _ => [()])).congr fun w => ?_
    rw [← List.map_flatMap,← List.map_eq_flatMap]
    simp [List.map_const',List.prefix_replicate_iff]
  have shape := shape_test f (fun _ => [])
  obtain ⟨H,check,hit⟩ := hits_test cl c 0 Prod.fst f (fun _ => [])
  simp only [List.append_nil] at shape hit
  let lift := Sum.map (Prod.fst : X → α) (id : α → α)
  have tagged (w : Word X) (s : Word α) :
      (w.map Sum.inl ++ s.map Sum.inr).map lift = (w.map Prod.fst).map Sum.inl ++ s.map Sum.inr :=
    by simp [lift,List.map_map,Function.comp_def]
  have bad := (test.pull lift).conj check.neg
  have few : SparseSuffixes (fun z => R (z.map lift) ∧ ¬ H z) B := by
    intro w n
    obtain ⟨t,le,mem⟩ := bound (w.map Prod.fst) n
    exact ⟨t,le,fun s e ok => mem s e (by rw [← tagged];exact ok.1)⟩
  refine ((Test.all size).conj (shape.conj (bad.boundedShortSuffix unique few).neg)).congr ?_
  intro w
  simp only [ShortReady,ready_iff pos,Shape,tagged,hit,Hits,Nat.add_zero,List.length_map,f]
  refine and_congr_right fun le => ?_
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro no s len
    obtain ⟨t,lt,ok,same⟩ := cover (w.map Prod.fst) s (by simpa using len)
    obtain ⟨i,pre,long⟩ := not_not.mp (fun fail => no ⟨t,lt.trans len,ok,fail⟩)
    have sub := UniformLocal.prefix_of_shorter pre (w.map Prod.fst).length (by simpa using le i)
    unfold rel_repr at same
    rw [same] at sub
    exact ⟨i,sub.trans (List.take_prefix ..),
      (Nat.sub_le_sub_left (Nat.mul_le_mul_left c lt) _).trans long⟩
  rintro all ⟨s,len,_,fail⟩
  exact fail (all s len)

omit [Alphabet I] in
theorem observable_of_sparse (unique : RtBoundedImages 1) (sparse : A.HasSparseFutures)
    (cl : A.rt_closed) (pos : 0 < c) (menu : A.HasPrefixMenu K c) : A.HasObservableMenuAt c := by
  let P := fun t : Word (α × Move (Slot K) β c) => ShortReady A c (t.map Prod.fst) (play t)
  have test : Test P := ready_test unique sparse cl pos
  have nil : P [] := ⟨fun _ => le_rfl,⟨none,rfl⟩,fun _ _ => ⟨none,rfl⟩,
    fun _ => ⟨none,List.nil_prefix,by simp⟩⟩
  have extend (t) (h : P t) (a) : ∃ d, P (t ++ [(a,d)]) := by
    obtain ⟨d,next⟩ := advance_short menu _ a _ h
    exact ⟨d,by unfold P;rw [List.map_append,play_snoc];exact next⟩
  obtain ⟨log,key,first,live,letters,step,tests⟩ :=
    test.select_with (Test.read_log unique) nil extend
  refine observable_of_log log key first step tests fun w => ?_
  have ready := (live w).2
  rwa [letters] at ready

end MenuLinks

variable [Alphabet α] [Alphabet β]

theorem HasSparseFutures.chunkedAt_iff (sparse : A.HasSparseFutures)
    (unique : RtBoundedImages 1) (pos : 0 < c) :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ ∃ K, A.HasPrefixMenu K c := by
  refine ⟨fun h => ⟨h.chunked.closed_and_menu.1,h.prefixMenu⟩,?_⟩
  rintro ⟨⟨cl⟩,K,menu⟩
  exact (MenuLinks.observable_of_sparse unique sparse cl pos menu).chunked cl

theorem HasSparseFutures.chunked_iff (sparse : A.HasSparseFutures) (unique : RtBoundedImages 1) :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c := by
  refine ⟨IsChunked.closed_and_menu,?_⟩
  rintro ⟨closed,K,c,menu⟩
  exact ((sparse.chunkedAt_iff unique (Nat.succ_pos c)).mpr
    ⟨closed,K,menu.slack (Nat.le_succ c)⟩).chunked

/-- Recognize a representative by decoding it back from its own visible
answer. A zero-slack menu bounds the number of such fixed points even
though it need not identify any of the correct ones. -/
theorem HasSparseFutures.of_replay (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (cl : A.rt_closed) (menu : A.HasPrefixMenu K 0) [Fintype I] (decode : I → β → α)
    (replay : ∀ p s : Word α, s.length ≤ p.length → ∃ i,
      rel_repr A p (((A (p ++ s)).take s.length).reverse.map (decode i)) = rel_repr A p s) :
    A.HasSparseFutures := by
  let candidate (i : I) (n : ℕ) (v : Word β) := (v.take n).reverse.map (decode i)
  obtain ⟨R,test,spec⟩ : ∃ R : Word (α ⊕ α) → Prop, Test R ∧ ∀ p s : Word α,
      R (p.map Sum.inl ++ s.map Sum.inr) ↔
        s.length ≤ p.length ∧ ∃ i, s = candidate i s.length (A (p ++ s)) := by
    let src := Sum.elim (id : α → α) (id : α → α)
    let tail := Sum.elim (fun _ : α => ([] : Word α)) (fun a : α => [a])
    let l := Sum.elim (fun _ : α => [()]) (fun _ : α => [])
    let r := Sum.elim (fun _ : α => []) (fun _ : α => [()])
    have rev : (Advice.rev (α ⊕ α)).rt_closed := fun σ _ f =>
      (weak_rt_closed_of_isNTimeAdvice _ (Separation.reverseAtN.lift f)
        (Separation.collapse_of_binary collapse σ)).some
    have lift : (A.lift src).rt_closed := rt_closed_compose_rt_closed _ A
      (UniformLocal.letterwise_simulatable src).toRtClosed cl
    let D := (Advice.rev _).zip (A.lift src)
    have both : D.rt_closed := rt_closed_zip _ _ rev lift
    have check := Test.any fun i =>
      (Test.isPrefix (fun x => tail x.1) (fun x => [decode i x.2])).read both
    refine ⟨_,(Test.isPrefix r l).conj check,fun p s => and_congr ?_ (exists_congr fun i => ?_)⟩
    · have empty (v : Word α) : v.flatMap (fun _ => ([] : Word Unit)) = [] := by simp
      simp [r,l,List.flatMap_map,← List.map_eq_flatMap,List.map_const',empty,List.prefix_replicate_iff]
    unfold D candidate
    rw [← List.flatMap_map Prod.fst tail,← List.flatMap_map Prod.snd (fun b => [decode i b]),
      ← List.map_eq_flatMap,zip_apply,List.map_fst_zip (by simp),List.map_snd_zip (by simp)]
    simp only [Advice.rev,Advice.lift,List.reverse_append,← List.map_reverse,
      List.flatMap_append,List.flatMap_map,tail,src,List.map_append,List.map_map,Function.comp_def,
      Sum.elim_inl,Sum.elim_inr,id_eq,List.map_id',List.flatMap_singleton']
    rw [show p.reverse.flatMap (fun _ => ([] : Word α)) = [] by simp,List.append_nil,
      List.prefix_iff_eq_take,List.length_reverse,← List.map_take]
    exact ⟨fun eq => by rw [List.map_reverse,← eq,List.reverse_reverse],
      fun eq => by simpa [List.map_reverse] using congrArg List.reverse eq⟩
  refine ⟨K * Fintype.card I,R,test,fun p n => ?_,fun p s short => ?_⟩
  · obtain ⟨m,size,hit⟩ := menu p
    refine ⟨(m ×ˢ Finset.univ).image (fun x => candidate x.2 n x.1),
      Finset.card_image_le.trans (by rw [Finset.card_product,Finset.card_univ]
                                     exact Nat.mul_le_mul_right _ size),?_⟩
    rintro s rfl ok
    obtain ⟨le,i,eq⟩ := (spec p s).mp ok
    obtain ⟨v,mem,⟨z,e⟩,len⟩ := hit s
    refine Finset.mem_image.mpr ⟨(v,i),Finset.mem_product.mpr ⟨mem,Finset.mem_univ i⟩,?_⟩
    simp only [Nat.zero_mul,Nat.sub_zero] at len
    unfold candidate at eq
    rw [← e,List.take_append_of_le_length (le.trans len)] at eq
    exact eq.symm
  obtain ⟨i,eq⟩ := replay p s short
  let t := candidate i s.length (A (p ++ s))
  have len : t.length = s.length := by simp [t,candidate]
  refine ⟨t,len.le,(spec p t).mpr ⟨len.le.trans short,i,?_⟩,eq⟩
  have same := congrArg (List.take s.length) eq
  simp only [rel_repr,List.take_take,min_eq_left short] at same
  unfold candidate
  rw [len,same]

end Advice

open MenuLanguage.Certificate in
/-- Under binary collapse even two exact forecasts in this restricted
class would give unique-witness projection. -/
theorem unique_images_of_sparse_two (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (claim : ∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β),
      A.HasSparseFutures → A.rt_closed → A.HasPrefixMenu 2 0 → A.IsChunked) :
    RtBoundedImages 1 := by
  intro X Y _ _ π L rt bound
  have cl := (closed (π := π) collapse rt).some
  obtain ⟨decode,ok⟩ := replay π L
  have sparse := Advice.HasSparseFutures.of_replay collapse cl (menu bound) decode
    (fun p s _ => ok p s)
  exact image_of_chunked collapse rt (claim _ _ _ sparse cl (menu bound))

theorem unique_images_iff_sparse_menu (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    RtBoundedImages 1 ↔
      ∀ (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β), A.HasSparseFutures →
        (A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c) :=
  ⟨fun unique _ _ _ _ _ sparse => sparse.chunked_iff unique,fun claim =>
    unique_images_of_sparse_two collapse fun _ _ _ _ A sparse cl menu =>
      (claim _ _ A sparse).mpr ⟨⟨cl⟩,2,0,menu⟩⟩

end CellularAutomata
