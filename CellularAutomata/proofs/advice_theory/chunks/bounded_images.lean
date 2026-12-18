import Mathlib.Data.List.Lex
import CellularAutomata.proofs.advice_theory.chunks.binary_menu
import CellularAutomata.proofs.advice_theory.chunks.images
import CellularAutomata.proofs.advice_theory.chunks.inverse
import CellularAutomata.proofs.advice_theory.chunks.packed_iff

/-!
# A consequence of the zero-slack converse

Given a letter projection `π` on an RT language `L`, let a suffix
supply a proposed preimage `v` of `p`. Reverse the suffix track so that
the answer begins with `|p|` blanks, followed by `v` if the check passes.
Only after seeing the end of `p` can a nonblank answer appear. Thus a
fiber bound `K` gives `K+1` predictions, counting the blank answer.

If the advice has chunks of width `c+1`, insert `(2*c+1)*|p|` blanks
before the suffix. At this cut one of the predictions already contains
the entire certificate. An RT test on the pieces verifies it. The
collapse hypothesis supplies both the reversal track and the removal
of this linear padding; no direct-image closure is assumed.
-/

namespace CellularAutomata

open MenuLanguage MenuTests Chunks.PackedCopy

def RtBoundedImages (K : ℕ) : Prop :=
  ∀ (X Y : Type) [Alphabet X] [Alphabet Y] (π : X → Y) (L : Language X),
    L ∈ ℒ (CA_rt X) → BoundedFibers π L K → List.map π '' L ∈ ℒ (CA_rt Y)

private theorem RtBoundedImages.eliminate {K : ℕ} (images : RtBoundedImages K) (pos : 0 < K)
    {α β : Type} [Alphabet α] [Alphabet β] (A : Advice α β)
    {P : Word (α × β) → Prop} (test : Test P) (valid : ∀ w, P (A.retainInput w))
    (only : ∀ v, P v → A.retainInput (v.map Prod.fst) = v) : Nonempty A.weak_rt_closed := by
  have check (C : CA_rt (α × β)) : Test fun w => A.retainInput w ∈ C.L := by
    let L : Language (α × β) := {v | P v ∧ v ∈ C.L}
    have bound : BoundedFibers Prod.fst L K := by
      refine fun w => ⟨{A.retainInput w},by simpa,?_⟩
      rintro v ⟨ok,_⟩ rfl
      exact Finset.mem_singleton.mpr (only v ok).symm
    have rt : L ∈ ℒ (CA_rt (α × β)) := Test.iff_rt.mp (test.conj ⟨C,fun _ => Iff.rfl⟩)
    refine (Test.iff_rt.mpr (images _ _ _ _ rt bound)).congr fun w => ?_
    constructor
    · rintro ⟨v,⟨ok,yes⟩,rfl⟩
      rwa [only v ok]
    · exact fun yes => ⟨_,⟨valid w,yes⟩,Advice.retainInput_fst A w⟩
  choose D spec using check
  exact ⟨D,fun C => Set.ext (spec C)⟩

/-- Even a unique certificate suffices to eliminate the compression track. -/
theorem RtBoundedImages.collapse {K : ℕ} (images : RtBoundedImages K) (pos : 0 < K)
    (α : Type) [Alphabet α] : ℒ (CA_rt α) = ℒ (CA_lt α) :=
  ca_rt_eq_ca_lt_of_compress2_weak_rt_closed
    (images.eliminate pos _ valid_rt valid_copy (fun _ => valid_eq))

/-- Compare from the right to use just one bit of state. -/
theorem MenuLanguage.wordOrder (X : Type) [Alphabet X] :
    ∃ rank : Word X → Word (Fin (Fintype.card X)), Function.Injective rank ∧
      Test fun z : Word (X × X) => rank (z.map Prod.snd) < rank (z.map Prod.fst) := by
  let e := Fintype.equivFin X
  let rank := fun w : Word X => (w.map e).reverse
  refine ⟨rank,fun _ _ h => List.map_injective_iff.mpr e.injective (List.reverse_injective h),?_⟩
  let step := fun (b : Bool) (a : X × X) =>
    decide (e a.2 < e a.1 ∨ e a.2 = e a.1 ∧ b = true)
  refine (Test.fold step false (· = true)).congr fun z => ?_
  induction z using List.reverseRecOn with
  | nil => simp [rank]
  | append_singleton z a ih =>
    simp [List.foldl_append,step,rank,List.cons_lt_cons_iff] at ih ⊢
    rw [ih]

/-- If there are at most `K+1` witnesses, a proposed witness has at most
`K` strictly smaller competitors. Project those away first, then project
the unique minimum. -/
theorem RtBoundedImages.of_unique (unique : RtBoundedImages 1) (K : ℕ) : RtBoundedImages K := by
  induction K with
  | zero =>
    intro X Y _ _ π L rt bound
    apply unique _ _ π L rt
    intro w
    obtain ⟨t,size,hit⟩ := bound w
    exact ⟨t,size.trans (Nat.zero_le _),hit⟩
  | succ K ih =>
    intro X Y _ _ π L rt bound
    classical
    obtain ⟨rank,inj,compare⟩ := wordOrder X
    let less := fun z : Word (X × X) => rank (z.map Prod.snd) < rank (z.map Prod.fst)
    let pairs : Language (X × X) := {z | z.map Prod.fst ∈ L ∧ z.map Prod.snd ∈ L ∧
      (z.map Prod.snd).map π = (z.map Prod.fst).map π ∧ less z}
    have check : pairs ∈ ℒ (CA_rt (X × X)) := by
      have t := Test.iff_rt.mpr rt
      have eq : Test fun z : Word (X × X) =>
          (z.map Prod.snd).map π = (z.map Prod.fst).map π := by
        simp only [List.map_map]
        simp only [List.map_eq_flatMap]
        exact Test.equal _ _
      exact Test.iff_rt.mp ((t.pull Prod.fst).conj
        ((t.pull Prod.snd).conj (eq.conj compare)))
    have smaller : BoundedFibers Prod.fst pairs K := by
      intro w
      by_cases mem : w ∈ L
      · obtain ⟨t,size,hit⟩ := bound (w.map π)
        have lt := (Finset.card_erase_lt_of_mem (hit w mem rfl)).trans_le size
        refine ⟨(t.erase w).image (List.zip w),Finset.card_image_le.trans
          (Nat.le_of_lt_succ lt),?_⟩
        rintro z ⟨_,yes,eq,low⟩ rfl
        exact Finset.mem_image.mpr ⟨_,Finset.mem_erase.mpr
          ⟨fun same => (ne_of_lt low) (congrArg rank same),hit _ yes eq⟩,
          (List.zip_of_prod rfl rfl).symm⟩
      refine ⟨∅,by simp,?_⟩
      rintro z ⟨yes,_⟩ rfl
      exact (mem yes).elim
    let first := fun w => w ∈ L ∧ ¬∃ v ∈ L, v.map π = w.map π ∧ rank v < rank w
    have keep : Test first := by
      have reject := Test.iff_rt.mpr (ih _ _ _ _ check smaller)
      refine ((Test.iff_rt.mpr rt).conj reject.neg).congr fun w =>
        and_congr_right fun yes => not_congr ?_
      constructor
      · rintro ⟨z,⟨_,hv,eq,lt⟩,rfl⟩
        exact ⟨_,hv,eq,lt⟩
      rintro ⟨v,hv,eq,lt⟩
      have len : v.length = w.length := by simpa using congrArg List.length eq
      refine ⟨w ⨂ v,?_,List.map_fst_zip len.ge⟩
      simp only [pairs,Set.mem_ofPred_eq,less,List.map_fst_zip len.ge,List.map_snd_zip len.le]
      exact ⟨yes,hv,eq,lt⟩
    have least (p : Word Y) (existsV : p ∈ List.map π '' L) :
        ∃ v, first v ∧ v.map π = p := by
      obtain ⟨t,_,hit⟩ := bound p
      obtain ⟨w,yes,eq⟩ := existsV
      let s := t.filter fun v => v ∈ L ∧ v.map π = p
      have mem : ∀ v, v ∈ s ↔ v ∈ L ∧ v.map π = p :=
        fun v => Finset.mem_filter.trans (and_iff_right_of_imp fun a => hit v a.1 a.2)
      obtain ⟨v,hv,low⟩ := s.exists_min_image rank ⟨w,(mem w).mpr ⟨yes,eq⟩⟩
      obtain ⟨ok,equal⟩ := (mem v).mp hv
      refine ⟨v,⟨ok,?_⟩,equal⟩
      rintro ⟨u,hu,same,lt⟩
      exact not_lt.mpr (low u ((mem u).mpr ⟨hu,same.trans equal⟩)) lt
    have one : BoundedFibers π {w | first w} 1 := by
      intro p
      by_cases live : p ∈ List.map π '' L
      · obtain ⟨v,⟨hv,lo⟩,eq⟩ := least p live
        refine ⟨{v},by simp,?_⟩
        rintro w ⟨hw,low⟩ same
        exact Finset.mem_singleton.mpr (inj (le_antisymm
          (not_lt.mp fun lt => low ⟨v,hv,eq.trans same.symm,lt⟩)
          (not_lt.mp fun lt => lo ⟨w,hw,same.trans eq.symm,lt⟩)))
      exact ⟨∅,by simp,fun w hw eq => (live ⟨w,hw.1,eq⟩).elim⟩
    have same : List.map π '' L = List.map π '' {w | first w} :=
      Set.Subset.antisymm least (Set.image_mono fun _ hw => hw.1)
    rw [same]
    exact unique _ _ π _ (Test.iff_rt.mp keep) one

/-- A graph test verifies a unique witness even if the consumer has
additional input tracks. -/
theorem RtBoundedImages.closed_of_graph (unique : RtBoundedImages 1)
    {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : Nonempty A.rt_closed := by
  constructor
  intro σ _ f
  let B := A.lift f
  have test : Test fun z : Word (σ × β) => z.map Prod.snd = B (z.map Prod.fst) := by
    refine ((Test.iff_rt.mpr graph).pull (fun a : σ × β => (f a.1,a.2))).congr fun z => ?_
    simp [B,Advice.lift,List.map_map,Function.comp_def]
  exact (unique.eliminate Nat.zero_lt_one B test (fun w =>
    by rw [Advice.retainInput_fst,Advice.retainInput_snd])
    (fun _ eq => (List.zip_of_prod rfl eq).symm)).some

namespace MenuLanguage.Certificate

variable {X Y Z : Type} {π : X → Y} {L : Language X}

abbrev Input (X Y : Type) := Option Y × Option X

private def tagged (a : Input X Y) : Y ⊕ Option X :=
  a.1.elim (.inr a.2) Sum.inl

private def arrange (X Y : Type) : Advice (Input X Y) (Y ⊕ Option X) where
  f w := (w.map Prod.fst ⨂ (w.map Prod.snd).reverse).map tagged

private def code (p : Word Y) (v : Word X) (n : ℕ) :=
  p.map Sum.inl ++ (v.map some ++ List.replicate n none).map Sum.inr

private def Good (π : X → Y) (L : Language X) (w : Word (Y ⊕ Option X)) :=
  ∃ p v n, w = code p v n ∧ v ∈ L ∧ v.map π = p

private def right : Y ⊕ Option X → Word (Option X) := Sum.elim (fun _ => []) fun a => [a]

private theorem right_eq (p : Word Y) (s : Word (Option X)) :
    (p.map Sum.inl ++ s.map Sum.inr).flatMap right = s := by
  simp [right,List.flatMap_map]

private def out : Y ⊕ Option X → Option X := Sum.elim (fun _ => none) id

open Classical in
noncomputable def answer (π : X → Y) (L : Language X) : Advice (Input X Y) (Option X) where
  f w := let z := arrange X Y w
         if Good π L z then z.map out else List.replicate w.length none
  len w := by dsimp only; split <;> simp

private theorem spelled (p : Word Y) (v : Word X) (n : ℕ) :
    (code p v n).map out =
      List.replicate p.length none ++ (v.map some ++ List.replicate n none) := by
  simp [code,out,List.map_map,Function.comp_def,List.map_const']

private theorem raw {w : Word (Input X Y)} {p : Word Y} {v : Word X} {n : ℕ}
    (ok : arrange X Y w = code p v n) :
    w.map Prod.fst = p.map some ++ List.replicate (v.length+n) none := by
  let get : Y ⊕ Option X → Option Y := Sum.elim some fun _ => none
  have eq : get ∘ (tagged (X := X) (Y := Y)) = Prod.fst := by
    funext a
    rcases a with ⟨_|y,b⟩ <;> rfl
  have h := congrArg (List.map get) ok
  simp only [arrange,List.map_map,eq] at h
  rw [List.map_fst_zip (by simp)] at h
  simpa [code,get,List.map_map,Function.comp_def,List.map_const'] using h

private theorem nonblank {p s : Word (Input X Y)}
    (h : rel_repr (answer π L) p s ≠ List.replicate p.length none) :
    Good π L (arrange X Y (p ++ s)) ∧ s.map Prod.fst = List.replicate s.length none := by
  classical
  by_cases ok : Good π L (arrange X Y (p ++ s))
  · refine ⟨ok,?_⟩
    obtain ⟨u,v,n,eq,hv,proj⟩ := ok
    have short : u.length ≤ p.length := by
      by_contra! lt
      apply h
      have yes : Good π L (code u v n) := ⟨u,v,n,rfl,hv,proj⟩
      simp only [rel_repr,answer,eq,ite_eq_left yes,spelled]
      rw [List.take_append_of_le_length (by simp;omega),List.take_replicate,min_eq_left lt.le]
    have tail := congrArg (List.drop p.length) (raw eq)
    rw [List.map_append,List.drop_left' (by simp),List.drop_append,
      List.drop_eq_nil_of_le (by simpa using short),List.nil_append,List.drop_replicate] at tail
    have len := congrArg List.length tail
    rw [List.length_map,List.length_replicate] at len
    exact tail.trans (by rw [len])
  exact (h (by simp [rel_repr,answer,ok,List.take_replicate])).elim

private theorem overwrite (x : Word (Option Y)) (y : Word (Option X)) (k : ℕ) :
    (x ⨂ ((((x ⨂ y).map tagged).map out).take k ++ y.drop k)).map tagged =
      (x ⨂ y).map tagged := by
  induction x generalizing y k with
  | nil => simp
  | cons a x ih =>
    cases y with
    | nil => simp
    | cons b y =>
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.zip_cons_cons,List.map_cons,List.take_succ_cons,List.drop_succ_cons,
          List.cons_append,ih]
        cases a <;> rfl

/-- Two fixed letter maps on the reversed answer suffice to reconstruct
a suffix giving the same visible prefix. On a blank answer force an
invalid header. Otherwise only ignored second-track letters change. -/
theorem replay [Inhabited Y] (π : X → Y) (L : Language X) :
    ∃ decode : Bool → Option X → Input X Y, ∀ p s : Word (Input X Y), ∃ i,
      rel_repr (answer π L) p (((answer π L (p ++ s)).take s.length).reverse.map (decode i)) =
        rel_repr (answer π L) p s := by
  classical
  refine ⟨fun i b => if i then (none,b) else (some default,none),fun p s => ?_⟩
  by_cases h : rel_repr (answer π L) p s = List.replicate p.length none
  · refine ⟨false,?_⟩
    simp only [Bool.false_eq_true,ite_false,List.map_const',List.length_reverse,List.length_take,
      advice_len,List.length_append,min_eq_left (Nat.le_add_left ..)]
    by_cases e : s = []
    · simp [e]
    rw [h]
    by_contra bad
    have impossible := (nonblank bad).2
    simp [List.replicate_inj,e] at impossible
  obtain ⟨ok,raw⟩ := nonblank h
  let t : Word (Input X Y) := ((answer π L (p ++ s)).take s.length).reverse.map (none,·)
  have first : (p ++ t).map Prod.fst = (p ++ s).map Prod.fst := by
    simp [t,List.map_map,Function.comp_def,List.map_const',raw]
  have second : ((p ++ t).map Prod.snd).reverse =
      ((arrange X Y (p ++ s)).map out).take s.length ++
      ((p ++ s).map Prod.snd).reverse.drop s.length := by
    rw [List.map_append,List.map_append,List.reverse_append,List.reverse_append,
      List.drop_left' (by simp)]
    simp [t,answer,ok,List.map_map,Function.comp_def]
  have same : arrange X Y (p ++ t) = arrange X Y (p ++ s) := by
    change ((_ ⨂ _).map tagged) = _
    rw [first,second]
    exact overwrite _ _ _
  refine ⟨true,?_⟩
  change rel_repr (answer π L) p t = _
  simp only [rel_repr,answer,same,ite_eq_left ok]

private theorem displayed (f : X → Z) (p : Word Y) (v : Word X) (n : ℕ) :
    ((code p v n).map out).map (Option.map f) =
      List.replicate p.length none ++ ((v.map f).map some ++ List.replicate n none) := by
  simp [spelled,List.map_map,Function.comp_def]

/-- Before the end of the first track all visible answers are blank.
After it, the projection is fixed, so only the bound on answers matters. -/
private theorem predictions {K : ℕ} (f : X → Z)
    (bound : ∀ p, ∃ t : Finset (Word Z), t.card ≤ K ∧ ∀ v ∈ L, v.map π = p → v.map f ∈ t)
    (w : Word (Input X Y)) :
    let B := (answer π L).map (Option.map f)
    ∃ m : Finset (Word (Option Z)), m.card ≤ K ∧ ∀ s,
      B (w ++ s) ≠ List.replicate (w ++ s).length none → rel_repr B w s ∈ m := by
  classical
  intro B
  let p := erase (w.map Prod.fst)
  let blank := List.replicate w.length (none : Option Z)
  let showWord := fun v : Word Z =>
    (List.replicate p.length none ++ (v.map some ++ blank)).take w.length
  obtain ⟨t,size,hit⟩ := bound p
  refine ⟨if p.length = w.length ∧ 0 < K then {blank} else t.image showWord,?_,fun s live => ?_⟩
  · split
    · next h => rw [Finset.card_singleton];exact h.2
    exact Finset.card_image_le.trans size
  by_cases ok : Good π L (arrange X Y (w ++ s))
  · simp only [rel_repr,B,Advice.map_apply,answer,ite_eq_left ok]
    obtain ⟨u,v,n,eq,hv,proj⟩ := ok
    rw [eq,displayed]
    have pre := congrArg (List.take w.length) (raw eq)
    rw [← List.map_take,List.take_left,List.take_append,← List.map_take,List.take_replicate] at pre
    have base : p = u.take w.length := by unfold p;rw [pre,erase_padded]
    by_cases le : w.length ≤ u.length
    · obtain ⟨m,small,all⟩ := bound u
      have pos := (Finset.card_pos.mpr ⟨_,all v hv proj⟩).trans_le small
      rw [ite_eq_left ⟨by simp [base,min_eq_left le],pos⟩]
      simp [List.take_append_of_le_length (by simpa using le :
        w.length ≤ (List.replicate u.length (none : Option Z)).length),
        blank,List.take_replicate,min_eq_left le]
    rw [List.take_of_length_le (not_le.mp le).le] at base
    have total := congrArg List.length eq
    simp only [advice_len,List.length_append,code,List.length_map,List.length_replicate] at total
    rw [ite_eq_right (by rw [base];omega)]
    refine Finset.mem_image.mpr ⟨v.map f,hit _ hv (proj.trans base.symm),?_⟩
    simp only [showWord,base,blank,List.take_append,List.take_replicate,
      List.length_replicate,List.length_map]
    rw [min_eq_left (by omega : w.length-u.length-v.length ≤ w.length),
      min_eq_left (by omega : w.length-u.length-v.length ≤ n)]
  exact (live (by simp [B,answer,ok])).elim

theorem live_menu_map (f : X → Z)
    (bound : ∀ p, ∃ t : Finset (Word Z), t.card ≤ 1 ∧ ∀ v ∈ L, v.map π = p → v.map f ∈ t) :
    ((answer π L).map (Option.map f)).HasLiveMenu none 0 := by
  intro w
  obtain ⟨m,small,hit⟩ := predictions f bound w
  by_cases nonempty : m.Nonempty
  · obtain ⟨u,mem⟩ := nonempty
    refine ⟨u,fun s live => ?_⟩
    rw [Finset.card_le_one.mp small u mem _ (hit s live)]
    exact ⟨List.take_prefix ..,by simp [rel_repr]⟩
  exact ⟨[],fun s live => (nonempty ⟨_,hit s live⟩).elim⟩

/-- Bound the visible answers, not the number of certificates giving them. -/
theorem menu_map {K : ℕ} (f : X → Z)
    (bound : ∀ p, ∃ t : Finset (Word Z), t.card ≤ K ∧ ∀ v ∈ L, v.map π = p → v.map f ∈ t) :
    ((answer π L).map (Option.map f)).HasPrefixMenu (K+1) 0 := by
  classical
  intro w
  obtain ⟨m,small,hit⟩ := predictions f bound w
  let blank := List.replicate w.length (none : Option Z)
  refine ⟨insert blank m,(Finset.card_insert_le ..).trans (Nat.succ_le_succ small),fun s => ?_⟩
  by_cases live : ((answer π L).map (Option.map f)) (w ++ s) = List.replicate (w ++ s).length none
  · exact ⟨_,Finset.mem_insert_self ..,by rw [live];simp [blank,List.prefix_replicate_iff],
      by simp [blank]⟩
  exact ⟨_,Finset.mem_insert_of_mem (hit s live),List.take_prefix ..,by simp [rel_repr]⟩

private theorem answer_id : (answer π L).map (Option.map id) = answer π L := by
  apply advice_eq_iff
  funext w
  simp

theorem live_menu (bound : BoundedFibers π L 1) : (answer π L).HasLiveMenu none 0 := by
  rw [← answer_id]
  exact live_menu_map id (by simpa [BoundedFibers] using bound)

theorem menu {K : ℕ} (bound : BoundedFibers π L K) :
    (answer π L).HasPrefixMenu (K+1) 0 := by
  rw [← answer_id]
  apply menu_map
  simpa [BoundedFibers] using bound

def front (X : Type) (p : Word Y) (k : ℕ) : Word (Input X Y) :=
  (p.map some ++ List.replicate k none).map (·,none)

def suffix (Y : Type) (v : Word X) : Word (Input X Y) :=
  (v.reverse.map some ++ List.replicate v.length none).map (none,·)

private theorem arranged (p : Word Y) (k : ℕ) (v : Word X) (len : v.length = p.length) :
    arrange X Y (front X p k ++ suffix Y v) = code p v (p.length+k) := by
  have l : (front X p k ++ suffix Y v).map Prod.fst =
      p.map some ++ List.replicate (v.length+(p.length+k)) none := by
    simp [front,suffix,List.map_map,Function.comp_def,List.map_const',
      List.replicate_append_replicate,len,add_comm,add_left_comm]
  have r : ((front X p k ++ suffix Y v).map Prod.snd).reverse =
      List.replicate p.length none ++ (v.map some ++ List.replicate (p.length+k) none) := by
    simp [front,suffix,List.map_map,Function.comp_def,List.map_const',len,add_comm]
  have header (u : Word Y) :
      (u.map some ⨂ List.replicate u.length (none : Option X)).map tagged = u.map Sum.inl := by
    induction u with
    | nil => rfl
    | cons y u ih => rw [List.length_cons,List.replicate_succ];exact congrArg (.inl y :: ·) ih
  have body (s : Word (Option X)) :
      (List.replicate s.length (none : Option Y) ⨂ s).map tagged = s.map Sum.inr := by
    induction s with
    | nil => rfl
    | cons x s ih => rw [List.length_cons,List.replicate_succ];exact congrArg (.inr x :: ·) ih
  simp only [arrange,l,r]
  rw [List.zip_append (by simp),List.map_append,header]
  have b := body (v.map some ++ List.replicate (p.length+k) none)
  rw [List.length_append,List.length_map,List.length_replicate] at b
  rw [b]
  rfl

theorem recover_map (f : X → Z) (v : Word X) (p : Word Y) (k : ℕ) (hv : v ∈ L)
    (proj : v.map π = p) {u : Word (Option Z)}
    (pre : u <+: (answer π L).map (Option.map f) (front X p k ++ suffix Y v))
    (long : p.length + v.length ≤ u.length) : erase u = v.map f := by
  classical
  have len : v.length = p.length := by simpa using congrArg List.length proj
  have eq := arranged p k v len
  have ok : Good π L (arrange X Y (front X p k ++ suffix Y v)) := ⟨p,v,_,eq,hv,proj⟩
  simp only [Advice.map_apply,answer,ite_eq_left ok] at pre
  rw [eq,displayed] at pre
  have empty (n : ℕ) : (List.replicate n (none : Option Z)).flatMap Option.toList = [] :=
    erase_padded ([] : Word Z) n
  rw [List.prefix_iff_eq_take.mp pre,List.take_append,List.length_replicate,
    List.take_of_length_le (by simp;omega),List.take_append,List.length_map,
    List.take_of_length_le (by simp;omega),List.take_replicate]
  rw [erase,List.flatMap_append,empty,List.nil_append]
  exact erase_padded _ _

variable [Alphabet X] [Alphabet Y]

private theorem good_rt (rt : L ∈ ℒ (CA_rt X)) : Test (Good π L) := by
  have check : Test fun z : Word (Y ⊕ Option X) =>
      erase (z.flatMap right) ∈ L ∧ (erase (z.flatMap right)).map π = z.flatMap leftLetters := by
    simp only [erase,List.flatMap_assoc,List.map_flatMap]
    exact ((Test.iff_rt.mpr rt).flatMap _).conj (Test.equal _ _)
  refine (ordered.conj ((Test.padded.flatMap right).conj check)).congr fun z => ?_
  constructor
  · rintro ⟨⟨p,s,rfl⟩,⟨v,n,eq⟩,valid⟩
    rw [right_eq] at eq
    subst s
    rw [right_eq,left_eq,erase_padded] at valid
    exact ⟨p,v,n,rfl,valid⟩
  · rintro ⟨p,v,n,rfl,yes,proj⟩
    unfold code
    rw [right_eq,left_eq,erase_padded]
    exact ⟨⟨p,_,rfl⟩,⟨v,n,rfl⟩,yes,proj⟩

theorem spatial (rt : L ∈ ℒ (CA_rt X)) :
    Nonempty ((answer π L).IsTimeAdvice (fun n => 4*n)) := by
  classical
  have first : (arrange X Y).IsTimeAdvice (fun n => 1*n) := by
    simp only [one_mul]
    exact (((Advice.identity_isTimeAdvice _).map Prod.fst).zip
      (Separation.reverseAtN.lift Prod.snd)).map tagged
  let D : Language (Y ⊕ Option X) := {z | Good π L z}
  let B := Advice.broadcastLanguage D
  let read := fun a : (Y ⊕ Option X) × Bool => if a.2 then out a.1 else none
  have guard := Advice.broadcastLanguage_two_stage_of_language_rt D (Test.iff_rt.mp (good_rt rt))
  have eq : (arrange X Y).compose (B.retainInput.map read) = answer π L := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro i hi hj
    have mem : arrange X Y w ∈ D ↔ Good π L (arrange X Y w) := Iff.rfl
    by_cases ok : Good π L (arrange X Y w) <;>
      simp [Advice.compose,B,Advice.broadcastLanguage,mem,ok,read,answer]
  rw [← eq]
  have time : B.IsTimeAdvice (fun n => 3*n) := by
    unfold B
    rw [← guard.spec]
    exact Chunks.Spatial.twoStage _
  have second : (B.retainInput.map read).IsTimeAdvice (fun n => 3*n) :=
    ((Advice.identity_isTimeAdvice _).zip time).map read
  rw [show (fun n : ℕ => 4*n) = (fun n => 1*n + 3*n) by funext n;omega]
  exact ⟨Chunks.Spatial.sequence first second⟩

theorem closed (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) (rt : L ∈ ℒ (CA_rt X)) :
    Nonempty (answer π L).rt_closed :=
  (Chunks.Spatial.linear (spatial rt).some).closed_of_collapse collapse

omit [Alphabet X] in
theorem unpad (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    {R : Word (Input X Y) → Prop} (test : Test R) (k : ℕ) :
    Test fun p => R (front X p (k*p.length)) := by
  let expand := fun a : Option Y => a.elim (List.replicate k none) fun y => [some y]
  have blanks (n : ℕ) :
      (List.replicate n none).flatMap expand = List.replicate (k*n) none := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih,Nat.mul_succ,add_comm,List.replicate_add]
      rfl
  have check := ((test.pull (·,none)).flatMap expand).packed.pull
    (Prod.snd : Tape Y → _)
  refine (check.read (copy_closed collapse Y).some).congr fun p => ?_
  change R (((Separation.Blocks.expand ((copy Y p).map Prod.snd)).flatMap expand).map
    (·,none)) ↔ _
  rw [valid_copy,List.flatMap_append,blanks,advice_len,copy,Advice.zip_apply,
    Advice.identity_apply,List.map_fst_zip (by simp),List.flatMap_map]
  simp [front,expand,List.map_eq_flatMap]

open Advice.MenuLinks

attribute [local instance] pieceAlphabet

/-- This direction needs no bound on the fiber. Wrong guesses can be
discarded because their full expansion is checked against `L` and `π`. -/
theorem image_of_chunked (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (rt : L ∈ ℒ (CA_rt X)) (h : (answer π L).IsChunked) :
    List.map π '' L ∈ ℒ (CA_rt Y) := by
  obtain ⟨c,hc⟩ := Advice.isChunked_iff_exists_chunkedAt.mp h
  obtain ⟨D,_,closed,_,hit,images⟩ := hc.prefixLanguage
  let emit := fun a : Input X Y × Piece (Option X) c => a.2.val
  let check := fun z : Word (Input X Y × Piece (Option X) c) =>
    erase (z.flatMap emit) ∈ L ∧ (erase (z.flatMap emit)).map π =
      erase ((z.map Prod.fst).map Prod.fst)
  have test : Test check := by
    simp only [check,erase,List.flatMap_assoc,List.map_flatMap,List.flatMap_map]
    exact ((Test.iff_rt.mpr rt).flatMap _).conj (Test.equal _ _)
  have read := Test.iff_rt.mpr (images _ (Test.iff_rt.mp test))
  refine Test.iff_rt.mp ((unpad collapse read (2*c+1)).congr fun p => ?_)
  let k := (2*c+1)*p.length
  have rawFront : erase ((front X p k).map Prod.fst) = p := by
    simpa [front,List.map_map,Function.comp_def] using erase_padded p k
  constructor
  · rintro ⟨z,⟨_,yes,proj⟩,eq⟩
    exact ⟨_,yes,proj.trans (by rw [eq];exact rawFront)⟩
  rintro ⟨v,hv,proj⟩
  let w := front X p k
  let s := suffix Y v
  obtain ⟨z,hz,raw,full⟩ := hit (w ++ s)
  have len : z.length = (w ++ s).length := by simpa using congrArg List.length raw
  obtain ⟨pre,long⟩ := Chunks.prefix_of_pieces (f := emit) (c := c)
    (fun a => a.2.property) len full
  have same : v.length = p.length := by simpa using congrArg List.length proj
  have enough : p.length + v.length ≤ w.length - c*s.length := by
    simp only [w,s,front,suffix,List.length_append,List.length_map,List.length_replicate,
      List.length_reverse,same,k,add_mul,one_mul,mul_add,mul_assoc]
    omega
  have cert : erase ((z.take w.length).flatMap emit) = v := by
    simpa using recover_map id v p k hv proj (u := (z.take w.length).flatMap emit)
      (by simpa using pre) (enough.trans long)
  have first : (z.take w.length).map Prod.fst = w := by
    rw [List.map_take,raw,List.take_left]
  refine ⟨_,⟨closed _ hz _ (List.take_prefix w.length z),?_⟩,first⟩
  change check _
  unfold check
  rw [cert,first,rawFront]
  exact ⟨hv,proj⟩

end MenuLanguage.Certificate

/-- Under binary collapse, a zero-slack converse with `K+1` predictions
gives real-time projection with at most `K` certificates per input. -/
theorem boundedImages_of_zero_slack {K : ℕ} (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (claim : ∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu (K+1) 0 → A.IsChunked) :
    RtBoundedImages K := by
  intro X Y _ _ π L rt bound
  apply Certificate.image_of_chunked collapse rt
  exact (Advice.zero_slack_converse_iff_binary (K+1)).mpr claim _ _ _
    (Certificate.closed collapse rt).some (Certificate.menu bound)

/-- The two-prediction case already handles every fixed positive bound. -/
theorem boundedImages_iff_collapse_of_two
    (claim : ∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu 2 0 → A.IsChunked)
    {K : ℕ} (pos : 0 < K) : RtBoundedImages K ↔ ℒ (CA_rt Bool) = ℒ (CA_lt Bool) :=
  ⟨fun images => images.collapse pos Bool,
    fun collapse => (boundedImages_of_zero_slack (K := 1) collapse claim).of_unique K⟩

end CellularAutomata
