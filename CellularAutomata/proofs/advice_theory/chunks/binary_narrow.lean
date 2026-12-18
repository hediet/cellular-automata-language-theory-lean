import CellularAutomata.proofs.advice_theory.chunks.binary_guard
import CellularAutomata.proofs.advice_theory.chunks.screened

/-!
# Reading an answer from a binary width-two prediction

On a live completion the header has `n+1` more letters than the tail.
The prediction must therefore reach the delimiter. Guess the state and
the at most two bits emitted at the last header cell, reblock the rest
on the original input and strip the last one and all subsequent zeros.
The blank answer is one additional guess, checked by the same RT graph.
-/

namespace CellularAutomata

namespace Chunks.BinaryGuard

open FiniteStateTransducer Advice.MenuLinks

private def cut : Bits → Bool × Bits
  | [] => (false,[])
  | b :: v =>
    let t := cut v
    (b || t.1, if t.1 then b :: t.2 else t.2)

private theorem cut_append (u v : Bits) :
    cut (u ++ v) = ((cut u).1 || (cut v).1,
      (if (cut v).1 then u else (cut u).2) ++ (cut v).2) := by
  induction u with
  | nil => simp [cut]
  | cons a u ih =>
    simp only [List.cons_append,cut,ih]
    cases (cut v).1 <;> cases (cut u).1 <;> simp

private theorem decoded (r : ℕ) (v u : Bits) (pre : u <+: padded r v)
    (long : v.length+1 ≤ u.length) : (cut u).2 = v := by
  have blank (n) : cut (List.replicate n false) = (false,[]) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,cut,ih];rfl
  have split : padded r v = (v ++ [true]) ++ List.replicate (2*(r+10)*v.length) false := by
    simp [padded]
  rw [List.prefix_iff_eq_take.mp pre,split,List.take_append,
    List.take_of_length_le (by simpa using long),List.take_replicate,
    List.append_assoc,cut_append,List.singleton_append,cut,blank]
  simp

private def finish (v z : Bits) (last : Bool) := if last then v ++ z else v

private theorem cut_guess {g : Bits → Bits} (h : Guess g) (z : Bits) :
    Guess (fun w => (cut (g w ++ if w.isEmpty then [] else z)).2) := by
  obtain ⟨X,inst,T,f,run⟩ := h
  let M : FiniteStateTransducer X (X × Bool × Bool) :=
    { Q := Bool × Bool × X × Bool × Bool
      q0 := (false,true,default)
      δ q a := ((cut (finish (f a) z q.2.1)).1 || q.1,false,a,q.1,q.2.1)
      f q := q.2.2 }
  let emit := fun x : X × Bool × Bool =>
    let v := finish (f x.1) z x.2.2
    if x.2.1 then v else (cut v).2
  let expand := fun v : Word X => v.flatMap f ++ if v.isEmpty then [] else z
  have scan (v : Word X) :
      (M.scanr_reduce v).1 = (cut (expand v)).1 ∧ (M.scanr_reduce v).2.1 = v.isEmpty ∧
        (M.scanr v).flatMap emit = (cut (expand v)).2 := by
    induction v with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons a v ih =>
      have step : expand (a :: v) = finish (f a) z v.isEmpty ++ expand v := by
        cases v <;> simp [expand,finish]
      rw [step,cut_append,scanr_reduce_cons,scanr_cons,List.flatMap_cons,ih.2.2]
      dsimp only [M,emit] at ih ⊢
      rw [ih.1,ih.2.1]
      exact ⟨rfl,rfl,rfl⟩
  refine ⟨_,_,⟨_,T.C,M.comp T.M⟩,emit,fun w => ?_⟩
  have eq := congrFun (compose_spec2 M T.M) (T.C.trace_rt w)
  change ((M.comp T.M).scanr _).flatMap emit = _
  rw [eq]
  refine (scan (T.advice w)).2.2.trans ?_
  simp only [expand,run,List.isEmpty_iff,← List.length_eq_zero_iff,advice_len]

variable {A : Advice Bool Bool} {r : ℕ}

attribute [local instance] pieceAlphabet

theorem narrow (graph : A.graph_language ∈ ℒ (CA_rt Pair))
    (h : (advice r A).IsChunkedAt 1) : A.IsChunked := by
  obtain ⟨I,inst,u,linked,guesses⟩ := h.observableMenu.guesses
    (Advice.rt_closed_implies_weak_rt_closed h.chunked.closed_and_menu.1.some)
  let predict := fun (i : I × Piece Bool 1) (w : Bits) =>
    (cut (u (front r w) i.1 ++ if w.isEmpty then [] else i.2.val)).2
  let read := fun (i : Option (I × Piece Bool 1)) (w : Bits) =>
    i.elim (List.replicate w.length false) (fun j => predict j w)
  apply Fractional.restartable_iff_chunked.mp
  refine of_guesses graph read ?_ ?_
  · rintro (_|⟨i,z⟩)
    · exact ⟨_,_,ca_to_two_stage (ca_trace_id_word Bool),fun _ => [false],
        fun w => by rw [← List.map_eq_flatMap,List.map_const',advice_len];rfl⟩
    have re := (guesses i).precomp (block r) (b := r+10) (d := 2*r+21)
      (by intro a;simp) (by omega)
    exact cut_guess re.guess z.val
  intro w ne
  by_cases live : A w = List.replicate w.length false
  · exact ⟨none,live.symm⟩
  obtain ⟨t,len,eq⟩ := complete r A w live
  obtain ⟨i,pre,long⟩ := linked.cover (header r w) t
  obtain ⟨j,z,small,step⟩ := linked.2.2 (front r w) true i
  rw [eq] at pre
  have enough : (A w).length+1 ≤ (u (header r w) i).length := by
    rw [one_mul,header_length,len,Nat.add_mul,Nat.add_mul] at long
    rw [advice_len]
    omega
  refine ⟨some (j,⟨z,small⟩),?_⟩
  simpa only [read,predict,Option.elim_some,List.isEmpty_iff,ite_eq_right ne,header,step]
    using decoded r _ _ pre enough

private theorem unique {x y : Bits} (pre : header r x <+: header r y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons => simp [header,front,block] at pre
  | cons a x ih =>
    cases y with
    | nil => simp [header,front,block] at pre
    | cons b y =>
      change block r a ++ front r x ++ [true] <+: block r b ++ front r y ++ [true] at pre
      rw [List.append_assoc,List.append_assoc] at pre
      have same : a = b := by simpa [block] using pre.getElem (i := 1) (by simp;omega)
      subst b
      exact congrArg (a :: ·) (ih ((List.prefix_append_right_inj _).mp pre))

private theorem letter (r : ℕ) (w : Bits) (i : ℕ) (h : i < w.length) :
    (header r w)[(r+11)*i+1]? = w[i]? := by
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have first : header r (a :: w) = block r a ++ header r w := by simp [header,front]
      rw [first,Nat.mul_succ,List.getElem?_append_right (by rw [block_length];omega),
        block_length,show (r+11)*i+(r+11)+1-(r+11) = (r+11)*i+1 by omega]
      exact ih i (by simpa using h)

/-- A block reveals its symbol at the second bit. The single bit
before that reveal is paid for by a nonempty remaining input. -/
private theorem partial_header (r : ℕ) (p : Bits) (early : ¬∃ x, header r x <+: p) :
    ∃ u : Bits, p.length ≤ (r+11)*u.length+1 ∧ ∀ w s : Bits,
      header r w <+: p ++ s → u <+: w ∧ p.length ≤ (r+11)*w.length := by
  let k := (p.length+r+9)/(r+11)
  let u := (List.range k).map fun i => p[(r+11)*i+1]?.getD false
  have len : u.length = k := by simp [u]
  refine ⟨u,?_,fun w s pre => ?_⟩
  · have large := Nat.lt_mul_div_succ (p.length+r+9) (show 0 < r+11 by omega)
    change _ < (r+11)*(k+1) at large
    rw [Nat.mul_succ] at large
    rw [len]
    omega
  have lt : p.length < (header r w).length := lt_of_not_ge fun le =>
    early ⟨w,List.prefix_of_prefix_length_le pre (List.prefix_append ..) le⟩
  have sub := List.prefix_of_prefix_length_le (List.prefix_append ..) pre lt.le
  rw [header_length] at lt
  refine ⟨List.prefix_iff_getElem?.mpr fun i h => ?_,by omega⟩
  rw [len] at h
  have seen : (r+11)*i+1 < p.length := by
    have bound : (r+11)*(i+1) ≤ p.length+r+9 :=
      (Nat.mul_le_mul_left _ h).trans (Nat.mul_div_le ..)
    rw [Nat.mul_succ] at bound
    omega
  have hi : i < w.length := Nat.lt_of_mul_lt_mul_left (a := r+11) (by omega)
  rw [← letter r w i hi,List.prefix_iff_getElem?.mp sub _ seen]
  simp [u,List.getElem?_eq_getElem seen]

private theorem transport (r : ℕ) (A : Advice Bool Bool) (p : Bits) :
    ∃ (q : Bits) (f : Bits → Bits), ∀ s : Bits,
      advice r A (p ++ s) ≠ List.replicate (p ++ s).length false →
      ∃ t : Bits, A (q ++ t) ≠ List.replicate (q ++ t).length false ∧
        ∀ u, u <+: A (q ++ t) → q.length - (2*r+20)*t.length ≤ u.length →
          f u <+: advice r A (p ++ s) ∧ p.length - s.length ≤ (f u).length := by
  by_cases full : ∃ x, header r x <+: p
  · obtain ⟨x,hx⟩ := full
    refine ⟨x,fun _ => padded r (A x),fun s live => ?_⟩
    obtain ⟨w,pre,_,ok,out⟩ := (cases_advice r A _).resolve_left live
    have same : x = w :=
      (List.prefix_or_prefix_of_prefix (hx.trans (List.prefix_append p s)) pre).elim
        unique (fun h => (unique h).symm)
    subst w
    refine ⟨[],by simpa using ok,fun _ _ _ => ?_⟩
    rw [← out]
    exact ⟨List.prefix_rfl,by rw [advice_len,List.length_append];omega⟩
  obtain ⟨q,len,read⟩ := partial_header r p full
  refine ⟨q,id,fun s live => ?_⟩
  obtain ⟨w,pre,total,ok,out⟩ := (cases_advice r A _).resolve_left live
  obtain ⟨⟨t,rfl⟩,short⟩ := read w s pre
  refine ⟨t,ok,fun u sub long => ?_⟩
  rw [out]
  refine ⟨sub.trans (List.prefix_append ..),?_⟩
  rw [List.length_append,size,List.length_append,Nat.mul_add] at total
  rw [List.length_append,Nat.mul_add] at short
  simp only [Nat.add_mul,Nat.mul_assoc] at len total short long
  change p.length - s.length ≤ u.length
  cases t with
  | nil => simp only [List.length_nil,mul_zero] at total short long;omega
  | cons => rw [List.length_cons] at total long;omega

theorem menu {K : ℕ} (m : A.HasPrefixMenu K (2*r+20)) :
    (advice r A).HasPrefixMenu (K+1) 1 := by
  intro p
  obtain ⟨q,f,transport⟩ := transport r A p
  obtain ⟨t,size,hit⟩ := m q
  refine ⟨insert (List.replicate p.length false) (t.image f),
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ (Finset.card_image_le.trans size)),
    fun s => ?_⟩
  by_cases live : advice r A (p ++ s) = List.replicate (p ++ s).length false
  · exact ⟨_,Finset.mem_insert_self ..,by simp [live,List.prefix_replicate_iff],by simp⟩
  obtain ⟨v,_,read⟩ := transport s live
  obtain ⟨u,mem,pre,long⟩ := hit v
  exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem f mem),by simpa using read u pre long⟩

theorem live_menu (m : A.HasLiveMenu false 0) (r : ℕ) : (advice r A).HasLiveMenu false 1 := by
  intro p
  obtain ⟨q,f,transport⟩ := transport r A p
  obtain ⟨u,hit⟩ := m q
  refine ⟨f u,fun s live => ?_⟩
  obtain ⟨v,ok,read⟩ := transport s live
  obtain ⟨pre,len⟩ := hit v ok
  simpa using read u pre ((Nat.sub_le ..).trans (by simpa using len))

end Chunks.BinaryGuard

open Chunks.BinaryGuard in
/-- This sufficient condition needs no language-collapse assumption. -/
theorem chunked_menu_of_binary_narrowing
    (shrink : ∀ B : Advice Bool Bool, B.IsChunkedAt 2 → ∀ K, B.HasPrefixMenu K 1 →
      B.IsChunkedAt 1) (α β : Type) [Alphabet α] [Alphabet β] (A : Advice α β) :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c := by
  apply Advice.chunked_menu_iff_binary.mpr _ α β A
  intro B cl K c m
  have graph := B.graph_language_in_ca_rt cl
  exact narrow graph (shrink _ (wide graph c) _ (menu (m.slack (by omega))))

theorem listCover_iff_collapse_and_live :
    RtListCover 1 ↔ ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ∧
      ∀ A : Advice Bool Bool, A.rt_closed → A.HasLiveMenu false 0 → A.IsChunked :=
  ⟨fun lists => ⟨lists.images.collapse Nat.zero_lt_one Bool,fun A cl m =>
    (listCover_iff_collapse_and_two.mp lists).2 A cl m.prefixMenu⟩,
    fun ⟨collapse,claim⟩ => listCover_of_live collapse claim⟩

open Chunks.BinaryGuard in
/-- Under collapse it suffices to narrow an already chunked binary
reader with just one prediction in addition to the blank branch. -/
theorem listCover_iff_collapse_and_narrowing :
    RtListCover 1 ↔ ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ∧
      ∀ B : Advice Bool Bool, B.IsChunkedAt 2 → B.HasLiveMenu false 1 → B.IsChunkedAt 1 := by
  constructor
  · intro lists
    refine ⟨lists.images.collapse Nat.zero_lt_one Bool,fun B wide m => ?_⟩
    exact (Advice.chunkedAt_iff_closed_and_menu_of_listCover lists Nat.zero_lt_one).mpr
      ⟨wide.chunked.closed_and_menu.1,2,m.prefixMenu⟩
  rintro ⟨collapse,shrink⟩
  refine listCover_of_live collapse fun A cl m => ?_
  have graph := A.graph_language_in_ca_rt cl
  exact narrow graph (shrink _ (wide graph 0) (live_menu m 0))

end CellularAutomata
