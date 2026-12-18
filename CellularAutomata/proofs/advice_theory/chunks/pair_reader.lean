import CellularAutomata.proofs.advice_theory.chunks.pairs
import CellularAutomata.proofs.advice_theory.marker_future_variation

/-!
# Backward recovery from position comparisons

Given the values at some pairwise inequivalent positions, compare the
requested position to each of them. If none agrees, save its value. On
that step we now know one more class, so we can recursively recover the
*previous* saved value. A class need not have a consistent name, even on
two successive prefixes. Only comparisons on the current prefix are used.
-/

namespace CellularAutomata.PairMenu

open UniformLocal.Readers CellAutomaton FiniteStateTransducer MenuTests

variable {α X I C : Type} {L : Language (Marked α)}

/- A cursor either selects the new letter or copies an older cursor.
   The initial position zero is an absent mark. -/
private structure Cursor (α : Type) where
  R : Type
  [finite : Alphabet R]
  start : R
  step : Word α → α → R → Option R
  seen : View step

attribute [local instance] Cursor.finite

namespace Cursor

private def row (P : Cursor α) : Word α → P.R → ℕ :=
  List.reverseRec (motive := fun _ => P.R → ℕ) (fun _ => 0)
    (fun p a prev i => (P.step p a i).elim (p.length+1) prev)

private def index (P : Cursor α) (w : Word α) := P.row w P.start

private theorem snoc (P : Cursor α) (p : Word α) (a : α) (i : P.R) :
    P.row (p ++ [a]) i = (P.step p a i).elim (p.length+1) (P.row p) := by
  simp only [row,List.reverseRec_concat]

private theorem bound (P : Cursor α) (w : Word α) (i : P.R) : P.row w i ≤ w.length := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp [row]
  | append_singleton p a ih =>
    rw [snoc,List.length_append,List.length_singleton]
    cases P.step p a i with
    | none => exact le_rfl
    | some j => exact (ih j).trans (Nat.le_succ _)

private theorem le (P : Cursor α) (w : Word α) : P.index w ≤ w.length := P.bound w _

private def advance {R : Type} (start : R) (step : R → Option R) (hit : Bool) :
    Option (Option R) → Option (Option (Option R))
  | none => some (some none)
  | some none => if hit then (step start).map (some ∘ some) else some (some none)
  | some (some i) => (step i).map (some ∘ some)

variable [Alphabet α]

/-- Copy the selected position on a hit. A second register lags one
step behind, pointing to the last hit strictly before the current step. -/
private theorem previous (P : Cursor α) {flag : Word α → α → Bool} (seen : View flag) :
    ∃ (Q : Cursor α) (mem : Word α → ℕ), ∀ p a,
      Q.index (p ++ [a]) = mem p ∧
      mem (p ++ [a]) = if flag p a then P.index (p ++ [a]) else mem p := by
  let Q : Cursor α := ⟨Option (Option P.R),none,_,P.seen.pair seen (advance P.start)⟩
  have copy (p : Word α) (i : P.R) : Q.row p (some (some i)) = P.row p i := by
    induction p using List.reverseRecOn generalizing i with
    | nil => simp [row]
    | append_singleton p a ih =>
      rw [snoc,snoc]
      change ((P.step p a i).map (some ∘ some)).elim _ _ = _
      cases P.step p a i with
      | none => rfl
      | some j => exact ih j
  refine ⟨Q,fun p => Q.row p (some none),fun p a => ?_⟩
  constructor
  · rw [index,snoc];rfl
  · dsimp only
    rw [snoc,index,snoc]
    change (advance P.start (P.step p a) (flag p a) (some none)).elim _ _ = _
    cases flag p a with
    | false => rfl
    | true =>
      simp only [advance,ite_true]
      cases P.step p a P.start with
      | none => rfl
      | some j => exact copy p j

private theorem marker (P : Cursor α) :
    ∃ T : TwoStageAdvice α Bool, ∀ w, T.advice w = marker_list w.length (P.index w) := by
  obtain ⟨D,inst,T,d,eq⟩ := P.seen
  let M : FiniteStateTransducer D Bool := {
    Q := Option P.R × Bool
    q0 := (some P.start,false)
    δ q x := (q.1.bind (d x),q.1.isSome && (q.1.bind (d x)).isNone)
    f := Prod.snd
  }
  refine ⟨⟨_,T,M⟩,fun w => ?_⟩
  suffices ∀ (i : Option P.R) (b : Bool), M.scanr_q (i,b) (T.trace_rt w) =
      marker_list w.length (i.elim 0 (P.row w)) from this (some P.start) false
  induction w using List.reverseRecOn with
  | nil => intro i b;rfl
  | append_singleton p a ih =>
    intro i b
    rw [CArtTransducer.trace_rt_snoc,scanr_q_append]
    let j := i.bind (d (T.trace (p ++ [a]) p.length))
    change M.scanr_q (j,i.isSome && j.isNone) _ ++ [i.isSome && j.isNone] = _
    have step (n r : ℕ) :
        marker_list (n+1) r = marker_list n r ++ [n+1 == r] := by
      rw [marker_list,marker_list,List.range_succ,List.map_append,List.map_singleton]
    rw [ih,List.length_append,List.length_singleton,step]
    unfold j
    rw [eq]
    cases i with
    | none => simp
    | some i =>
      simp only [Option.bind_some,Option.elim_some,snoc]
      cases P.step p a i with
      | none => simp [marker_list_of_out_of_range _ _ (Or.inr (Nat.lt_succ_self _))]
      | some j => simp [show p.length+1 ≠ P.row p j by have := P.bound p j;omega]

open Classical in
private theorem compare (rt : L ∈ ℒ (CA_rt (Marked α))) (P Q : Cursor α) :
    View fun p a => let w := p ++ [a]
                    decide (mark w (P.index w) (Q.index w) ∈ L) := by
  obtain ⟨T,h⟩ := P.marker
  obtain ⟨U,g⟩ := Q.marker
  have cl := Advice.rt_closed_zip _ _ (two_stage_is_rt_closed T) (two_stage_is_rt_closed U)
  obtain ⟨M,spec⟩ := (Test.iff_rt.mpr rt).read (Advice.rt_closed_retainInput _ cl)
  refine ⟨_,inferInstance,M.toCellAutomaton,id,fun p a => ?_⟩
  apply Bool.eq_iff_iff.mpr
  dsimp only
  rw [id,decide_eq_true_eq,← show (p ++ [a]).length-1 = p.length by simp,trace_L,spec]
  simp only [Advice.retainInput_apply,Advice.zip_apply,h,g,mark]
  rfl

private def last (α : Type) [Alphabet α] : Cursor α :=
  ⟨Unit,(),_,View.letter.map (fun _ _ => none)⟩

private def absent (α : Type) [Alphabet α] : Cursor α :=
  ⟨Unit,(),_,View.letter.map (fun _ _ => some ())⟩

private theorem absent_index (w : Word α) : (absent α).index w = 0 := by
  induction w using List.reverseRecOn with
  | nil => simp [index,row]
  | append_singleton p a ih => rw [index,snoc];exact ih

end Cursor

private def Decodes (X : Type) (L : Language (Marked α)) (target : Cursor α)
    (tags : I → Cursor α) (ask : Word α → α → Bool) :=
  ∃ (S : Type) (_ : Alphabet S) (state : Word α → (ℕ → X) → S)
    (read : Word α → α → (I → X) → S → S × X), View read ∧
    ∀ p a (y : ℕ → X) z,
      let w := p ++ [a]
      (∀ i ≤ w.length, ∀ j ≤ w.length, mark w i j ∈ L → y i = y j) →
      (ask p a = true → ∀ i, z i = y ((tags i).index w)) →
      let r := read p a z (state w y)
      r.1 = state p y ∧ (ask p a = true → r.2 = y (target.index w))

variable [Alphabet α] [Alphabet X]

open Classical in
private theorem decode [Fintype C] {color : Word α → ℕ → C}
    (rt : L ∈ ℒ (CA_rt (Marked α))) (classes : Classes L color)
    (k : ℕ) [Alphabet I] (target : Cursor α) (tags : I → Cursor α)
    (ask : Word α → α → Bool) (asks : View ask)
    (distinct : ∀ p a, ask p a = true →
      Function.Injective (fun i => color (p ++ [a]) ((tags i).index (p ++ [a]))))
    (room : Fintype.card C ≤ Fintype.card I + k) : Decodes X L target tags ask := by
  induction k using Nat.strong_induction_on generalizing I target ask with
  | ind k ih =>
    let hits := fun (p : Word α) a i =>
      let w := p ++ [a]
      decide (mark w (target.index w) ((tags i).index w) ∈ L)
    have view : View hits := View.all fun i => Cursor.compare rt target (tags i)
    let flag := fun p a => ask p a && decide (¬∃ i, hits p a i = true)
    have flags : View flag := asks.pair view fun b d => b && decide (¬∃ i, d i = true)
    obtain ⟨prev,mem,step⟩ := target.previous flags
    let more := fun i : Option I => i.elim target tags
    have fresh (p a) (yes : flag p a = true) :
        Function.Injective (fun i => color (p ++ [a]) ((more i).index (p ++ [a]))) := by
      simp only [flag,Bool.and_eq_true,decide_eq_true_eq] at yes
      let w := p ++ [a]
      have ne (i) : color w (target.index w) ≠ color w ((tags i).index w) := by
        intro eq
        exact yes.2 ⟨i,decide_eq_true ((classes w _ (target.le w) _ ((tags i).le w)).mpr eq)⟩
      rintro (_|i) (_|j) eq
      · rfl
      · exact (ne j eq).elim
      · exact (ne i eq.symm).elim
      · exact congrArg some (distinct p a yes.1 eq)
    have sub : Decodes X L prev more flag := by
      by_cases zero : k = 0
      · refine ⟨Unit,inferInstance,fun _ _ => (),_,
          View.letter.map (fun (_ : α) (_ : Option I → X) (_ : Unit) => ((),default)),
          fun p a _ _ _ _ => ⟨rfl,fun yes => ?_⟩⟩
        have := Fintype.card_le_of_injective _ (fresh p a yes)
        rw [Fintype.card_option] at this
        omega
      · exact ih (k-1) (by omega) prev more flag flags fresh (by rw [Fintype.card_option];omega)
    obtain ⟨S,inst,state,read,seen,ok⟩ := sub
    let pick := fun d : I → Bool => if h : ∃ i, d i = true then h.choose else default
    let back := fun (d : I → Bool) (b : Bool) (r : (Option I → X) → S → S × X)
        (z : I → X) (q : X × S) =>
      let old := r (fun i => i.elim q.1 z) q.2
      if b then ((old.2,old.1),q.1) else ((q.1,old.1),z (pick d))
    refine ⟨X × S,inferInstance,fun w y => (y (mem w),state w y),_,
      (view.pair flags back).pair seen (fun g d => g d),fun p a y z compatible known => ?_⟩
    let w := p ++ [a]
    have next (yes : flag p a = true) :
        ∀ i : Option I, i.elim (y (mem w)) z = y ((more i).index w) := by
      rintro (_|i)
      · exact congrArg y ((step p a).2.trans (ite_eq_left yes))
      · exact known (Bool.and_eq_true_iff.mp yes).1 i
    obtain ⟨rest,saved⟩ := ok p a y _ compatible next
    change (back _ _ _ _ _).1 = _ ∧ (_ → (back _ _ _ _ _).2 = _)
    by_cases yes : flag p a = true
    · simp only [back,ite_eq_left yes]
      exact ⟨Prod.ext ((saved yes).trans (congrArg y (step p a).1)) rest,fun _ => next yes none⟩
    simp only [back,ite_eq_right yes]
    refine ⟨Prod.ext (congrArg y ((step p a).2.trans (ite_eq_right yes))) rest,fun need => ?_⟩
    have found : ∃ i, hits p a i = true := by simpa [flag,need] using yes
    have hit : hits p a (pick (hits p a)) = true := by
      unfold pick
      rw [dite_eq_left found]
      exact found.choose_spec
    rw [known need]
    exact (compatible _ (target.le w) _ ((tags _).le w) (of_decide_eq_true hit)).symm

theorem recover (rt : L ∈ ℒ (CA_rt (Marked α))) [Fintype C]
    {color : Word α → ℕ → C} (classes : Classes L color) :
    ∃ (I : Type) (_ : Alphabet I) (T : I → TwoStageAdvice α X),
      ∀ w v, v.length = w.length → Respects L w v → ∃ i, (T i).advice w = v := by
  obtain ⟨S,inst,state,read,⟨D,fin,M,d,obs⟩,ok⟩ := decode (X := X) rt classes (Fintype.card C)
    (Cursor.last α) (fun _ : Unit => Cursor.absent α) (fun _ _ => true)
    (View.letter.map fun _ => true) (fun _ _ _ _ _ _ => rfl) (Nat.le_add_left ..)
  let N : FiniteStateTransducer D X :=
    ⟨S × X,fun q e => d e (fun _ => default) q.1,default,Prod.snd⟩
  let T := fun i : S => TwoStageAdvice.mk D M {N with q0 := (i,default)}
  refine ⟨S,inst,T,fun w v len compatible => ?_⟩
  let y := fun i => (value v i).getD default
  have run (p : Word α) (pre : p <+: w) (x : X) :
      N.scanr_q (state p y,x) (M.trace_rt p) = v.take p.length := by
    induction p using List.reverseRecOn generalizing x with
    | nil => rfl
    | append_singleton p a ih =>
      have inside : p.length < v.length := by simpa [len] using pre.length_le
      obtain ⟨old,out⟩ := ok p a y (fun _ => default)
        (fun i hi j hj eq => congrArg (fun b => b.getD default)
          (compatible _ pre i hi j hj eq)) (by simp [Cursor.absent_index,y,value])
      have move : N.δ (state (p ++ [a]) y,x) (M.trace (p ++ [a]) p.length) =
          (state p y,v[p.length]) := by
        change d _ _ _ = _
        rw [obs]
        refine Prod.ext old ((out rfl).trans ?_)
        rw [Cursor.index,Cursor.snoc]
        change (v[p.length]?).getD default = _
        rw [List.getElem?_eq_getElem inside];rfl
      rw [CArtTransducer.trace_rt_snoc,scanr_q_append]
      change N.scanr_q (N.δ (state _ y,x) _) _ ++ [N.f (N.δ _ _)] = _
      rw [move,ih ((List.prefix_append ..).trans pre),List.length_append,List.length_singleton,
        List.take_succ_eq_append_getElem inside]
  exact ⟨state w y,(run w List.prefix_rfl default).trans (List.take_of_length_le len.le)⟩

end CellularAutomata.PairMenu

namespace CellularAutomata.Advice

open PairMenu MenuLinks

attribute [local instance] pieceAlphabet

variable {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β} {c : ℕ}

theorem HasPairMenuAt.chunked (h : A.HasPairMenuAt (ℒ (CA_rt (Marked α))) c)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunkedAt c := by
  obtain ⟨L,test,⟨C,fin,color,classes⟩,hit⟩ := h
  obtain ⟨I,inst,T,read⟩ := recover (X := Piece β c) test classes
  refine Chunks.of_guesses_at graph (fun i w => ((T i).advice w).flatMap Subtype.val)
    (fun i => ⟨_,_,T i,_,fun x => x.property,fun _ => rfl⟩) (fun w => ?_)
  obtain ⟨v,len,eq,good⟩ := hit w
  obtain ⟨i,ok⟩ := read w v len good
  exact ⟨i,by rw [ok,eq]⟩

theorem chunkedAt_iff_closed_and_pairMenu :
    A.IsChunkedAt c ↔ Nonempty A.rt_closed ∧ A.HasPairMenuAt (ℒ (CA_rt (Marked α))) c :=
  ⟨fun h => ⟨h.chunked.closed_and_menu.1,h.pairMenu⟩,
    fun ⟨⟨cl⟩,h⟩ => h.chunked (A.graph_language_in_ca_rt cl)⟩

theorem chunked_iff_closed_and_pairMenu :
    A.IsChunked ↔ Nonempty A.rt_closed ∧ A.HasPairMenu (ℒ (CA_rt (Marked α))) := by
  rw [isChunked_iff_exists_chunkedAt,HasPairMenu]
  simp only [chunkedAt_iff_closed_and_pairMenu,exists_and_left]

end CellularAutomata.Advice
