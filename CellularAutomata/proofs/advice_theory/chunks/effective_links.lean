import Mathlib.Computability.RE
import CellularAutomata.proofs.advice_theory.chunks.effective
import CellularAutomata.proofs.advice_theory.chunks.converse
import CellularAutomata.proofs.advice_theory.chunks.cuts
import CellularAutomata.proofs.advice_theory.chunks.edits

/-!
# Effective links for plain prefix menus

For positive slack we can check a proposed row by looking only at short
suffixes. Search the *finite* alphabet of moves, not all possible histories.
Every accepted row can be extended, so no backtracking is required. This
gives primitive recursive edit tests and separators, not real-time tests.
-/

namespace CellularAutomata.Advice

open MenuLinks

variable {α β X Y I : Type} {A : Advice α β} {K c : ℕ}

def primitiveTests (α : Type) [Primcodable α] : Set (Language α) :=
  {L | PrimrecPred fun w => w ∈ L}

def computableTests (α : Type) [Primcodable α] : Set (Language α) :=
  {L | ComputablePred fun w => w ∈ L}

namespace MenuSearch

section Choice

variable [Primcodable X] [Primcodable Y] [Fintype I] [Primcodable I]

private theorem table {u : X → I → Y} (h : ∀ i, Primrec fun x => u x i) : Primrec₂ u := by
  let e := Fintype.equivFin I
  have f : Primrec₂ fun i x => u x (e.symm i) := Primrec.fin_curry₁.mpr fun _ => h _
  exact (f.comp ((Primrec.dom_finite e).comp .snd) .fst).to₂.of_eq fun _ _ => by simp

variable {P : X → I → Prop}

private theorem relation (h : ∀ i, PrimrecPred fun x => P x i) : PrimrecRel P := by
  classical
  exact (table (u := fun x i => decide (P x i)) fun i => (h i).decide).primrecRel

private theorem someIndex (h : ∀ i, PrimrecPred fun x => P x i) :
    PrimrecPred fun x => ∃ i, P x i := by
  obtain ⟨l,_,all⟩ := Finite.exists_univ_list I
  exact ((relation h).swap.exists_mem_list.comp (.const l) .id).of_eq fun _ => by
    simp [Function.swap,all]

private theorem allIndices (h : ∀ i, PrimrecPred fun x => P x i) :
    PrimrecPred fun x => ∀ i, P x i := by
  obtain ⟨l,_,all⟩ := Finite.exists_univ_list I
  exact ((relation h).swap.forall_mem_list.comp (.const l) .id).of_eq fun _ => by
    simp [Function.swap,all]

private theorem pick [Inhabited I] (h : PrimrecRel P) :
    ∃ f : X → I, Primrec f ∧ ∀ x, (∃ i, P x i) → P x (f x) := by
  classical
  obtain ⟨l,_,all⟩ := Finite.exists_univ_list I
  let idx := fun x => l.findIdx fun i => decide (P x i)
  have search : Primrec idx := Primrec.list_findIdx (.const l) h.decide
  refine ⟨fun x => l.getD (idx x) default,(Primrec.list_getD _).comp (.const l) search,?_⟩
  rintro x ⟨i,hi⟩
  have found : idx x < l.length := List.findIdx_lt_length_of_exists ⟨i,all i,by simp [hi]⟩
  dsimp only
  rw [List.getD_eq_getElem _ _ found]
  exact of_decide_eq_true (List.findIdx_getElem (w := found))

end Choice

variable [Primcodable α] [Primcodable β]

private theorem log_of {D : Type} [Primcodable D] {next : Word (α × D) → α → D}
    (h : Primrec₂ next) :
    ∃ log : Word α → Word (α × D), Primrec log ∧ log [] = [] ∧
      (∀ w, (log w).map Prod.fst = w) ∧
      ∀ p a, log (p ++ [a]) = log p ++ [(a,next (log p) a)] := by
  let log := fun w : Word α => w.foldl (fun t a => t ++ [(a,next t a)]) []
  have step (p a) : log (p ++ [a]) = log p ++ [(a,next (log p) a)] := by
    simp [log,List.foldl_append]
  refine ⟨log,?_,rfl,?_,step⟩
  · have go : Primrec₂ fun t a => t ++ [(a,next t a)] :=
      (Primrec.list_concat.comp .fst (Primrec.snd.pair h)).to₂
    exact Primrec.list_foldl .id (.const [])
      (h := fun _ v => v.1 ++ [(v.2,next v.1 v.2)]) (Primrec.comp go .snd).to₂
  · intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton p a ih => simp [step,ih]

private theorem play_primrec [Primcodable I] [Finite I]
    [Primcodable (Move I β c)] [Finite (Move I β c)] :
    Primrec₂ (play (α := α) (β := β) (I := I) (c := c)) := by
  let read := fun (x : α × Move I β c) (s : I × Word β) =>
    ((x.2 s.1).1,(x.2 s.1).2.val ++ s.2)
  have run (t : Word (α × Move I β c)) (i : I) (z : Word β) :
      (t.foldr read (i,z)).2 = play t i ++ z := by
    induction t using List.reverseRecOn generalizing i z with
    | nil => rfl
    | append_singleton p a ih =>
      rw [List.foldr_append,play_snoc]
      exact (ih _ _).trans (List.append_assoc ..).symm
  have key : Primrec fun x : (α × Move I β c) × (I × Word β) => (x.1.2,x.2.1) :=
    (Primrec.snd.comp .fst).pair (Primrec.fst.comp .snd)
  have hr : Primrec₂ read :=
    (((Primrec.dom_finite (fun x : Move I β c × I => (x.1 x.2).1)).comp key).pair
      (Primrec.list_append.comp
        ((Primrec.dom_finite (fun x : Move I β c × I => (x.1 x.2).2.val)).comp key)
        (Primrec.snd.comp .snd))).to₂
  exact (Primrec.snd.comp (Primrec.list_foldr .fst (Primrec.snd.pair (.const []))
    (h := fun _ v => read v.1 v.2) (Primrec.comp hr .snd).to₂)).to₂.of_eq
      fun t i => by simp [run]

variable [Alphabet α] [Alphabet β]

private theorem ready_primrec [Primcodable X] [Fintype I] [Primcodable I]
    {p : X → Word α} {u : X → I → Word β} (ha : Primrec A.f) (pos : 0 < c)
    (hp : Primrec p) (hu : Primrec₂ u) :
    PrimrecPred fun x => Ready A c (p x) (u x) := by
  simp only [ready_iff pos]
  refine (someIndex fun i => Primrec.eq.comp (hu.comp .id (.const i)) (.const [])).and
    (PrimrecPred.and ?_ ?_)
  · have pre : PrimrecRel (fun x y : Word β => x <+: y) :=
      (Primrec.eq.comp .fst (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).of_eq
        fun _ => List.prefix_iff_eq_take.symm
    apply allIndices
    intro i
    apply allIndices
    intro j
    apply someIndex
    intro k
    have both (z : X → Word β) (hz : Primrec z) :=
      (pre.comp hz (hu.comp .id (.const i))).and (pre.comp hz (hu.comp .id (.const j)))
    simp only [fork_eq]
    exact (both _ (hu.comp .id (.const k))).and (allIndices fun a =>
      (both _ (Primrec.list_concat.comp (hu.comp .id (.const k)) (.const a))).not)
  · obtain ⟨rows,_,all⟩ := Finite.exists_univ_list I
    exact ((short_primrec A c ha).comp hp (Primrec.list_map (.const rows) hu)).of_eq
      fun _ => by simp [all]

attribute [local instance] pieceAlphabet

theorem link (h : A.HasPrefixMenu K c) (pos : 0 < c) (ha : Primrec A.f) :
    ∃ (I : Type) (_ : Fintype I) (u : Word α → I → Word β), A.LinkedMenu c u ∧
      ∀ i, Primrec fun w => u w i := by
  let I := Slot K
  let D := Move I β c
  let _ : Primcodable D := Primcodable.ofEquiv _ (Fintype.equivFin D)
  let ok := fun t : Word (α × D) => Ready A c (t.map Prod.fst) (play t)
  have test : PrimrecPred ok := ready_primrec ha pos
    (Primrec.list_map .id (Primrec.fst.comp .snd).to₂) play_primrec
  have check : PrimrecRel fun (x : Word (α × D) × α) d => ok (x.1 ++ [(x.2,d)]) :=
    test.comp (Primrec.list_concat.comp (Primrec.fst.comp .fst) ((Primrec.snd.comp .fst).pair .snd))
  obtain ⟨next,choose,works⟩ := pick check
  obtain ⟨log,coded,start,input,step⟩ := log_of choose.to₂
  have live (w : Word α) : ok (log w) := by
    induction w using List.reverseRecOn with
    | nil =>
      rw [start]
      exact ⟨⟨none,rfl⟩,fun _ _ => ⟨none,rfl⟩,fun _ => ⟨none,List.nil_prefix,by simp⟩⟩
    | append_singleton p a ih =>
      rw [step]
      apply works (log p,a)
      obtain ⟨d,hd⟩ := advance_ready h _ a _ ih
      exact ⟨d,by unfold ok;rw [List.map_append,play_snoc];exact hd⟩
  refine ⟨I,inferInstance,fun w => play (log w),⟨fun _ => by simp [start,play],?_,?_⟩,
    fun i => play_primrec.comp coded (.const i)⟩
  · intro w
    have good := live w
    unfold ok at good
    rw [input] at good
    obtain ⟨i,pre,len⟩ := good.2.2 []
    rw [List.append_nil] at pre
    exact ⟨i,pre.eq_of_length_le (by simpa using len)⟩
  · intro p a i
    dsimp only
    rw [step,play_snoc]
    exact ⟨(next (log p,a) i).1,_,(next (log p,a) i).2.property,rfl⟩

omit [Alphabet α] in
private theorem drop_last : Primrec (@List.dropLast α) :=
  (Primrec.list_take.comp (Primrec.nat_sub.comp .list_length (.const 1)) .id).of_eq
    fun _ => List.dropLast_eq_take.symm

omit [Alphabet α] in
theorem cuts [Fintype I] {u : Word α → I → Word β} (h : A.LinkedMenu c u)
    (hu : ∀ i, Primrec fun w => u w i) (ha : Primrec A.f) :
    A.HasSeparatedCutsAt (primitiveTests α) c := by
  classical
  let _ : Primcodable I := Primcodable.ofEquiv _ (Fintype.equivFin I)
  let R := Option I × Piece β c
  let _ : Primcodable R := Primcodable.ofEquiv _ (Fintype.equivFin R)
  let v := fun w (i : Option I) => i.elim (A w) (u w)
  have hv : Primrec₂ v := table (by rintro (_|i); exact ha; exact hu i)
  have edit : PrimrecRel fun (x : Word α × Option I) (r : R) =>
      v x.1 x.2 = v x.1.dropLast r.1 ++ r.2.val := by
    apply relation
    intro r
    exact Primrec.eq.comp hv (Primrec.list_append.comp
      (hv.comp (drop_last.comp .fst) (.const r.1)) (.const r.2.val))
  obtain ⟨read,hr,ok⟩ := pick edit
  refine CutColoring.of_rows none v (fun w i => read (w,i)) h.terminal.1
    (fun _ => rfl) ?_ (fun i r => Primrec.eq.comp (hr.comp (.pair .id (.const i))) (.const r))
  intro p a i
  obtain ⟨j,z,small,eq⟩ := h.terminal.2.2 p a i
  simpa using ok (p ++ [a],i) ⟨(j,⟨z,small⟩),by simpa [v] using eq⟩

end MenuSearch

variable [Alphabet α] [Alphabet β] [Primcodable α] [Primcodable β]

attribute [local instance] MenuLinks.pieceAlphabet

omit [Alphabet α] in
theorem HasSeparatedCutsAt.primrec (h : A.HasSeparatedCutsAt (primitiveTests α) c) :
    Primrec A.f := by
  obtain ⟨I,fin,D,sep⟩ := h
  classical
  let : Inhabited I := ⟨D.last⟩
  let _ : Primcodable I := Primcodable.ofEquiv _ (Fintype.equivFin I)
  let M := Move I β c
  let _ : Primcodable M := Primcodable.ofEquiv _ (Fintype.equivFin M)
  obtain ⟨n,pos,b,test,reads⟩ := sep.probes
    ⟨{_w : Word α | true = true},Primrec.eq.comp (.const true) (.const true)⟩
  have hb : Primrec b := by
    apply Primrec.fin_curry.mpr
    apply MenuSearch.table
    intro i
    have hi : PrimrecPred fun w => b w i = true := test i
    simpa using hi.decide
  obtain ⟨u,empty,done,step⟩ := reads.rows
  choose parent emit small run using step
  let move := fun x i => (parent x i,(⟨emit x i,small x i⟩ : Piece β c))
  have next : Primrec₂ fun (t : Word (α × M)) a => move (b (t.map Prod.fst ++ [a])) :=
    ((Primrec.dom_finite move).comp (hb.comp (Primrec.list_concat.comp
      (Primrec.list_map .fst (Primrec.fst.comp .snd).to₂) .snd))).to₂
  obtain ⟨log,coded,start,input,advance⟩ := MenuSearch.log_of next
  have value (w : Word α) (i : I) : play (log w) i = u w i := by
    induction w using List.reverseRecOn generalizing i with
    | nil => rw [start,empty];rfl
    | append_singleton p a ih =>
      rw [advance,input,play_snoc,run _ i p a rfl]
      exact congrArg (· ++ _) (ih _)
  exact (MenuSearch.play_primrec.comp coded (.const D.last)).of_eq fun w =>
    (value w _).trans (done w)

theorem prefixMenu_iff_primitiveEditsAt (ha : Primrec A.f) (pos : 0 < c) :
    (∃ K, A.HasPrefixMenu K c) ↔ A.HasMenuInAt (primitiveTests α) c := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨I,fin,u,linked,hu⟩ := MenuSearch.link h pos ha
    exact ⟨I,fin,u,linked,fun i j z _ => Primrec.eq.comp (hu i)
      (Primrec.list_append.comp ((hu j).comp MenuSearch.drop_last) (.const z))⟩
  · rintro ⟨_,_,_,linked,_⟩
    exact ⟨_,linked.prefixMenu⟩

theorem prefixMenu_iff_primitiveCutsAt (ha : Primrec A.f) (pos : 0 < c) :
    (∃ K, A.HasPrefixMenu K c) ↔ A.HasSeparatedCutsAt (primitiveTests α) c := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨I,fin,u,linked,hu⟩ := MenuSearch.link h pos ha
    exact MenuSearch.cuts linked hu ha
  exact fun h => prefixMenu_iff_separatedCutsAt.mpr (h.mono (Set.subset_univ _))

theorem primitiveCuts_iff :
    A.HasSeparatedCuts (primitiveTests α) ↔ Primrec A.f ∧ ∃ K c, A.HasPrefixMenu K c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨h.primrec,prefixMenu_iff_separatedCuts.mpr ⟨c,h.mono (Set.subset_univ _)⟩⟩
  · rintro ⟨ha,K,c,h⟩
    exact ⟨c+1,(prefixMenu_iff_primitiveCutsAt ha (Nat.succ_pos c)).mp ⟨K,h.slack (Nat.le_succ c)⟩⟩

theorem prefixMenu_iff_primitiveEdits (cl : A.rt_closed) :
    (∃ K c, A.HasPrefixMenu K c) ↔ A.HasMenuIn (primitiveTests α) := by
  constructor
  · rintro ⟨K,c,h⟩
    exact ⟨c+1,(prefixMenu_iff_primitiveEditsAt (A.primrec_of_rt_closed cl)
      (Nat.succ_pos c)).mp ⟨K,h.slack (Nat.le_succ c)⟩⟩
  · rintro ⟨c,_,_,_,linked,_⟩
    exact ⟨_,c,linked.prefixMenu⟩

/-- Raising zero slack to one is enough. No extra slack is needed at
any positive slope, even for a primitive recursive choice of all links. -/
theorem prefixMenu_iff_primitiveCuts (cl : A.rt_closed) :
    (∃ K c, A.HasPrefixMenu K c) ↔ A.HasSeparatedCuts (primitiveTests α) :=
  (and_iff_right (A.primrec_of_rt_closed cl)).symm.trans primitiveCuts_iff.symm

omit [Alphabet α] [Primcodable β] in
theorem computableCuts_zero_iff :
    A.HasSeparatedCutsAt (computableTests α) 0 ↔
    ∃ (d : A.finite_free_disclosure) (_ : Primcodable d.Δ), Computable d.probe.value := by
  classical
  constructor
  · rintro ⟨I,fin,D,sep⟩
    let : Inhabited I := ⟨D.last⟩
    obtain ⟨n,pos,b,test,reads⟩ := sep.probes
      ⟨{_w : Word α | true = true},(Primrec.eq.comp (.const true) (.const true)).computablePred⟩
    have code : Computable b := by
      have bit (i : Fin n) : Computable fun w => b w i := by
        have hi : ComputablePred fun w => b w i = true := test i
        simpa using hi.decide
      exact (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn bit)).of_eq
        fun w => by funext i;simp
    obtain ⟨u,empty,done,step⟩ := reads.rows
    let probe : A.FreeProbe (Fin n → Bool) := ⟨b⟩
    obtain ⟨M,f,width,run⟩ := scan_of_updates empty probe step D.last
    let N := M.map_output (fun x => (f x).headD default)
    have spec (w) : N.scanr (probe.disclosure w) = A w := by
      unfold N
      rw [FiniteStateTransducer.map_output_spec,Function.comp_apply,
        map_eq_of_unit_chunks width _ (by rw [run,done];simp),run,done]
    exact ⟨⟨_,probe,N,spec⟩,inferInstance,code⟩
  · rintro ⟨d,inst,code⟩
    let u := fun w q => d.M.scanr_q q (d.probe.disclosure w)
    let move := fun x q =>
      let j := d.M.δ q x
      (j,(⟨[d.M.f j],le_rfl⟩ : Piece β 0))
    refine CutColoring.of_rows d.M.q0 u (fun w => move (d.probe.value w)) (fun _ => rfl)
      d.spec ?_ ?_
    · intro p a i
      dsimp only [u]
      rw [FreeProbe.disclosure_snoc,FiniteStateTransducer.scanr_q_append]
      rfl
    · intro i r
      exact ((Primrec.dom_finite (fun x => decide (move x i = r))).to_comp.comp code).computablePred

end CellularAutomata.Advice
