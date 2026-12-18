import CellularAutomata.proofs.advice_theory.chunks.edits
import CellularAutomata.proofs.advice_theory.chunks.spatial
import CellularAutomata.proofs.advice_theory.fractional.late
import CellularAutomata.proofs.uniform_local.pace.registers

/-!
# Reading exact forecasts on the last part of a word

Each prefix has a fixed finite bank of forecasts. At a sufficiently late
cut, compute all forecasts spatially in one LT prefix job. To its right
the trace records which forecasts extend which by one letter. The scan
can take *any* matching predecessor: its word is uniquely determined,
even if its index is not. No links before the cut are required.
-/

namespace CellularAutomata.Fractional

open CellAutomaton MarkedPrefix MenuTests UniformLocal.Readers

variable {α Γ I : Type} [Alphabet α] [Alphabet Γ] [Alphabet I]

def CoversNear (A : Advice α Γ) (D : ℕ) (B : I → Advice α Γ) : Prop :=
  ∀ p s : Word α, D*s.length ≤ p.length → ∃ i, B i p = rel_repr A p s

omit [Alphabet α] in
/-- The unrestricted version is exactly the unequal-length late-prefix
bound. Give misses a separate code since `Near` needs a bound on only
one of the two compared suffixes. -/
theorem near_iff_forecasts {A : Advice α Γ} :
    Near A ↔ ∃ (D : ℕ) (I : Type) (_ : Alphabet I) (B : I → Advice α Γ), CoversNear A D B := by
  classical
  constructor
  · rintro ⟨D,_,S,fin,code,same⟩
    let : Inhabited S := ⟨code 0 []⟩
    let suffix := fun (p : Word α) i => if h : ∃ s, code p.length (p ++ s) = i then
      h.choose else []
    let B := fun i => Advice.mk (fun p => rel_repr A p (suffix p i)) (by simp [rel_repr])
    refine ⟨D,S,inferInstance,B,fun p s short => ?_⟩
    let i := code p.length (p ++ s)
    have hit : ∃ t, code p.length (p ++ t) = i := ⟨s,rfl⟩
    refine ⟨i,Eq.symm (same p.length (p ++ s) (p ++ suffix p i) trivial (by simp)
      (by simpa using short.trans (Nat.le_add_right _ s.length)) (by simp) ?_)⟩
    rw [show suffix p i = hit.choose from dite_eq_left hit]
    exact hit.choose_spec.symm
  · rintro ⟨D,I,inst,B,cover⟩
    let good := fun (k : ℕ) w => ∃ i, B i (w.take k) = (A w).take k
    let code := fun k w => if h : good k w then some h.choose else none
    refine ⟨D+1,Nat.succ_pos _,Option I,inferInstance,code,?_⟩
    intro k u v _ le short eq tags
    have found : good k u := by
      rw [Nat.succ_mul] at short
      obtain ⟨i,h⟩ := cover (u.take k) (u.drop k)
        (by rw [List.length_drop,List.length_take_of_le le];omega)
      exact ⟨i,by simpa only [rel_repr,List.take_append_drop,List.length_take_of_le le] using h⟩
    unfold code at tags
    rw [dite_eq_left found] at tags
    split at tags
    next hit =>
      rw [← found.choose_spec,← hit.choose_spec]
      exact congrArg₂ (fun i p => B i p) (Option.some.inj tags) eq
    contradiction

/-- Exact coverage, but only for short continuations. In contrast to
`HasClosedPrefixCover`, the forecasts also have spatial LT producers. -/
def HasNearCover (A : Advice α Γ) : Prop :=
  ∃ (D : ℕ) (I : Type) (_ : Alphabet I) (B : I → Advice α Γ),
    (∀ i, Nonempty (B i).rt_closed) ∧ (∀ i, Nonempty (B i).IsLtAdvice) ∧ CoversNear A D B

namespace Reader

open FiniteStateTransducer

variable (B : I → Advice α Γ)

private def bank : Advice α (I → Γ) where
  f w := ProdCA.zipMany fun i => B i w
  len _ := by simp [ProdCA.zipMany]

omit [Alphabet α] in
private theorem column (w : Word α) (i : I) :
    (bank B w).map (· i) = B i w := by
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp [bank,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

private theorem parallel (lt : ∀ i, Nonempty (B i).IsLtAdvice) :
    Nonempty ((bank B).map some).IsLtAdvice := by
  let a := fun i => (lt i).some
  let d := Finset.univ.sup fun i => (a i).c
  let runs := fun i => Chunks.Spatial.snapshot (d := d) (a i)
    (Finset.le_sup (f := fun j => (a j).c) (Finset.mem_univ i))
  let C := ProdCA fun i => (runs i).C
  suffices t : (bank B).IsTimeAdvice (fun n => d*n) from
    ⟨Chunks.Spatial.linear (t.map some)⟩
  refine ⟨C,fun w => ?_⟩
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [List.getElem_map,List.getElem_range,ProdCA.comp]
  funext i
  have h := List.getElem_of_eq ((column B w i).trans ((runs i).spec w))
    (show j < ((bank B w).map (· i)).length by simpa using hj)
  simpa only [List.getElem_map,List.getElem_range] using h

open Classical in
private noncomputable def pick {Y : Type} [Inhabited Y] (bits : Y → Bool) :=
  if h : ∃ i, bits i = true then h.choose else default

private theorem picked {Y : Type} [Inhabited Y] {bits : Y → Bool} (h : ∃ i, bits i = true) :
    bits (pick bits) = true := by rw [pick,dite_eq_left h]; exact h.choose_spec

omit [Alphabet α] in
private theorem seen {P : Word α → Prop} [DecidablePred P] (h : Test P) :
    View (fun p a => decide (P (p ++ [a]))) := by
  obtain ⟨C,eq⟩ := h
  refine ⟨_,inferInstance,C.toCellAutomaton,id,fun p a => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [id,decide_eq_true_eq,← show (p ++ [a]).length-1 = p.length by simp,trace_L,eq]

def Edits (B : I → Advice α Γ) : Prop :=
  ∀ i j y, {w | B i w = B j w.dropLast ++ [y]} ∈ ℒ (CA_rt α)

omit [Alphabet I] in
theorem edits (closed : ∀ i, Nonempty (B i).rt_closed) : Edits B := by
  have exp (i) : Chunks.ClosedExpansion (B i).f :=
    ⟨_,_,B i,(closed i).some,fun y => [y],fun _ => List.flatMap_singleton' _⟩
  exact fun i j y => (exp i).edit_rt (exp j) [y]

private theorem moves (tests : Edits B) :
    ∃ back : Word α → α → I → I × Γ, View back ∧
      ∀ p a i, (∃ j y, B i (p ++ [a]) = B j p ++ [y]) →
        B i (p ++ [a]) = B (back p a i).1 p ++ [(back p a i).2] := by
  let bits := fun (p : Word α) a i (e : I × Γ) => decide (B i (p ++ [a]) = B e.1 p ++ [e.2])
  have obs : View bits := by
    apply View.all
    intro i
    apply View.all
    rintro ⟨j,y⟩
    have t := seen (Test.iff_rt.mpr (tests i j y))
    simpa only [bits,List.dropLast_concat] using t
  refine ⟨_,obs.map (fun f i => pick (f i)),fun p a i h => ?_⟩
  obtain ⟨j,y,eq⟩ := h
  exact of_decide_eq_true (picked (bits := bits p a i) ⟨(j,y),decide_eq_true eq⟩)

private noncomputable def cut (D : ℕ) : BoundedSelector where
  select n := if (RTCut.outer D).grid.start ≤ n then (RTCut.outer D).selector.lengths n else n
  bound n := by split; exact BoundedSelector.bound ..; exact le_rfl

private theorem budget (D n : ℕ) : D*(n-cut D n) ≤ cut D n := by
  by_cases h : (RTCut.outer D).grid.start ≤ n
  · have top := ((RTCut.outer D).grid_contains h).1
    change 2*D*n < (2*D+2)*((RTCut.outer D).selector.lengths n) at top
    simp only [cut,ite_eq_left h,Nat.mul_sub,Nat.sub_le_iff_le_add]
    nlinarith only [top]
  simp [cut,h]

private theorem producer {X Y : Type} [Alphabet X] [Alphabet Y] (D : ℕ)
    (C : CArtTransducer α X) {F : Advice α Y} (lt : F.IsLtAdvice) (z : Y) :
    Nonempty (Bent (RTCut.outer D).selector
      (C.advice.zip (prefixTransform (cut D) F z))) := by
  let b := RTCut.outer D
  let e := tracePrefix b C lt z
  refine ⟨⟨e.q,e.κ,e.d,max b.grid.start e.cutoff,e.width,e.startup,e.slack,e.source,?_⟩⟩
  intro w hw ne
  have eq : cut D w.length = b.selector.lengths w.length := ite_eq_left (le_of_max_le_left hw)
  simpa only [Advice.zip_apply,prefixTransform_apply,eq] using
    e.packets w (le_of_max_le_right hw) ne

private def scan {X : Type} [Alphabet X] (d : X → I × (I → I × Γ)) :
    FiniteStateTransducer (X × Option (I → Γ)) Γ where
  Q := Option I × Γ
  q0 := (none,default)
  δ q x :=
    let i := q.1.getD (d x.1).1
    let r := x.2.elim ((d x.1).2 i) (fun row => (i,row i))
    (some r.1,r.2)
  f := Prod.snd

private theorem copy {X : Type} [Alphabet X] (d : X → I × (I → I × Γ))
    (x : Word X) (v : Word (I → Γ)) (len : x.length = v.length) (i : I) (y : Γ) :
    (scan d).scanr_q (some i,y) (x ⨂ v.map some) = v.map (· i) := by
  induction v using List.reverseRecOn generalizing x y with
  | nil => simp [scanr_q]
  | append_singleton v b ih =>
    cases x using List.reverseRecOn with
    | nil => simp at len
    | append_singleton x a =>
      have size : x.length = v.length := by simpa using len
      rw [List.map_append,List.zip_append (by simp [size]),scanr_q_append,List.map_append]
      exact congrArg (· ++ [b i]) (ih x size (b i))

omit [Alphabet α] in
private theorem seed {X : Type} [Alphabet X] (d : X → I × (I → I × Γ))
    (C : CArtTransducer α X) (start : Word α → I)
    (first : ∀ p a, (d (C.trace ⟬p ++ [a]⟭ p.length)).1 = start (p ++ [a]))
    (w : Word α) (v : Word (Option (I → Γ))) (len : v.length = w.length) :
    (scan d).scanr (C.trace_rt w ⨂ v) =
      (scan d).scanr_q (some (start w),default) (C.trace_rt w ⨂ v) := by
  cases w using List.reverseRecOn with
  | nil => rfl
  | append_singleton p a =>
    cases v using List.reverseRecOn with
    | nil => simp at len
    | append_singleton v b =>
      rw [CArtTransducer.trace_rt_snoc,List.zip_append (by simp at len; simp [len]),
        scanr,scanr_q_append,scanr_q_append]
      let x := (C.trace ⟬p ++ [a]⟭ p.length,b)
      let q := (some (start (p ++ [a])),(default : Γ))
      have move : (scan d).δ (scan d).q0 x = (scan d).δ q x := by simp [scan,x,q,first]
      change (scan d).scanr_q ((scan d).δ (scan d).q0 x) _ ++
          [(scan d).f ((scan d).δ (scan d).q0 x)] =
        (scan d).scanr_q ((scan d).δ q x) _ ++ [(scan d).f ((scan d).δ q x)]
      rw [move]

/-- The decoder is total, but only has to return a chosen word if every
late prefix of that word occurs somewhere in the corresponding bank. -/
theorem read (D : ℕ) (tests : Edits B)
    (lt : ∀ i, Nonempty (B i).IsLtAdvice)
    (start : Word α → I) (obs : View fun p a => start (p ++ [a])) :
    ∃ U : Advice α Γ, SingleStageAt (RTCut.outer D) U ∧
      ∀ w v, B (start w) w = v →
        (∀ p s : Word α, p ++ s = w → D*s.length ≤ p.length → ∃ i, B i p = v.take p.length) →
        U w = v := by
  obtain ⟨back,steps,move⟩ := moves B tests
  obtain ⟨X,inst,C,d,trace⟩ := obs.pair steps Prod.mk
  let M := scan d
  let F := prefixTransform (cut D) ((bank B).map some) none
  refine ⟨_,.scan (producer D C (parallel B lt).some none).some M,fun w v full cover => ?_⟩
  let p := w.take (cut D w.length)
  let s := w.drop (cut D w.length)
  have join : p ++ s = w := List.take_append_drop ..
  have width : D*s.length ≤ p.length := by
    rw [show p.length = _ from selectedPrefix_length _ _]
    exact List.length_drop ▸ budget D w.length
  have size : v.length = w.length := by rw [← full,advice_len]
  let rows := (bank B p).map some
  have trail (r : Word α) (sub : r <+: s) (i : I) (x : Γ)
      (ok : B i (p ++ r) = v.take (p ++ r).length) :
      M.scanr_q (some i,x) (C.trace_rt (p ++ r) ⨂ (rows ++ List.replicate r.length none)) =
        v.take (p ++ r).length := by
    induction r using List.reverseRecOn generalizing i x with
    | nil =>
      simp only [List.append_nil,List.length_nil,List.replicate_zero] at ok ⊢
      rw [← ok]
      exact (copy d _ _ (by simp) i x).trans (column B p i)
    | append_singleton r a ih =>
      have prev := (List.prefix_append ..).trans sub
      obtain ⟨t,ht⟩ := prev
      have split : (p ++ r) ++ t = w := by rw [List.append_assoc,ht,join]
      have small : D*t.length ≤ (p ++ r).length := by
        have le : t.length ≤ s.length := by rw [← ht,List.length_append];omega
        exact (Nat.mul_le_mul_left D le).trans (width.trans (by simp))
      obtain ⟨j,old⟩ := cover _ _ split small
      have inside : (p ++ r).length < v.length := by
        have := sub.length_le
        rw [← join] at size
        simp only [List.length_append,List.length_singleton] at *
        omega
      rw [← List.append_assoc,List.length_append (bs := [a]),List.length_singleton,
        List.take_succ_eq_append_getElem inside] at ok
      let e := back (p ++ r) a i
      have next : B e.1 (p ++ r) ++ [e.2] = v.take (p ++ r).length ++ [v[(p ++ r).length]] :=
        (move _ _ i ⟨j,_,by rw [old];exact ok⟩).symm.trans ok
      obtain ⟨parent,out⟩ := List.append_singleton_inj.mp next
      rw [← List.append_assoc,CArtTransducer.trace_rt_snoc,List.length_append (bs := [a]),
        List.length_singleton,List.replicate_add,List.replicate_one,← List.append_assoc,
        List.zip_append (by simp [rows]),scanr_q_append]
      let z := C.trace ⟬(p ++ r) ++ [a]⟭ (p ++ r).length
      have step : M.δ (some i,x) (z,none) = (some e.1,e.2) := by
        simp only [M,scan,z,trace,e,Option.getD_some,Option.elim_none]
      change M.scanr_q (M.δ (some i,x) (z,none)) _ ++ [M.f (M.δ (some i,x) (z,none))] = _
      rw [step,ih ((List.prefix_append ..).trans sub) _ _ parent,
        List.length_append (bs := [a]),List.length_singleton,List.take_succ_eq_append_getElem inside]
      exact congrArg (v.take (p ++ r).length ++ ·) (congrArg (· :: []) out)
  have done := trail s List.prefix_rfl (start w) default (by rw [join,full,← size,List.take_length])
  rw [join,← size,List.take_length] at done
  change M.scanr (C.trace_rt w ⨂ F w) = v
  rw [seed d C start (fun p a => congrArg Prod.fst (trace p a)) w _ (advice_len ..)]
  rw [show s.length = w.length - cut D w.length from List.length_drop] at done
  exact done

end Reader

/-- No graph test for `A` is needed to produce the list. Shorten the
horizon so a further shortening by the reader stays in the original cover. -/
theorem CoversNear.realize {A : Advice α Γ} {D : ℕ} {B : I → Advice α Γ}
    (cover : CoversNear A D B) (tests : Reader.Edits B) (lt : ∀ i, Nonempty (B i).IsLtAdvice) :
    ∃ U : I → Advice α Γ, (∀ i, SingleStageAt (RTCut.outer (2*D+1)) (U i)) ∧
      CoversNear A (2*D+1) U := by
  let d := 2*D+1
  choose U stage read using fun i => Reader.read B d tests lt (fun _ => i)
    (View.letter.map fun _ => i)
  refine ⟨U,stage,fun p s short => ?_⟩
  obtain ⟨i,eq⟩ := cover p s ((Nat.mul_le_mul_right _ (show D ≤ d by unfold d;omega)).trans short)
  refine ⟨i,read i p _ eq ?_⟩
  rintro q r rfl small
  have total : D*(r ++ s).length ≤ q.length := by
    rw [List.length_append] at short
    unfold d at small
    rw [List.length_append]
    nlinarith only [short,small]
  obtain ⟨j,old⟩ := cover q (r ++ s) total
  exact ⟨j,by simp only [rel_repr,List.append_assoc,List.take_take,List.length_append,
    min_eq_left (Nat.le_add_right ..),old]⟩

/-- The individual forecasts need not be eliminable. It suffices to
recognize their one-letter edits. -/
theorem nearCover_iff_edits {A : Advice α Γ} :
    HasNearCover A ↔ ∃ (D : ℕ) (I : Type) (_ : Alphabet I) (B : I → Advice α Γ),
      Reader.Edits B ∧ (∀ i, Nonempty (B i).IsLtAdvice) ∧ CoversNear A D B := by
  constructor
  · rintro ⟨D,I,inst,B,cl,lt,cover⟩
    exact ⟨D,I,inst,B,Reader.edits B cl,lt,cover⟩
  rintro ⟨D,I,inst,B,tests,lt,cover⟩
  obtain ⟨U,stage,hit⟩ := cover.realize tests lt
  exact ⟨_,I,inst,U,fun i => (stage i).sound,fun i =>
    (restartable_iff_chunked.mp (.old ⟨1,.single (stage i)⟩)).lt,hit⟩

theorem HasNearCover.singleStage {A : Advice α Γ} (h : HasNearCover A)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × Γ))) : A ∈ singleStageAdvices α Γ := by
  obtain ⟨D,I,inst,B,cl,lt,cover⟩ := h
  let bits := fun w i => decide (B i w = A w)
  have tests : View (fun p a => bits (p ++ [a])) := by
    apply View.all
    intro i
    have t := (Test.iff_rt.mpr graph).read ((B i).rt_closed_retainInput (cl i).some)
    exact Reader.seen (P := fun w => B i w = A w)
      (t.congr fun w => A.zip_mem_graph_language_iff w _ (advice_len ..))
  obtain ⟨U,stage,ok⟩ := Reader.read B D (Reader.edits B cl) lt
    (fun w => Reader.pick (bits w)) (tests.map Reader.pick)
  have eq : U = A := by
    apply advice_eq_iff
    funext w
    apply ok
    · obtain ⟨i,eq⟩ := cover w [] (by simp)
      exact of_decide_eq_true (Reader.picked (bits := bits w)
        ⟨i,decide_eq_true (eq.trans (rel_repr_nil w))⟩)
    · rintro p s rfl hs
      exact cover p s hs
  exact ⟨_,eq ▸ stage⟩

end CellularAutomata.Fractional
