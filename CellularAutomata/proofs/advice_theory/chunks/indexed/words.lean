import Mathlib.Data.List.Lex
import CellularAutomata.proofs.advice_theory.chunks.indexed.tabulate
import CellularAutomata.proofs.advice_theory.chunks.smoothing.demand

/-! # Slicing, comparing and transforming indexed words -/

namespace CellularAutomata.Indexed

open MenuTests Advice.MenuLinks

set_option linter.concreteInstances false

variable {X α β I : Type} [Alphabet X] [Alphabet α] [Alphabet β]
  {v u : Word X → Word α} {n : Word X → ℕ}

namespace Letter

omit [Alphabet β] in
theorem choose [Fintype I] {i : Word X → I} (h : Letter i) {f : Word X → I → β}
    (g : ∀ j, Letter fun w => f w j) : Letter fun w => f w (i w) := by
  intro b
  exact (Test.any fun j => (h j).conj (g j b)).congr fun _ => by simp

theorem asRow [Collapsed] {f : Word X → α} (h : Letter f) :
    Row fun w => [f w] := by
  refine (Row.range (Qty.const 1) (fun w _ => f w) fun π _ => h.lift π).congr fun _ _ => ?_
  rfl

end Letter

namespace Row

omit [Alphabet α] in
theorem empty : Row (fun _ : Word X => ([] : Word α)) :=
  (input.flatMap fun _ => ([] : Word α)).congr fun _ _ => by simp

omit [Alphabet α] in
theorem replicate (h : Qty n) (a : α) : Row fun w => List.replicate (n w) a :=
  (Row.map h fun _ => a).congr fun _ _ => List.map_replicate

variable [Collapsed]

theorem take (h : Row v) (k : Qty n) : Row fun w => (v w).take (n w) := by
  refine build h.length (fun _ => List.length_take_le' ..) fun π i => ?_
  exact (Letter.branch (i.lt (k.lift π)) ((h.lift π).get i)
    (Letter.const none)).congr fun _ => List.getElem?_take.symm

theorem drop (h : Row v) (k : Qty n) : Row fun w => (v w).drop (n w) := by
  refine build h.length (by simp) fun π i => ?_
  exact ((h.lift π).get ((k.lift π).add i)).congr fun _ => List.getElem?_drop.symm

theorem dropLast (h : Row v) : Row fun w => (v w).dropLast :=
  (h.take (h.length.sub (Qty.const 1))).congr fun _ _ => List.dropLast_eq_take.symm

theorem append (h : Row v) (k : Row u) : Row fun w => v w ++ u w := by
  refine build (h.length.add k.length) (by simp) fun π i => ?_
  have l := (h.lift π).length
  exact (Letter.branch (i.lt l) ((h.lift π).get i)
    ((k.lift π).get (i.sub l))).congr fun _ => List.getElem?_append.symm

theorem zip {z : Word X → Word β} (h : Row v) (k : Row z) : Row fun w => v w ⨂ z w := by
  refine build h.length (by simp) fun π i => ?_
  exact ((((h.lift π).get i).pair ((k.lift π).get i)).map fun x =>
    match x.1,x.2 with
    | some a,some b => some (a,b)
    | _,_ => none).congr fun w => by
      simp only [List.zip_eq_zipWith,List.getElem?_zipWith]
      rfl

theorem branch {P : Word X → Prop} [DecidablePred P] (t : Test P)
    (h : Row v) (g : Row u) : Row fun w => if P w then v w else u w := by
  refine build (h.length.add g.length) (fun _ => by split <;> omega) fun π i => ?_
  exact (Letter.branch (t.pull π) ((h.lift π).get i) ((g.lift π).get i)).congr fun w => by
    by_cases e : P (w.map π) <;> simp [e]

theorem common (h : Row v) (g : Row u) :
    Qty fun w => (fork (v w) (u w)).length := by
  refine Qty.of_lt h.length (fun _ => (sides ..).1.length_le) fun π i => ?_
  have x := h.lift π
  have y := g.lift π
  refine ((i.lt x.length).conj ((x.take i.succ).pre y)).congr fun w => ?_
  dsimp only
  generalize v (w.map π) = r
  generalize u (w.map π) = s
  constructor
  · rintro ⟨lt,pre⟩
    have := (prefix_fork.mpr ⟨List.take_prefix ..,pre⟩).length_le
    rw [List.length_take] at this
    omega
  · intro lt
    obtain ⟨l,r⟩ := sides r s
    exact ⟨lt.trans_le l.length_le,
      (List.prefix_of_prefix_length_le (List.take_prefix ..) l
        ((List.length_take_le ..).trans lt)).trans r⟩

theorem meet (h : Row v) (g : Row u) : Row fun w => fork (v w) (u w) :=
  (h.take (h.common g)).congr fun _ _ => (List.prefix_iff_eq_take.mp (sides ..).1).symm

omit [Alphabet α] [Collapsed] in
private theorem lt_iff [LinearOrder α] (r s : Word α) :
    r < s ↔ ∃ i < s.length, r.take i = s.take i ∧ r[i]? < s[i]? := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => simp
    | cons b s => exact iff_of_true (by simp) ⟨0,by simp,rfl,by simp⟩
  | cons a r ih =>
    cases s with
    | nil => simp
    | cons b s =>
      rw [List.cons_lt_cons_iff]
      constructor
      · rintro (lt|⟨rfl,lt⟩)
        · exact ⟨0,by simp,rfl,by simpa⟩
        obtain ⟨i,le,eq,h⟩ := (ih s).mp lt
        exact ⟨i+1,by simpa,by simp [eq],by simpa⟩
      rintro ⟨_|i,le,eq,h⟩
      · exact .inl (by simpa using h)
      simp only [List.take_succ_cons,List.cons.injEq] at eq
      exact .inr ⟨eq.1,(ih s).mpr ⟨i,by simpa using le,eq.2,by simpa using h⟩⟩

theorem lt [LinearOrder α] (h : Row v) (g : Row u) : Test fun w => v w < u w := by
  simp only [lt_iff]
  refine g.length.ex fun π i => ?_
  have x := h.lift π
  have y := g.lift π
  exact ((x.take i).eq (y.take i)).conj (((x.get i).pair (y.get i)).test fun z => z.1 < z.2)

theorem advised {A : Advice α β} (h : Row v) (cl : A.rt_closed) :
    Row fun w => A (v w) := by
  refine build h.length (by simp) ?_
  intro Y _ i π pos
  have x := h.lift π
  have marks := (replicate pos true).append (replicate (x.length.sub pos) false)
  refine Letter.option fun b => ?_
  have lookup := (x.zip marks).read (Test.iff_rt.mpr (A.lookups_of_closed cl b))
  refine ((pos.lt x.length).conj lookup).congr fun w => ?_
  generalize v (w.map π) = r
  by_cases lt : i w < r.length
  · let s := List.replicate (i w) true ++ List.replicate (r.length-i w) false
    have size : s.length = r.length := by simp [s];omega
    have count : (r ⨂ s).countP Prod.snd = i w := by
      change (r ⨂ s).countP (id ∘ Prod.snd) = _
      rw [← List.countP_map,List.map_snd_zip size.le]
      simp [s,List.countP_replicate]
    rw [List.map_fst_zip size.ge,count,and_iff_right lt]
  rw [List.getElem?_eq_none (by simp;omega : (A r).length ≤ i w)]
  simp [lt]

omit [Alphabet β] in
theorem comp_empty {f : Word α → Word β} (g : Row f) (first : f [] = []) (h : Row v) :
    Row fun w => f (v w) := by
  obtain ⟨_,_,A,cl,emit,ok⟩ := g
  refine ((h.advised cl).flatMap emit).congr fun w _ => ?_
  by_cases e : v w = []
  · rw [e,first,List.eq_nil_of_length_eq_zero (advice_len A [])]
    rfl
  exact ok _ e

end Row

theorem Qty.comp_zero [Collapsed] {f : Word α → ℕ} (g : Qty f) (first : f [] = 0) (h : Row v) :
    Qty fun w => f (v w) := Row.comp_empty g (by simp [first]) h

end CellularAutomata.Indexed
