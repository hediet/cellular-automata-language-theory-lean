import CellularAutomata.proofs.advice_theory.chunks.projection

/-!
# Choosing a history without lookahead

Assume RT can separate disjoint direct images. For a total finite
choice, a witness of failure of one option and simultaneous witnesses
of failure of all the others give disjoint images. This gives a
real-time policy even when validity of a given choice is not RT.

For an RT policy check minimality at **every** prefix. There is
exactly one surviving history, so its last symbol can be recovered
by another separation, without general closure under direct images.
-/

namespace CellularAutomata.MenuTests

variable {X D : Type} [Alphabet X] [Alphabet D] {P : Word (X × D) → Prop}

theorem Projected.choose (sep : RtSeparatesImages) {legal : Word X → D → Prop}
    (bad : ∀ d, Projected fun w => ¬legal w d) (total : ∀ w, ∃ d, legal w d) :
    ∃ f : Word X → D, (∀ d, Test fun w => f w = d) ∧ ∀ w, legal w (f w) := by
  classical
  have const (p : Prop) : Test fun _ : Word X => p := Test.fold (fun _ _ => ()) () (fun _ => p)
  have none (s : Finset D) : Projected fun w => ∀ d ∈ s, ¬legal w d := by
    induction s using Finset.induction_on with
    | empty => exact (of_test (const True)).congr fun _ => by simp
    | @insert d s _ ih => exact ((bad d).conj ih).congr fun _ => by simp
  have pick (s : Finset D) (Q : Word X → Prop) (q : Test Q)
      (live : ∀ w, Q w → ∃ d ∈ s, legal w d) :
      ∃ f : Word X → D, (∀ d, Test fun w => f w = d) ∧ ∀ w, Q w → legal w (f w) := by
    induction s using Finset.induction_on generalizing Q with
    | empty =>
      exact ⟨fun _ => default,fun _ => const _,fun w h => by simpa using live w h⟩
    | @insert d s _ ih =>
      have either (w) (h : Q w) (no : ¬legal w d) : ∃ e ∈ s, legal w e := by
        obtain ⟨e,mem,yes⟩ := live w h
        exact ⟨e,(Finset.mem_insert.mp mem).resolve_left (by rintro rfl;contradiction),yes⟩
      obtain ⟨L,t,go,stay⟩ := sep ((of_test q).conj (bad d)) (none s) (by
        rintro w ⟨h,no⟩ rest
        obtain ⟨e,mem,yes⟩ := either w h no
        exact rest e mem yes)
      obtain ⟨f,tests,ok⟩ := ih _ (q.conj t) (by
        rintro w ⟨_,yes⟩
        by_contra! no
        exact stay w no yes)
      refine ⟨fun w => if L w then f w else d,fun e => ?_,fun w h => ?_⟩
      · refine ((t.conj (tests e)).disj (t.neg.conj (const (d = e)))).congr ?_
        intro w
        by_cases hit : L w <;> simp [hit]
      · dsimp only
        split
        next yes => exact ok w ⟨h,yes⟩
        next no => exact by_contra fun fail => no (go w ⟨h,fail⟩)
  obtain ⟨f,tests,ok⟩ := pick Finset.univ _ (const True) (fun w _ => by simpa using total w)
  exact ⟨f,tests,fun w => ok w trivial⟩

namespace Selection

private def last (w : Word (X × D)) := (w.getLast?.map Prod.snd).getD default

private def replace (d : D) (w : Word (X × D)) :=
  (markLast w).map fun z => if z.2 then (z.1.1,d) else z.1

omit [Alphabet X] [Alphabet D] in
private theorem replace_snoc (w : Word (X × D)) (a : X × D) (d : D) :
    replace d (w ++ [a]) = w ++ [(a.1,d)] := by
  simp only [replace,markLast,List.mapIdx_concat,List.map_append,List.map_singleton,
    List.length_append,List.length_singleton,decide_true,ite_true]
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [show i ≠ w.length by omega]

private def Best (P : Word (X × D) → Prop) (w : Word (X × D)) :=
  P w ∧ ∀ d, P (replace d w) → Fintype.equivFin D (last w) ≤ Fintype.equivFin D d

private def Run (P : Word (X × D) → Prop) (w : Word (X × D)) :=
  ∀ v, v <+: w → v ≠ [] → Best P v

private theorem last_test (ok : D → Prop) : Test (fun w : Word (X × D) => ok (last w)) := by
  refine (Test.fold (fun _ x => x.2) default ok).congr fun w => ?_
  cases w using List.reverseRecOn <;> simp [last,List.foldl_append]

private theorem run_test (h : Test P) : Test (Run P) := by
  have replace_test (d : D) : Test fun w => P (replace d w) := by
    obtain ⟨C,t⟩ := h.pull (fun z : (X × D) × Bool => if z.2 then (z.1.1,d) else z.1)
    exact ⟨C.preimageMarkLast,fun w => (C.preimageMarkLast_spec w).trans (t _)⟩
  have best : Test (Best P) := by
    apply h.conj
    apply Test.all
    intro d
    refine ((replace_test d).neg.disj
      (last_test (fun e => Fintype.equivFin D e ≤ Fintype.equivFin D d))).congr ?_
    exact fun w => or_iff_not_imp_left.trans (by simp)
  exact best.neg.somePrefix.neg.congr fun w => by simp [Run]

omit [Alphabet X] in
private theorem step (t : Word (X × D)) (a : X × D) :
    Run P (t ++ [a]) ↔ Run P t ∧ Best P (t ++ [a]) := by
  constructor
  · intro h
    exact ⟨fun v sub => h v (sub.trans (List.prefix_append ..)),h _ List.prefix_rfl (by simp)⟩
  rintro ⟨prev,now⟩ v sub ne
  rcases List.prefix_or_prefix_of_prefix sub (List.prefix_append ..) with le | ge
  · exact prev v le ne
  by_cases e : v = t
  · exact prev v (e ▸ List.prefix_rfl) ne
  have lt := lt_of_le_of_ne ge.length_le fun eq => e (ge.eq_of_length eq).symm
  rwa [sub.eq_of_length_le (by simp;omega)]

omit [Alphabet X] in
private theorem unique (u v : Word (X × D)) (hu : Run P u) (hv : Run P v)
    (eq : u.map Prod.fst = v.map Prod.fst) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simpa using eq
  | append_singleton u a ih =>
    cases v using List.reverseRecOn with
    | nil => simp at eq
    | append_singleton v b =>
      rw [step] at hu hv
      simp only [List.map_append,List.map_singleton,List.append_singleton_inj] at eq
      obtain rfl := ih _ hu.1 hv.1 eq.1
      have ab := hu.2.2 b.2 (by rw [replace_snoc,eq.2];exact hv.2.1)
      have ba := hv.2.2 a.2 (by rw [replace_snoc,← eq.2];exact hu.2.1)
      simp [last] at ab ba
      have same := (Fintype.equivFin D).injective (le_antisymm ab ba)
      rw [Prod.ext eq.2 same]

omit [Alphabet X] in
private theorem legal (nil : P []) {t : Word (X × D)} (h : Run P t) : P t := by
  by_cases ne : t = []
  · rwa [ne]
  exact (h _ List.prefix_rfl ne).1

omit [Alphabet X] in
private theorem next (nil : P []) (extend : ∀ t, P t → ∀ x, ∃ d, P (t ++ [(x,d)]))
    (t : Word (X × D)) (h : Run P t) (x : X) : ∃ d, Run P (t ++ [(x,d)]) := by
  classical
  let options := Finset.univ.filter fun d => P (t ++ [(x,d)])
  obtain ⟨e,he⟩ := extend t (legal nil h) x
  obtain ⟨d,hd,least⟩ := options.exists_min_image (Fintype.equivFin D)
    ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  refine ⟨d,(step ..).mpr ⟨h,(Finset.mem_filter.mp hd).2,fun j hj => ?_⟩⟩
  rw [replace_snoc] at hj
  simpa [last] using least j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

end Selection

open Selection in
/-- The only projection needed after imposing minimality is reading an
RT test on a single, total history with an RT graph. -/
theorem Test.select_with (h : Test P)
    (read : ∀ log : Word X → Word (X × D), (∀ w, (log w).map Prod.fst = w) →
      Test (fun t => log (t.map Prod.fst) = t) →
      ∀ Q, Test Q → Test fun w => Q (log w))
    (nil : P []) (extend : ∀ t, P t → ∀ x, ∃ d, P (t ++ [(x,d)])) :
    ∃ (log : Word X → Word (X × D)) (key : Word X → D),
      log [] = [] ∧ (∀ w, P (log w)) ∧ (∀ w, (log w).map Prod.fst = w) ∧
      (∀ p x, log (p ++ [x]) = log p ++ [(x,key (p ++ [x]))]) ∧
      ∀ d, Test fun w => key w = d := by
  have ex (w : Word X) : ∃ t, Run P t ∧ t.map Prod.fst = w := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨[],by simp [Run],rfl⟩
    | append_singleton w x ih =>
      obtain ⟨t,ht,rfl⟩ := ih
      obtain ⟨d,hd⟩ := Selection.next nil extend t ht x
      exact ⟨_,hd,by simp⟩
  choose log run letters using ex
  refine ⟨log,fun w => last (log w),by simpa using letters [],
    fun w => legal nil (run w),letters,?_,?_⟩
  · intro p x
    obtain ⟨d,hd⟩ := Selection.next nil extend _ (run p) x
    have e := unique _ _ (run (p ++ [x])) hd (by simp [letters])
    simp [e,last]
  · have graph : Test fun t => log (t.map Prod.fst) = t := by
      refine (run_test h).congr fun t => ⟨fun ok => unique _ _ (run _) ok (letters _),?_⟩
      exact fun eq => eq ▸ run _
    exact fun d => read log letters graph _ (last_test (· = d))

theorem Test.read_of_separation (sep : RtSeparatesImages) (log : Word X → Word (X × D))
    (letters : ∀ w, (log w).map Prod.fst = w) (graph : Test fun t => log (t.map Prod.fst) = t)
    (Q : Word (X × D) → Prop) (test : Test Q) : Test fun w => Q (log w) := by
  have read {R} (t : Test R) : Projected fun w => R (log w) := by
    refine ((graph.conj t).project Prod.fst).congr fun w => ?_
    constructor
    · rintro ⟨v,⟨eq,hit⟩,rfl⟩
      rwa [eq]
    · exact fun hit => ⟨_,⟨by rw [letters],hit⟩,letters w⟩
  exact (read test).decide sep (read test.neg)

theorem Test.select_of_separation (sep : RtSeparatesImages) (h : Test P)
    (nil : P []) (extend : ∀ t, P t → ∀ x, ∃ d, P (t ++ [(x,d)])) :
    ∃ (log : Word X → Word (X × D)) (key : Word X → D),
      log [] = [] ∧ (∀ w, P (log w)) ∧ (∀ w, (log w).map Prod.fst = w) ∧
      (∀ p x, log (p ++ [x]) = log p ++ [(x,key (p ++ [x]))]) ∧
      ∀ d, Test fun w => key w = d :=
  h.select_with (read_of_separation sep) nil extend

theorem Test.select (proj : RtLetterImages) (h : Test P)
    (nil : P []) (extend : ∀ t, P t → ∀ x, ∃ d, P (t ++ [(x,d)])) :
    ∃ (log : Word X → Word (X × D)) (key : Word X → D),
      log [] = [] ∧ (∀ w, P (log w)) ∧ (∀ w, (log w).map Prod.fst = w) ∧
      (∀ p x, log (p ++ [x]) = log p ++ [(x,key (p ++ [x]))]) ∧
      ∀ d, Test fun w => key w = d :=
  h.select_of_separation proj.separates nil extend

end CellularAutomata.MenuTests
