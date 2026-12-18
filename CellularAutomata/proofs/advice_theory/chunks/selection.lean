import CellularAutomata.proofs.advice_theory.chunks.projection

/-!
# Choosing a history without lookahead

Assume RT is closed under direct letter images. A real-time test of the
current annotated history, with at least one legal choice at each step,
admits a causal real-time strategy. Impose a fixed priority on the next
letter and check minimality at **every** prefix. Only then is it safe to
forget the choice track: there is exactly one surviving history.
-/

namespace CellularAutomata.MenuTests

variable {X D : Type} [Alphabet X] [Alphabet D] {P : Word (X × D) → Prop}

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
theorem Test.select (proj : RtLetterImages) (h : Test P)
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
  · intro d
    refine (((run_test h).conj (last_test (· = d))).image proj Prod.fst).congr fun w => ?_
    constructor
    · rintro ⟨t,⟨ok,hit⟩,rfl⟩
      dsimp only
      rwa [unique _ _ (run _) ok (letters _)]
    · exact fun eq => ⟨_,⟨run w,eq⟩,letters w⟩

end CellularAutomata.MenuTests
