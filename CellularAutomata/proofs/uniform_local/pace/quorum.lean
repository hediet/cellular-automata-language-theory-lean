import CellularAutomata.proofs.uniform_local.pace.selection
import CellularAutomata.proofs.uniform_local.pace.votes
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Charging even incorrect answers for a split

For each admissible annotated stem, the same positive fraction of sites
must answer all probes correctly. No effective description of those sites
is needed. At a split, an alternative answer used up a whole quorum of
sites in the old group; their votes cannot also count for the new group.

An archive supplies such sites for observations that can be read at a
common positive fraction of affordable cuts. This is a restriction on
the probes, unlike the all-probe hypothesis of `Survey.Bounded`.
-/

namespace CellularAutomata.UniformLocal.Pace

open CellAutomaton Readers

variable {α β X Y Z I : Type}

namespace Votes

def Quorum (π : X → α) (D : Word X → X → Prop)
    (tests : (Y : Type) → (Word X → X → Y) → Prop) (b : ℕ) (I : Type) :=
  ∃ S : Word X → X → Finset (ℕ × I),
    (∀ p a, D p a → p.length+1 ≤ b*(S p a).card ∧ ∀ j ∈ S p a, j.1 ≤ p.length) ∧
    ∀ (Y : Type) [Alphabet Y] (f : Word X → X → Y), tests Y f →
      ∃ V : CArtTransducer α (I → Y), ∀ p a, D p a → ∀ j ∈ S p a,
        V.trace (p.map π ++ [π a]) j.1 j.2 = f p a

variable [Alphabet I] [Alphabet Z]

private theorem joint [Alphabet Y] {n : ℕ} {v : ℕ → I → Z} {w : ℕ → I → Z × Y}
    (proj : ∀ t i, (w t i).1 = v t i) (z : Z) {x y : Y} (ne : x ≠ y) :
    (support n w (z,x)).card + (support n w (z,y)).card ≤ (support n v z).card := by
  have apart : Disjoint (support n w (z,x)) (support n w (z,y)) := by
    apply Finset.disjoint_left.mpr
    intro j left right
    exact ne (Prod.mk.inj ((Finset.mem_filter.mp left).2.symm.trans
      (Finset.mem_filter.mp right).2)).2
  have sub (a : Y) : support n w (z,a) ⊆ support n v z := by
    intro j hj
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨mem,(proj _ _).symm.trans (congrArg Prod.fst eq)⟩
  rw [← Finset.card_union_of_disjoint apart]
  exact Finset.card_le_card (Finset.union_subset (sub _) (sub _))

variable [Alphabet α] {π : X → α} {D : Word X → X → Prop}
  {tests : (Y : Type) → (Word X → X → Y) → Prop} {b : ℕ}

theorem Quorum.depth (h : Quorum π D tests b I) :
    Survey.Depth π D tests (b*Fintype.card I) (fun _ _ => some ()) := by
  obtain ⟨S,many,get⟩ := h
  let raw := fun (p : Word X) a => p.map π ++ [π a]
  have enough {Y : Type} [Alphabet Y] (V : CArtTransducer α (I → Y)) (p a) (ok : D p a)
      (y : Y) (all : ∀ j ∈ S p a, V.trace (raw p a) j.1 j.2 = y) :
      p.length+1 ≤ b*(support (p.length+1) (V.trace (raw p a)) y).card := by
    apply (many p a ok).1.trans
    apply Nat.mul_le_mul_left
    exact Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((many p a ok).2 j hj)),Finset.mem_univ _⟩,all j hj⟩
  suffices ∀ (k : ℕ) {Z : Type} [Alphabet Z] (tag : Word X → X → Option Z)
      (V : CArtTransducer α (I → Z)),
      (∀ p a z, D p a → tag p a = some z → ∀ j ∈ S p a, V.trace (raw p a) j.1 j.2 = z) →
      (∀ p a z, D p a → tag p a = some z →
        b*(support (p.length+1) (V.trace (raw p a)) z).card ≤ k*(p.length+1)) →
      Survey.Depth π D tests k tag by
    let V := (ca_trace_id_word α).map_project fun _ (_ : I) => ()
    refine this _ _ V (fun _ _ _ _ _ _ _ => Subsingleton.elim ..) ?_
    intro p a z _ _
    apply (Nat.mul_le_mul_left b (Finset.card_le_card (Finset.filter_subset ..))).trans
    rw [Finset.card_product,Finset.card_univ,Finset.card_range,mul_comm (p.length+1),mul_assoc]
  intro k
  induction k with
  | zero =>
    intro Z _ tag V agree budget
    rw [Survey.Depth]
    intro p a ok
    cases e : tag p a with
    | none => rfl
    | some z =>
      have := (enough V p a ok z (agree p a z ok e)).trans (budget p a z ok e)
      simp at this
  | succ k ih =>
    intro Z _ tag V agree budget
    rw [Survey.Depth]
    intro Y _ f probe
    obtain ⟨U,right⟩ := get Y f probe
    let W := (V ⨂ U).map_project (fun t i => (t.1 i,t.2 i))
    have pair (w : Word α) (t : ℕ) (i : I) :
        W.trace w t i = (V.trace w t i,U.trace w t i) := by
      unfold W
      rw [trace_of_map_project,Function.comp_apply,ca_zip_trac]
    obtain ⟨M,out⟩ := collect b W
    let g := fun (p : Word α) (a : α) z =>
      Finset.univ.filter fun y => (z,y) ∈ M.trace ⟬p ++ [a]⟭ p.length
    have obs : View g := ⟨_,inferInstance,M,fun s z => Finset.univ.filter fun y => (z,y) ∈ s,
      fun _ _ => rfl⟩
    have mem (p a z y) : y ∈ g (p.map π) (π a) z ↔
        p.length+1 ≤ b*(support (p.length+1) (W.trace (raw p a)) (z,y)).card := by
      have rule := (out (raw p a) (by simp [raw])).2 (z,y)
      simp only [raw,List.length_append,List.length_map,List.length_singleton,Nat.add_sub_cancel] at rule
      simpa only [g,Finset.mem_filter,Finset.mem_univ,true_and,List.length_map] using rule
    have both (p a z) (ok : D p a) (e : tag p a = some z) (j) (hj : j ∈ S p a) :
        W.trace (raw p a) j.1 j.2 = (z,f p a) := by
      rw [pair,agree p a z ok e j hj]
      exact congrArg (z,·) (right p a ok j hj)
    refine ⟨g,obs,fun p a z ok e =>
      (mem p a z _).mpr (enough W _ _ ok _ (both p a z ok e)),?_⟩
    let next := fun p a => Survey.branch (tag p a) (g (p.map π) (π a)) (f p a)
    have split (p a z y) (e : next p a = some (z,y)) :
        tag p a = some z ∧ 1 < (g (p.map π) (π a) z).card ∧ f p a = y := by
      cases eq : tag p a <;> simp [next,Survey.branch,eq,ite_eq_iff] at e
      obtain ⟨many,rfl,rfl⟩ := e
      exact ⟨rfl,many,rfl⟩
    apply ih next W
    · rintro p a ⟨z,y⟩ ok e
      obtain ⟨eq,_,rfl⟩ := split p a z y e
      exact both p a z ok eq
    rintro p a ⟨z,y⟩ ok e
    obtain ⟨eq,diff,_⟩ := split p a z y e
    obtain ⟨x,hx,ne⟩ := Finset.exists_mem_ne diff y
    have pays := (mem p a z x).mp hx
    have left := joint (n := p.length+1) (w := W.trace (raw p a)) (v := V.trace (raw p a))
      (fun t i => congrArg Prod.fst (pair _ t i)) z ne
    have total := (Nat.mul_le_mul_left b left).trans (budget p a z ok eq)
    rw [Nat.mul_add,Nat.succ_mul] at total
    omega

omit [Alphabet α] in
/-- A positive fraction of the entire trace cannot serve *all* probes at
every cut, even on a single long word. A capped clock separates the cuts,
and by causality no earlier table/tick pair can serve two different ages. -/
theorem Quorum.chain_bound [Alphabet X] (h : Quorum π D (fun _ => View) b I)
    (v : Word X) (ne : v ≠ []) (valid : ∀ p a, p ++ [a] <+: v → D p a) :
    v.length+1 ≤ 2*b*Fintype.card I := by
  let n := v.length
  let age (p : Word X) : Fin (n+1) := ⟨min p.length n,by omega⟩
  have clock : View (fun p (_ : X) => age p) := by
    apply View.letter.previous age (fun i _ => ⟨min (i.val+1) n,by omega⟩)
    intro p a
    apply Fin.ext
    simp only [age,List.length_append,List.length_singleton]
    omega
  obtain ⟨S,many,probes⟩ := h
  obtain ⟨V,answers⟩ := probes _ _ clock
  let group := fun i => S (v.take i) (v[i]?.getD default)
  have atCut (i : ℕ) (inside : i ∈ Finset.range n) :
      i+1 ≤ b*(group i).card ∧ ∀ j ∈ group i, j.1 ≤ i ∧
        (V.trace (v.map π) j.1 j.2).val = i := by
    have lt : i < v.length := Finset.mem_range.mp inside
    have len : (v.take i).length = i := List.length_take_of_le lt.le
    have ok := valid (v.take i) v[i] (by rw [← List.take_succ_eq_append_getElem lt]; exact List.take_prefix ..)
    simp only [group,List.getElem?_eq_getElem lt,Option.getD_some]
    have mass := many _ _ ok
    rw [len] at mass
    refine ⟨mass.1,fun j hj => ⟨mass.2 _ hj,?_⟩⟩
    have hit := answers _ _ ok j hj
    rw [← List.map_singleton,← List.map_append,← List.take_succ_eq_append_getElem lt,
      List.map_take] at hit
    have same : V.trace (v.map π) j.1 = V.trace ((v.map π).take (i+1)) j.1 := by
      rw [trace_eq_comp,trace_eq_comp,← Int.natCast_zero]
      exact LocalHorizon.comp_eq_take_of_cone _ _ _ _ _ (by have := mass.2 _ hj;omega)
    rw [same,hit]
    exact (congrArg (min · n) len).trans (min_eq_left lt.le)
  have apart : (Finset.range n : Set ℕ).PairwiseDisjoint group := by
    intro i hi k hk diff
    exact Finset.disjoint_left.mpr fun j u w =>
      diff (((atCut i hi).2 j u).2.symm.trans ((atCut k hk).2 j w).2)
  have count : ((Finset.range n).biUnion group).card ≤ n*Fintype.card I := by
    rw [← Finset.card_univ,← Finset.card_range n,← Finset.card_product,Finset.card_range]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (((atCut i hi).2 j mem).1.trans_lt (Finset.mem_range.mp hi)),Finset.mem_univ _⟩
  have total : (∑ i ∈ Finset.range (n+1), i) ≤ b*(n*Fintype.card I) := by
    rw [Finset.sum_range_succ',add_zero]
    apply (Finset.sum_le_sum fun i hi => (atCut i hi).1).trans
    rw [← Finset.mul_sum,← Finset.card_biUnion apart]
    exact Nat.mul_le_mul_left _ count
  have twice := Nat.mul_le_mul_right 2 total
  rw [Finset.sum_range_id_mul_two,Nat.add_sub_cancel] at twice
  apply Nat.le_of_mul_le_mul_right _ (List.length_pos_of_ne_nil ne)
  exact twice.trans_eq (by unfold n;ring)

end Votes

def Affordable (A : Advice α β) (c b : ℕ) (D : Word (α × β) → α × β → Prop)
    (cuts : Word (α × β) → α × β → Finset ℕ) :=
  ∀ p a, D p a → ∃ s : Word α,
    p ++ [a] <+: A.retainInput ((p ++ [a]).map Prod.fst ++ s) ∧
    p.length+1 ≤ b*(cuts p a).card ∧
    ∀ r ∈ cuts p a, 0 < r ∧ r+c*s.length ≤ p.length+1

def Plateau (D : Word X → X → Prop) (cuts : Word X → X → Finset ℕ) (Y : Type)
    (f : Word X → X → Y) :=
  ∃ C : CArtTransducer X Y, ∀ p a, D p a → ∀ r ∈ cuts p a,
    C.trace ((p ++ [a]).take r) (r-1) = f p a

variable [Alphabet α] [Alphabet β] {A : Advice α β} {b c : ℕ}

theorem Archives.quorum [Alphabet I] {F : I → Table (Option α) (Option (α × β))}
    (read : Archives A 2 c F) {D cuts} (pay : Affordable A c b D cuts) :
    Votes.Quorum Prod.fst D (Plateau D cuts) b I := by
  have sites (p : Word (α × β)) (a) : ∃ S : Finset (ℕ × I), D p a →
      p.length+1 ≤ b*S.card ∧ ∀ j ∈ S, j.1 ≤ p.length ∧ ∃ r ∈ cuts p a,
        0 < r ∧ r ≤ p.length+1 ∧
        endpoint (F j.2) (((p ++ [a]).map Prod.fst).take (j.1+1)) = root ((p ++ [a]).take r) := by
    by_cases ok : D p a
    · obtain ⟨s,pre,many,good⟩ := pay p a ok
      obtain ⟨S,size,hit⟩ := read.slots ((p ++ [a]).map Prod.fst) s (by simp) (cuts p a)
        (by simpa using good)
      refine ⟨S,fun _ => ⟨many.trans (Nat.mul_le_mul_left b size),fun j hj => ?_⟩⟩
      obtain ⟨lt,r,hr,eq⟩ := hit j hj
      obtain ⟨pos,afford⟩ := good r hr
      refine ⟨by simpa using lt,r,hr,pos,by omega,?_⟩
      obtain ⟨tail,part⟩ := pre
      rw [eq,← part,List.take_append_of_le_length (by simp;omega)]
    exact ⟨∅,fun yes => False.elim (ok yes)⟩
  choose S hit using sites
  refine ⟨S,fun p a ok => ⟨(hit p a ok).1,fun j hj => ((hit p a ok).2 j hj).1⟩,?_⟩
  rintro Y _ f ⟨C,plateau⟩
  refine ⟨ProdCA fun i => (F i).compile C,fun p a ok j hj => ?_⟩
  obtain ⟨lt,r,hr,pos,le,eq⟩ := (hit p a ok).2 j hj
  rw [List.map_append,List.map_singleton] at eq
  exact (Votes.answer F C (by simp;omega) pos (by simp;omega) eq).trans (plateau p a ok r hr)

theorem plateau_surveys (h : A.IsUniformlyLocallySimulatable) :
    ∃ c > 0, ∃ K, ∀ b D cuts, Affordable A c b D cuts →
      Survey.Depth Prod.fst D (Plateau D cuts) (b*K) (fun _ _ => some ()) := by
  obtain ⟨c,pos,I,_,_,read⟩ := archive h 2
  exact ⟨c,pos,Fintype.card I,fun _ _ _ pay => (read.quorum pay).depth⟩

end CellularAutomata.UniformLocal.Pace
