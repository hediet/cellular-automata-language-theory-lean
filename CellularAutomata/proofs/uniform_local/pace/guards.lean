import CellularAutomata.proofs.uniform_local.fan

/-!
# Guarding against early predictions

At each prefix a fixed bank may guess an entire future bit string.
Charge a still correct guess its age plus two. The two next bits split
the surviving guesses, so the cheaper bit keeps the total bounded on
the whole input tree. The colouring is causal, not claimed to be RT.

Alternatively, use independent bits. One exceptional set suffices for
all prediction times and all guessed lengths on a fixed word. Its size
has no factor proportional to the length of the word.
-/

namespace CellularAutomata.UniformLocal.Pace.Guards

open LabelTree

variable {α I : Type} [Fintype I] (f : Word (α × Bool) → I → Word Bool)

def Safe (v : Word (α × Bool)) (slack : ℕ → ℕ) :=
  ∀ j ≤ v.length, ∀ t i, (v.take j).map Prod.snd <+: f (v.take t) i → j ≤ t + slack j

private def weight (v : Word (α × Bool)) (t : ℕ) (i : I) :=
  if v.map Prod.snd <+: f (v.take t) i then v.length-t+2 else 0

private def mass (v : Word (α × Bool)) :=
  ∑ t ∈ Finset.range (v.length+1), ∑ i, weight f v t i

omit [Fintype I] in
private theorem split (v : Word (α × Bool)) (a : α) (t : ℕ) (le : t ≤ v.length) (i : I) :
    2*(weight f (v ++ [(a,false)]) t i + weight f (v ++ [(a,true)]) t i) ≤
      3*weight f v t i := by
  have sub (b : Bool) (h : v.map Prod.snd ++ [b] <+: f (v.take t) i) :
      v.map Prod.snd <+: f (v.take t) i := (List.prefix_append ..).trans h
  have apart (h : v.map Prod.snd ++ [false] <+: f (v.take t) i)
      (k : v.map Prod.snd ++ [true] <+: f (v.take t) i) : False := by
    rw [List.prefix_iff_eq_take,List.length_append,List.length_singleton] at h k
    simpa using h.trans k.symm
  simp only [weight,List.length_append,List.length_singleton,List.map_append,List.map_singleton,
    List.take_append_of_le_length le]
  split_ifs <;> first | omega | solve_by_elim

private theorem step (v : Word (α × Bool)) (a : α) :
    2*(mass f (v ++ [(a,false)]) + mass f (v ++ [(a,true)])) ≤
      3*mass f v + 8*Fintype.card I := by
  let row := fun b t => ∑ i, weight f (v ++ [(a,b)]) t i
  have last (b) : row b (v.length+1) ≤ 2*Fintype.card I := by
    calc
      _ ≤ ∑ _ : I, 2 := Finset.sum_le_sum fun i _ => by simp [weight]; split <;> omega
      _ = _ := by simp [mul_comm]
  have old : 2*((∑ t ∈ Finset.range (v.length+1), row false t) +
      ∑ t ∈ Finset.range (v.length+1), row true t) ≤ 3*mass f v := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum,mass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    unfold row
    rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => split f v a t (Nat.le_of_lt_succ (Finset.mem_range.mp ht)) i
  have next (b) : mass f (v ++ [(a,b)]) =
      (∑ t ∈ Finset.range (v.length+1), row b t) + row b (v.length+1) := by
    rw [mass,List.length_append,List.length_singleton,Finset.sum_range_succ]
  rw [next,next]
  have := last false
  have := last true
  omega

private def paint : Word α → Word (α × Bool) :=
  List.reverseRec (motive := fun _ : Word α => Word (α × Bool)) [] fun _ a v =>
    v ++ [(a,if mass f (v ++ [(a,true)]) < mass f (v ++ [(a,false)]) then true else false)]

private theorem snoc (p : Word α) (a : α) :
    ∃ b, paint f (p ++ [a]) = paint f p ++ [(a,b)] ∧
      4*mass f (paint f (p ++ [a])) ≤ 3*mass f (paint f p) + 8*Fintype.card I := by
  have h := step f (paint f p) a
  simp only [paint,List.reverseRec_concat]
  refine ⟨_,rfl,?_⟩
  unfold paint at h
  split <;> omega

theorem causal :
    ∃ G : Advice α (α × Bool), G.causal ∧ (∀ p, (G p).map Prod.fst = p) ∧
      ∀ p, Safe f (G p) (fun _ => 8*Fintype.card I) := by
  have ready (p : Word α) : (paint f p).map Prod.fst = p ∧
      mass f (paint f p) ≤ 8*Fintype.card I := by
    induction p using List.reverseRecOn with
    | nil =>
      simp only [paint,List.reverseRec_nil]
      constructor
      · rfl
      simp [mass,weight];omega
    | append_singleton p a ih =>
      obtain ⟨b,eq,h⟩ := snoc f p a
      exact ⟨by rw [eq,List.map_append,ih.1];rfl,by omega⟩
  have len (p) : (paint f p).length = p.length := by simpa using congrArg List.length (ready p).1
  have pre (p : Word α) (j : ℕ) : paint f (p.take j) = (paint f p).take j := by
    induction p using List.reverseRecOn with
    | nil => simp [len]
    | append_singleton p a ih =>
      by_cases small : j ≤ p.length
      · obtain ⟨b,eq,_⟩ := snoc f p a
        rw [List.take_append_of_le_length small,eq,List.take_append_of_le_length
          (by rwa [len] : j ≤ (paint f p).length),ih]
      rw [List.take_of_length_le (by simp;omega : (p ++ [a]).length ≤ j),
        List.take_of_length_le (by rw [len];simp;omega)]
  refine ⟨⟨paint f,len⟩,fun p => ⟨len p,pre p⟩,fun p => (ready p).1,?_⟩
  intro p j le t i hit
  change ((paint f p).take j).map Prod.snd <+: f ((paint f p).take t) i at hit
  change j ≤ (paint f p).length at le
  change j ≤ t + 8*Fintype.card I
  by_cases lt : t < j
  · let v := paint f (p.take j)
    have size : v.length = j := by rw [show v = _ from (pre p j),List.length_take_of_le le]
    have keep : v.map Prod.snd <+: f (v.take t) i := by
      simpa only [v,pre,List.take_take,min_eq_left lt.le] using hit
    have one : weight f v t i ≤ mass f v := by
      apply le_trans (Finset.single_le_sum (f := weight f v t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun r => ∑ x, weight f v r x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have upper := one.trans (ready (p.take j)).2
    rw [weight,ite_eq_left keep,size] at upper
    omega
  omega

open Classical in
private noncomputable def bad (p : Word α) (q j h : ℕ) :=
  (labels p.length).filter fun x : Word Bool => ∃ (t : ℕ) (i : I),
    x.take j <+: f ((p ⨂ x).take t) i ∧ t + q + (p.length-j) < h

private theorem slice (p : Word α) (q j h : ℕ) (le : j ≤ p.length) (limit : h ≤ p.length) :
    (bad f p q j h).card * 2^q ≤ Fintype.card I * 2^h := by
  classical
  by_cases hq : h < q
  · have empty : bad f p q j h = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨_,t,i,_,lt⟩ := Finset.mem_filter.mp hx
      omega
    simp [empty]
  let short := (Finset.range (h-q)).biUnion labels
  have size : short.card ≤ 2^(h-q) := Finset.card_biUnion_le.trans (by
    simp only [labels_size,Nat.geomSum_eq (by decide : 2 ≤ 2),Nat.reduceSub,Nat.div_one]
    exact Nat.sub_le _ _)
  let restore := fun z : I × Word Bool =>
    let t := z.2.length - (p.length-j)
    (f ((p ⨂ z.2).take t) z.1).take j ++ z.2.drop t
  have sub : bad f p q j h ⊆ (Finset.univ ×ˢ short).image restore := by
    intro x hx
    obtain ⟨mem,t,i,hit,lt⟩ := Finset.mem_filter.mp hx
    have len := mem_labels.mp mem
    let z := x.take t ++ x.drop j
    have parts : z.length = t+(p.length-j) := by
      simp [z,len,min_eq_left (show t ≤ p.length by omega)]
    refine Finset.mem_image.mpr ⟨(i,z),Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨z.length,Finset.mem_range.mpr (by omega),mem_labels.mpr rfl⟩⟩,?_⟩
    have known : (x.take t).length = t := List.length_take_of_le (by omega)
    have read : (p ⨂ z).take t = (p ⨂ x).take t := by
      simp only [List.zip_eq_zipWith,List.take_zipWith,z,List.take_left' known]
    have written := List.prefix_iff_eq_take.mp hit
    rw [List.length_take_of_le (by omega)] at written
    simp only [restore,parts,Nat.add_sub_cancel,read,← written]
    rw [show z.drop t = x.drop j from List.drop_left' known,List.take_append_drop]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_product,Finset.card_univ] at bound
  exact (Nat.mul_le_mul_right (2^q) (bound.trans (Nat.mul_le_mul_left _ size))).trans_eq
    (by rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)])

private theorem random_with (p : Word α) (q : ℕ) (h : ℕ → ℕ)
    (le : ∀ j ≤ p.length, h j ≤ p.length) :
    ∃ E : Finset (Word Bool),
      E.card * 2^q ≤ Fintype.card I * ∑ j ∈ Finset.range (p.length+1), 2^h j ∧
      ∀ x, x.length = p.length → x ∉ E →
        Safe f (p ⨂ x) (fun j => q+(p.length-h j)) := by
  classical
  let E := (Finset.range (p.length+1)).biUnion fun j => bad f p q j (h j)
  refine ⟨E,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have bound := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact slice f p q j _ bound (le j bound)
  intro x len clean j le t i hit
  have small : j ≤ p.length := by simpa [len] using le
  by_contra! lt
  apply clean
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le small),Finset.mem_filter.mpr
    ⟨mem_labels.mpr len,t,i,?_,by omega⟩⟩
  rwa [List.map_take,List.map_snd_zip len.le] at hit

theorem random (p : Word α) (q : ℕ) :
    ∃ E : Finset (Word Bool), E.card * 2^q ≤ 2*Fintype.card I * 2^p.length ∧
      ∀ x, x.length = p.length → x ∉ E →
        Safe f (p ⨂ x) (fun j => q+(p.length-j)) := by
  obtain ⟨E,size,ok⟩ := random_with f p q id (fun _ le => le)
  refine ⟨E,size.trans ?_,ok⟩
  simp only [id,Nat.geomSum_eq (by decide : 2 ≤ 2),Nat.reduceSub,Nat.div_one]
  exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by rw [pow_succ];ring)

/-- Constant tolerance at every prefix, rather than increasing tolerance
away from the end. The price is a union bound over all prefixes. -/
theorem random_all (p : Word α) (q : ℕ) :
    ∃ E : Finset (Word Bool),
      E.card * 2^q ≤ Fintype.card I * (p.length+1) * 2^p.length ∧
      ∀ x, x.length = p.length → x ∉ E → Safe f (p ⨂ x) (fun _ => q) := by
  simpa [mul_assoc] using random_with f p q (fun _ => p.length) (fun _ _ => le_rfl)

end CellularAutomata.UniformLocal.Pace.Guards
