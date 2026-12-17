import CellularAutomata.proofs.uniform_local.menu

/-!
# Prefix menus as a geometric closure property

Predictions can be fed to the next stage. To charge an output prefix
to a prediction without double counting, use a longest possible input
witness for that prefix. The prediction itself then recovers the length
of this witness.
-/

namespace CellularAutomata.UniformLocal.SlopeMenu

variable {α β γ : Type} {A : Advice α β}

theorem of_variation [DecidableEq β] (h : A.finite_future_variation) : SlopeMenu A := by
  obtain ⟨K,bound⟩ := h
  refine ⟨1,K,by decide,fun v => ?_⟩
  have finite := Set.finite_of_encard_le_coe (bound v)
  refine ⟨finite.toFinset,?_,?_⟩
  · have size := bound v
    rw [← finite.coe_toFinset,Set.encard_coe_eq_coe_finsetCard] at size
    exact ENat.natCast_le_natCast.mp size
  rintro _ ⟨tail,rfl⟩
  refine ⟨(A (v ++ tail)).take v.length,finite.mem_toFinset.mpr ⟨tail,Set.mem_univ _,rfl⟩,
    ?_,List.take_prefix _ _⟩
  rw [List.length_take,advice_len,List.length_append,depth]
  omega

theorem comp {B : Advice β γ} (h : SlopeMenu A) (g : SlopeMenu B) :
    SlopeMenu (A.compose B) := by
  classical
  obtain ⟨D,K,hD,first⟩ := h
  obtain ⟨E,L,_,second⟩ := g
  choose menu size cover using second
  refine ⟨D+E*(D+1),K*L,by omega,fun v => ?_⟩
  obtain ⟨s,bound,hit⟩ := first v
  refine ⟨s.biUnion menu,(Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => size u)).trans
    (Nat.mul_le_mul_right _ bound),?_⟩
  intro w hw
  obtain ⟨u,hu,left,pre⟩ := hit w hw
  obtain ⟨z,hz,right,sub⟩ := cover u _ pre
  refine ⟨z,Finset.mem_biUnion.mpr ⟨u,hu,hz⟩,?_,sub⟩
  rw [depth,advice_len] at right
  rw [depth] at left
  rw [depth,Nat.add_mul,Nat.mul_assoc E]
  have := hw.length_le
  have step : w.length-u.length+1 ≤ (D+1)*(w.length-v.length+1) := by
    rw [Nat.succ_mul];omega
  have := Nat.mul_le_mul_left E step
  omega

theorem lift [Alphabet γ] (h : SlopeMenu A) (π : γ → α) :
    SlopeMenu (A.lift π).retainInput := by
  classical
  obtain ⟨D,K,hD,menus⟩ := h
  refine ⟨D,K,hD,fun v => ?_⟩
  obtain ⟨s,size,hit⟩ := menus (v.map π)
  refine ⟨s.image (v.zip ·),Finset.card_image_le.trans size,?_⟩
  intro w hw
  obtain ⟨u,hu,long,pre⟩ := hit _ (hw.map π)
  refine ⟨_,Finset.mem_image.mpr ⟨_,hu,rfl⟩,?_,?_⟩
  · rw [depth,List.length_map,List.length_map] at long
    rw [depth,List.length_zip]
    exact le_min (Nat.sub_le _ _) long
  apply List.prefix_iff_eq_take.mpr
  have same : (w ⨂ A (w.map π)).take (v ⨂ u).length = (v ⨂ u).take (v ⨂ u).length := by
    have left : w.take (v ⨂ u).length = v.take (v ⨂ u).length := by
      simpa only [List.take_take,min_eq_left (by simp : (v ⨂ u).length ≤ v.length)] using
        congrArg (List.take (v ⨂ u).length) (List.prefix_iff_eq_take.mp hw).symm
    have right : (A (w.map π)).take (v ⨂ u).length = u.take (v ⨂ u).length := by
      simpa only [List.take_take,min_eq_left (by simp : (v ⨂ u).length ≤ u.length)] using
        congrArg (List.take (v ⨂ u).length) (List.prefix_iff_eq_take.mp pre).symm
    simp only [List.zip_eq_zipWith,List.take_zipWith] at left right ⊢
    rw [left,right]
  exact (same.trans List.take_length).symm

section Counting

variable [DecidableEq α] [DecidableEq β]

private def longest (A : Advice α β) (s : Finset (Word α)) (u : Word β) :=
  (s.filter fun w => u <+: A w).sup List.length

omit [DecidableEq α] in
private theorem witness {s : Finset (Word α)} {u : Word β} (hu : u ∈ trie (s.image A)) :
    ∃ w ∈ s, u <+: A w ∧ ∀ v : Word β, v <+: A w → u <+: v → longest A s v = w.length := by
  let pool := s.filter fun w => u <+: A w
  obtain ⟨_,hy,sub⟩ := mem_trie.mp hu
  obtain ⟨y,mem,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨w,hw,top⟩ := pool.exists_max_image List.length
    ⟨y,Finset.mem_filter.mpr ⟨mem,sub⟩⟩
  obtain ⟨inside,pre⟩ := Finset.mem_filter.mp hw
  refine ⟨w,inside,pre,fun v hv uv => le_antisymm ?_
    (Finset.le_sup (f := List.length) (Finset.mem_filter.mpr ⟨inside,hv⟩))⟩
  apply Finset.sup_le
  intro x hx
  obtain ⟨hx,sub⟩ := Finset.mem_filter.mp hx
  exact top _ (Finset.mem_filter.mpr ⟨hx,uv.trans sub⟩)

theorem linear (h : SlopeMenu A) : LinearOnBatches A := by
  obtain ⟨D,K,_,h⟩ := h
  choose menu size hit using h
  let q := D+1
  refine ⟨K*q+D,fun s => ?_⟩
  let entries := (trie s).biUnion fun v => (menu v).image (v,·)
  let decode := fun z : (Word α × Word β) × ℕ =>
    let n := longest A s z.1.2
    z.1.2.take (n-(q*(n-z.1.1.length)+z.2+D))
  let tail := fun z : Word α × ℕ => (A z.1).take (z.1.length-z.2)
  have cover : trie (s.image A) ⊆ (entries ×ˢ Finset.range q).image decode ∪
      (s ×ˢ Finset.range D).image tail := by
    intro u hu
    obtain ⟨w,hw,sub,top⟩ := witness hu
    have len : u.length ≤ w.length := by simpa using sub.length_le
    rw [Finset.mem_union]
    by_cases near : w.length-u.length < D
    · right
      refine Finset.mem_image.mpr ⟨(w,w.length-u.length),
        Finset.mem_product.mpr ⟨hw,Finset.mem_range.mpr near⟩,?_⟩
      exact (congrArg (fun j => (A w).take j) (Nat.sub_sub_self len)).trans
        (List.prefix_iff_eq_take.mp sub).symm
    left
    let d := w.length-u.length-D
    let k := w.length-d/q
    have div := Nat.div_add_mod d q
    have hd : d/q ≤ w.length := (Nat.div_le_self _ _).trans (by unfold d;omega)
    have length : (w.take k).length = k := by
      rw [List.length_take,min_eq_left (Nat.sub_le _ _)]
    have dist : w.length-k = d/q := Nat.sub_sub_self hd
    obtain ⟨v,hv,wide,pre⟩ := hit _ w (List.take_prefix k w)
    rw [depth,length,dist,Nat.mul_add_one] at wide
    have room : u.length ≤ v.length := by
      rw [show q*(d/q) = D*(d/q)+d/q from Nat.succ_mul _ _] at div
      unfold d at *;omega
    have part : u <+: v := by
      rw [List.prefix_iff_eq_take.mp pre]
      exact prefix_of_shorter sub _ room
    have mem : (w.take k,v) ∈ entries := Finset.mem_biUnion.mpr
      ⟨_,mem_trie.mpr ⟨w,hw,List.take_prefix k w⟩,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
    refine Finset.mem_image.mpr ⟨((w.take k,v),d%q),Finset.mem_product.mpr
      ⟨mem,Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos D))⟩,?_⟩
    simp only [decode,top v pre part,length,dist,div]
    rw [show w.length-(d+D) = u.length by unfold d;omega]
    exact (List.prefix_iff_eq_take.mp part).symm
  have cost : entries.card ≤ (trie s).card*K :=
    Finset.card_biUnion_le_card_mul _ _ _ fun v _ => Finset.card_image_le.trans (size v)
  apply (Finset.card_le_card cover).trans
  apply (Finset.card_union_le _ _).trans
  rw [Nat.mul_add,← Nat.mul_assoc]
  apply Nat.add_le_add (Finset.card_image_le.trans _) (Finset.card_image_le.trans _)
  · rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ cost
  · rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (subset_trie s))

end Counting

theorem stable [Alphabet β] (h : SlopeMenu A) : StableExpansion A :=
  fun _ _ π => (h.lift π).linear

end CellularAutomata.UniformLocal.SlopeMenu
