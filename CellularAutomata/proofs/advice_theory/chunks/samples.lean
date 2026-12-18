import Mathlib.Data.Set.Finite.List
import CellularAutomata.proofs.advice_theory.chunks.menu

/-!
# Testing a prefix menu on bounded samples

It suffices to find two compatible requests in each sample of `K+1`
extensions. Agreement is needed up to the larger request, not the smaller.
A constant loss in agreement costs only finitely many extra forecasts,
so the slope is unchanged, even at zero.
-/

namespace CellularAutomata.Advice

open UniformLocal

variable {α β I : Type} {A : Advice α β} {K c : ℕ}

theorem HasPrefixMenu.colors (m : A.HasPrefixMenu K c) {p : Word α} (f : I → Word α)
    (shared : ∀ i, p <+: f i) :
    ∃ color : I → Fin K, ∀ i j, color i = color j →
      ∀ a, a + c*((f i).length-p.length) < p.length → (A (f i))[a]? = (A (f j))[a]? := by
  obtain ⟨s,size,hit⟩ := m p
  obtain ⟨code⟩ : Nonempty (↥s ↪ Fin K) :=
    Function.Embedding.nonempty_of_card_le (by simpa using size)
  have prediction (i : I) : ∃ u : ↥s,
      u.val <+: A (f i) ∧ p.length - c*((f i).length-p.length) ≤ u.val.length := by
    obtain ⟨t,eq⟩ := shared i
    obtain ⟨u,mem,pre,len⟩ := hit t
    exact ⟨⟨u,mem⟩,eq ▸ pre,by simpa [← eq] using len⟩
  choose u pre len using prediction
  refine ⟨fun i => code (u i),fun i j same a early => ?_⟩
  have right : (u i).val <+: A (f j) := by rw [code.injective same]; exact pre j
  have inside : a < (u i).val.length := by have := len i;omega
  rw [List.getElem?_eq_getElem (inside.trans_le (pre i).length_le),
    List.getElem?_eq_getElem (inside.trans_le right.length_le),
    ← (pre i).getElem inside,← right.getElem inside]

theorem hasPrefixMenu_iff_samples [Finite β] (c : ℕ) :
    (∃ K, A.HasPrefixMenu K c) ↔
      ∃ K h : ℕ, ∀ (p : Word α) (f : Fin (K+1) → Word α), (∀ i, p <+: f i) →
        ∃ i j, i ≠ j ∧ ∀ a,
          a+h < max (p.length - c*((f i).length-p.length))
                    (p.length - c*((f j).length-p.length)) →
          (A (f i))[a]? = (A (f j))[a]? := by
  classical
  constructor
  · rintro ⟨K,m⟩
    refine ⟨K,0,fun p f shared => ?_⟩
    obtain ⟨color,agree⟩ := m.colors f shared
    obtain ⟨i,j,diff,same⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by simp)
    refine ⟨i,j,diff,fun a early => ?_⟩
    rcases lt_max_iff.mp early with left|right
    · exact agree i j same a (by omega)
    · exact (agree j i same.symm a (by omega)).symm
  rintro ⟨K,h,sample⟩
  let loss := h+c*(h+1)
  let extra := (List.finite_length_le β loss).toFinset
  refine ⟨K*extra.card,fun p => ?_⟩
  have bound (s : Finset (Word α)) (good : ∀ w ∈ s, p <+: w)
      (diff : (s : Set (Word α)).Pairwise (Clash A c (p.length-h))) : s.card ≤ K := by
    by_contra! large
    obtain ⟨g⟩ : Nonempty (Fin (K+1) ↪ ↥s) :=
      Function.Embedding.nonempty_of_card_le (by simpa using Nat.succ_le_of_lt large)
    let f := fun i => (g i).val
    obtain ⟨i,j,ne,same⟩ := sample p f fun i => good _ (g i).property
    apply diff (g i).property (g j).property (fun eq => ne (g.injective (Subtype.ext eq)))
    have le (w : Word α) : depth c (p.length-h) w ≤ p.length - c*(w.length-p.length) - h := by
      have := Nat.mul_le_mul_left c (show w.length-p.length ≤ w.length-(p.length-h)+1 by omega)
      unfold depth
      omega
    apply List.ext_getElem?
    intro a
    rw [List.getElem?_take,List.getElem?_take]
    split
    · have := le (f i)
      have := le (f j)
      exact same a (by unfold f at *;omega)
    · rfl
  obtain ⟨s,size,hit⟩ := menu_of_clash_bound A c (p.length-h) K (p <+: ·)
    (fun _ pre => (Nat.sub_le _ _).trans pre.length_le) bound
  refine ⟨(s ×ˢ extra).image (fun z => z.1 ++ z.2),Finset.card_image_le.trans
    (by rw [Finset.card_product];exact Nat.mul_le_mul_right _ size),fun t => ?_⟩
  obtain ⟨u,mem,long,⟨v,eq⟩⟩ := hit _ (List.prefix_append p t)
  have small : v.take loss ∈ extra := (List.finite_length_le β loss).mem_toFinset.mpr
    (show (v.take loss).length ≤ loss by simp)
  refine ⟨_,Finset.mem_image.mpr ⟨(u,v.take loss),Finset.mem_product.mpr ⟨mem,small⟩,rfl⟩,
    ⟨v.drop loss,by simp [eq]⟩,?_⟩
  have total := congrArg List.length eq
  rw [List.length_append,advice_len,List.length_append] at total
  rw [depth,List.length_append] at long
  have cost := Nat.mul_le_mul_left c
    (show p.length+t.length-(p.length-h)+1 ≤ t.length+(h+1) by omega)
  rw [Nat.mul_add c t.length] at cost
  change p.length - c*t.length ≤ (u ++ v.take loss).length
  rw [List.length_append,List.length_take]
  unfold loss
  omega

end CellularAutomata.Advice
