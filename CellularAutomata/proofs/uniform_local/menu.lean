import CellularAutomata.proofs.uniform_local.labelled_cut

/-!
# Joint prefix menus for uniform programs

At a fixed input prefix of length `k`, one bounded list of predictions
works for every continuation. A continuation of length `d` needs one of
the predictions to agree with its output for at least `k-D*(d+1)` letters.
Importantly, a prediction is a prefix in its entirety: two words that
use it agree up to the **larger** of their two requirements.
-/

namespace CellularAutomata.UniformLocal

variable {α β : Type}

def depth (D k : ℕ) (w : Word α) := k-D*(w.length-k+1)

def SlopeMenu (A : Advice α β) : Prop :=
  ∃ D K : ℕ, 0 < D ∧ ∀ v : Word α, ∃ menu : Finset (Word β), menu.card ≤ K ∧
    ∀ w, v <+: w → ∃ u ∈ menu, depth D v.length w ≤ u.length ∧ u <+: A w

def Clash (A : Advice α β) (D k : ℕ) (w x : Word α) :=
  let r := max (depth D k w) (depth D k x)
  (A w).take r ≠ (A x).take r

private theorem shared {A : Advice α β} {w x : Word α} {u : Word β} {D k : ℕ}
    (hw : depth D k w ≤ u.length) (hx : depth D k x ≤ u.length)
    (left : u <+: A w) (right : u <+: A x) : ¬Clash A D k w x := by
  have eq := (List.prefix_iff_eq_take.mp left).symm.trans (List.prefix_iff_eq_take.mp right)
  intro h
  apply h
  simpa only [List.take_take,min_eq_left (max_le hw hx)] using
    congrArg (List.take (max (depth D k w) (depth D k x))) eq

theorem SlopeMenu.packing {A : Advice α β} (h : SlopeMenu A) :
    ∃ D K : ℕ, 0 < D ∧ ∀ (v : Word α) (s : Finset (Word α)),
      (∀ w ∈ s, v <+: w) → (s : Set (Word α)).Pairwise (Clash A D v.length) → s.card ≤ K := by
  obtain ⟨D,K,hD,menus⟩ := h
  refine ⟨D,K,hD,?_⟩
  intro v s pre different
  obtain ⟨menu,size,hit⟩ := menus v
  choose u hu using fun w : ↥s => hit w.val (pre w.val w.property)
  let f := fun w : ↥s => (⟨u w,(hu w).1⟩ : ↥menu)
  have inj : Function.Injective f := by
    intro x y eq
    have same : u x = u y := congrArg Subtype.val eq
    apply Subtype.ext
    by_contra ne
    have hy := (hu y).2
    rw [← same] at hy
    exact shared (hu x).2.1 hy.1 (hu x).2.2 hy.2 (different x.property y.property ne)
  exact le_trans (by simpa using Fintype.card_le_of_injective f inj) size

/-- Greedily choose a shortest remaining continuation. Its required
prefix is at least as long as every remaining requirement. -/
theorem menu_of_clash_bound (A : Advice α β) (D k K : ℕ) (P : Word α → Prop)
    (long : ∀ w, P w → k ≤ w.length)
    (bound : ∀ s : Finset (Word α), (∀ w ∈ s, P w) →
      (s : Set (Word α)).Pairwise (Clash A D k) → s.card ≤ K) :
    ∃ menu : Finset (Word β), menu.card ≤ K ∧
      ∀ w, P w → ∃ u ∈ menu, depth D k w ≤ u.length ∧ u <+: A w := by
  classical
  induction K generalizing P with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro w hw
    have := bound {w} (by simpa) (by simp)
    simp at this
  | succ K ih =>
    by_cases nonempty : ∃ n, ∃ w, P w ∧ w.length = n
    · obtain ⟨w,hw,len⟩ := Nat.find_spec nonempty
      let Q := fun x => P x ∧ Clash A D k w x
      have small (s : Finset (Word α)) (good : ∀ x ∈ s, Q x)
          (diff : (s : Set (Word α)).Pairwise (Clash A D k)) : s.card ≤ K := by
        have missing : w ∉ s := fun h => (good _ h).2 rfl
        have b := bound (insert w s)
          (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl|inside
            · exact hw
            · exact (good x inside).1) (by
            intro x hx y hy ne
            rcases Finset.mem_insert.mp hx with rfl|left <;>
              rcases Finset.mem_insert.mp hy with rfl|right
            · exact (ne rfl).elim
            · exact (good _ right).2
            · have := (good _ left).2
              simpa only [Clash,max_comm,ne_eq,eq_comm] using this
            · exact diff left right ne)
        rw [Finset.card_insert_of_notMem missing] at b
        omega
      obtain ⟨s,size,hit⟩ := ih Q (fun x h => long x h.1) small
      let u := (A w).take (depth D k w)
      refine ⟨insert u s,(Finset.card_insert_le _ _).trans (by omega),?_⟩
      intro x hx
      by_cases clash : Clash A D k w x
      · obtain ⟨v,hv,h⟩ := hit x ⟨hx,clash⟩
        exact ⟨v,Finset.mem_insert_of_mem hv,h⟩
      have le : w.length ≤ x.length := len.le.trans (Nat.find_min' nonempty ⟨x,hx,rfl⟩)
      have shorter : depth D k x ≤ depth D k w := Nat.sub_le_sub_left
        (Nat.mul_le_mul_left D (by omega)) _
      have eq : u = (A x).take (depth D k w) := by
        simpa only [Clash,max_eq_left shorter,not_not] using clash
      have length : u.length = depth D k w := by
        rw [eq,List.length_take,advice_len,depth,min_eq_left ((Nat.sub_le _ _).trans (long x hx))]
      exact ⟨u,Finset.mem_insert_self _ _,shorter.trans_eq length.symm,
        eq.symm ▸ List.take_prefix _ _⟩
    · exact ⟨∅,by simp,fun w hw => False.elim (nonempty ⟨_,w,hw,rfl⟩)⟩

namespace Frontier

open Probe

variable [Alphabet α] [Alphabet β] {A : Advice α β}
  (p : Program (Option (α × Bool)) (Option ((α × Bool) × β)) Bool)
  (correct : CellAutomaton.PreservesRtEndpointOn
    (A.lift (Prod.fst : α × Bool → α)).retainInput (fun _ => True) p.compile)

include correct in
private theorem pack (v : Word α) (s : Finset (Word α))
    (good : ∀ w ∈ s, v <+: w ∧ 2*span (cost p)*(w.length-v.length+1) ≤ v.length)
    (diff : (s : Set (Word α)).Pairwise (Clash A (2*span (cost p)) v.length)) :
    s.card ≤ 64*p.slots := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|⟨w₀,hw₀⟩
  · simp
  let k := v.length
  let d := span (cost p)
  let Y := fun w => target A w (k := k)
  let pool := s.biUnion fun w => Finset.univ.biUnion fun i => (root (Y w i)).nodes
  let bank := archive p pool v
  let r := fun w : Word α => k-d*(w.length-k+1)
  let group := fun w => supported bank (Y w) (r w)
  have large (w) (hw : w ∈ s) :
      Fintype.card (Label k)*(k/16)*2 ≤ (group w).card := by
    apply archive_mass p pool A correct (good w hw).1 (good w hw).2
    exact fun i z hz => Finset.mem_biUnion.mpr
      ⟨w,hw,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩⟩
  have read (w) (hw : w ∈ s) (z) (hz : z ∈ group w) :
      depth (2*d) k w ≤ (z.2.1.map Prod.snd).length ∧ z.2.1.map Prod.snd <+: A w := by
    obtain ⟨_,len,pre⟩ := Finset.mem_filter.mp hz
    rw [List.length_map]
    refine ⟨le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by omega : d ≤ 2*d)) k) len,?_⟩
    change z.2.1 <+: target A w z.1 at pre
    rw [← target_snd A (good w hw).1.length_le z.1]
    exact pre.map _
  have disjoint : (s : Set (Word α)).PairwiseDisjoint group := by
    intro w hw x hx ne
    apply Finset.disjoint_left.mpr
    intro z zw zx
    obtain ⟨left,one⟩ := read w hw z zw
    obtain ⟨right,two⟩ := read x hx z zx
    exact shared left right one two (diff hw hx ne)
  have h := (good _ hw₀).2
  have high := (gap_pos (cost p)).trans (span_ge (cost p))
  rw [Nat.mul_add_one] at h
  have sign : 16 ≤ k := by unfold k;omega
  have positive : 0 < Fintype.card (Label k)*(k/16)*2 := by
    rw [card_label]
    have : 0 < k/16 := by omega
    positivity
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    _ = ∑ _w ∈ s, Fintype.card (Label k)*(k/16)*2 := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ ∑ w ∈ s, (group w).card := Finset.sum_le_sum large
    _ = (s.biUnion group).card := (Finset.card_biUnion disjoint).symm
    _ ≤ bank.card := Finset.card_le_card (Finset.biUnion_subset.mpr
      fun _ _ => Finset.filter_subset _ _)
    _ ≤ Fintype.card (Label k)*(2*(2*k)*p.slots) := archive_size _ _ _
    _ ≤ Fintype.card (Label k)*(2*(64*(k/16))*p.slots) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by ring

include correct in
/-- Only one Boolean endpoint program with an extra retained bit is used. -/
theorem menu : SlopeMenu A := by
  classical
  let D := 2*span (cost p)
  refine ⟨D,64*p.slots+1,by unfold D;have := (gap_pos (cost p)).trans (span_ge (cost p));omega,?_⟩
  intro v
  obtain ⟨s,size,hit⟩ := menu_of_clash_bound A D v.length (64*p.slots)
    (fun w => v <+: w ∧ D*(w.length-v.length+1) ≤ v.length)
    (fun _ h => h.1.length_le) (pack p correct v)
  refine ⟨insert [] s,(Finset.card_insert_le _ _).trans (by omega),?_⟩
  intro w pre
  by_cases near : D*(w.length-v.length+1) ≤ v.length
  · obtain ⟨u,hu,info⟩ := hit w ⟨pre,near⟩
    exact ⟨u,Finset.mem_insert_of_mem hu,info⟩
  · exact ⟨[],Finset.mem_insert_self _ _,by unfold depth; simp; omega,List.nil_prefix⟩

end Frontier

theorem SlopeMenu.of_uniform [Alphabet α] [Alphabet β] {A : Advice α β}
    (h : A.IsUniformlyLocallySimulatable) : SlopeMenu A := by
  obtain ⟨p,correct⟩ := h (α × Bool) Prod.fst Bool
  exact Frontier.menu p correct

end CellularAutomata.UniformLocal
