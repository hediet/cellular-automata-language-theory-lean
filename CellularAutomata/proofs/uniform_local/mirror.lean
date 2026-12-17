import CellularAutomata.proofs.uniform_local.menu
import CellularAutomata.proofs.uniform_local.markers

/-!
# A sparse moving marker passes stable expansion but fails joint menus

At length `P+Q`, for powers of two `Q < P`, mark position `P-Q` (one
based). Other lengths are blank. The marker areas fit into disjoint
short intervals after compression. Yet at a cut at `P` a longer tail
can move the marker behind the shorter tail's protected prefix.
-/

namespace CellularAutomata.UniformLocal

def mirrorPosition (n : ℕ) : Option ℕ :=
  let P := 2^Nat.log 2 n
  let d := n-P
  if d = 2^Nat.log 2 d then some (P-d) else none

def mirrorMarker (α : Type) : Advice α Bool := Advice.from_len_marker mirrorPosition

private theorem hit {e i : ℕ} (lt : i < e) :
    mirrorPosition (2^e+2^i) = some (2^e-2^i) := by
  have log : Nat.log 2 (2^e+2^i) = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact Nat.le_add_right _ _
    rw [pow_succ]
    have := Nat.pow_lt_pow_right Nat.one_lt_two lt
    omega
  simp [mirrorPosition,log,Nat.log_pow]

private theorem shape {n p : ℕ} (h : mirrorPosition n = some p) :
    ∃ e i : ℕ, n = 2^e+2^i ∧ 2^i < 2^e ∧ p = 2^e-2^i := by
  let e := Nat.log 2 n
  let i := Nat.log 2 (n-2^e)
  have upper : n < 2^e*2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self Nat.one_lt_two n
  change (if n-2^e = 2^i then some (2^e-(n-2^e)) else none) = some p at h
  split at h
  · have := Option.some.inj h
    have := Nat.two_pow_pos i
    exact ⟨e,i,by omega,by omega,by omega⟩
  · contradiction

/-- Send depth `r` to `s = n - (n-r)/8`. This stays in the tested
interval and still determines both powers, so only the residue is extra. -/
private def unpack (b shift : ℕ) (slot : ℕ × ℕ) : ℕ × ℕ :=
  let P := b^Nat.log b slot.1
  let Q := b^Nat.log b (2*(slot.1-P)-1)
  (P-Q+shift,P+Q-(8*(P+Q-slot.1)+slot.2))

theorem stable_of_mirrors (α : Type) [Alphabet α] {f : ℕ → Option ℕ} {b shift : ℕ}
    (base : 1 < b)
    (hits : ∀ n p, f n = some p → ∃ e i : ℕ, n = b^e+b^i ∧ b^i < b^e ∧ p = b^e-b^i+shift) :
    StableExpansion (Advice.from_len_marker (α := α) f) := by
  apply (stable_marker_iff α f).mpr
  refine ⟨8,fun m N => ?_⟩
  let slots := Finset.Icc m N ×ˢ Finset.range 8
  have cover : markerAreaFrom f m N ⊆ slots.image (unpack b shift) := by
    rintro ⟨p,r⟩ h
    obtain ⟨area,hr⟩ := Finset.mem_filter.mp h
    obtain ⟨_,vis,n,lo,hi,mark⟩ := mem_markerArea.mp area
    obtain ⟨e,i,rfl,lt,rfl⟩ := hits n p mark
    let s := b^e+b^i-(b^e+b^i-r)/8
    have pos : 0 < b^i := Nat.pow_pos (by omega)
    have grow (j : ℕ) : b^j*2 ≤ b^(j+1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ base
    have first : Nat.log b s = e := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · unfold s;omega
      apply lt_of_lt_of_le _ (grow e)
      unfold s;omega
    have second : Nat.log b (2*(s-b^e)-1) = i := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · unfold s;omega
      apply lt_of_lt_of_le _ (grow i)
      unfold s;omega
    refine Finset.mem_image.mpr ⟨(s,(b^e+b^i-r)%8),Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (by unfold s;dsimp at hr;omega),
        Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩,?_⟩
    simp only [unpack,first,second,Prod.mk.injEq,true_and]
    unfold s;omega
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans
    (by simp [slots,Nat.card_Icc]))

theorem mirror_stable (α : Type) [Alphabet α] : StableExpansion (mirrorMarker α) :=
  stable_of_mirrors α (shift := 0) Nat.one_lt_two (fun _ _ => shape)

private def jump (D i : ℕ) := (2*D+1)*i+1

private theorem growth {b i j : ℕ} (base : 1 < b) (D : ℕ) (lt : i < j) :
    D*(b^jump D i+1)+1 ≤ b^jump D j := by
  have pos : 0 < b^jump D i := Nat.pow_pos (by omega)
  have plus : jump D i+(2*D+1) ≤ jump D j := by
    have := Nat.mul_le_mul_left (2*D+1) lt
    rw [show i.succ = i+1 from rfl,Nat.mul_add_one] at this
    unfold jump;omega
  calc
    _ ≤ D*(b^jump D i+b^jump D i)+b^jump D i :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) pos
    _ = b^jump D i*(2*D+1) := by ring
    _ ≤ b^jump D i*b^(2*D+1) := Nat.mul_le_mul_left _
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left base _))
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) plus

/-- Either convention for numbering the position works. The behavior at
all other lengths is immaterial. -/
theorem no_menu_of_mirrors {α : Type} [Alphabet α] {A : Advice α Bool} {b shift : ℕ}
    (base : 1 < b) (offset : shift ≤ 1)
    (marks : ∀ e i : ℕ, 0 < i → i < e →
      A (List.replicate (b^e+b^i) default) = marker_list (b^e+b^i) (b^e-b^i+shift)) :
    ¬SlopeMenu A := by
  intro h
  obtain ⟨D,K,_,bound⟩ := h.packing
  let e := jump D (K+1)
  let P := b^e
  let v := List.replicate P (default : α)
  let W := fun i : ℕ => List.replicate (P+b^jump D i) (default : α)
  have size (i) : (W i).length = P+b^jump D i := List.length_replicate
  have rising {i j} (lt : i < j) : jump D i < jump D j :=
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lt (by omega)) _
  have inj : Function.Injective W := by
    intro i j eq
    have same := congrArg List.length eq
    rw [size,size] at same
    rcases lt_trichotomy i j with lt|eq|gt
    · have := Nat.pow_lt_pow_right base (rising lt);omega
    · exact eq
    · have := Nat.pow_lt_pow_right base (rising gt);omega
  have different {i j} (lt : i < j) (hj : j < K+1) :
      Clash A D v.length (W i) (W j) := by
    let r := max (depth D v.length (W i)) (depth D v.length (W j))
    have last : b^jump D j < P := Nat.pow_lt_pow_right base (rising hj)
    have vis : P-b^jump D j+shift ≤ r := by
      apply le_trans _ (le_max_left _ _)
      rw [depth,size,show v.length = P from List.length_replicate,Nat.add_sub_cancel_left]
      have := growth base D lt
      omega
    have small : r ≤ P := by
      unfold r depth
      rw [show v.length = P from List.length_replicate]
      exact max_le (Nat.sub_le _ _) (Nat.sub_le _ _)
    have read {u} (hu : u < K+1) :
        (A (W u)).take r = marker_list r (P-b^jump D u+shift) := by
      rw [show A (W u) = _ from marks e _ (Nat.succ_pos _) (rising hu),
        marker_list_take (small.trans (Nat.le_add_right _ _))]
    have first := Nat.pow_lt_pow_right base (rising lt)
    intro clash
    have eq := (read hj).symm.trans (clash.symm.trans (read (lt.trans hj)))
    have := marker_list_inj vis (by omega) eq
    omega
  have small := bound v ((Finset.range (K+1)).image W) (by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨List.replicate (b^jump D i) default,?_⟩
    exact (List.replicate_add ..).symm) (by
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact different lt (Finset.mem_range.mp hj)
    · contradiction
    · simpa only [Clash,max_comm,ne_eq,eq_comm] using different gt (Finset.mem_range.mp hi))
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at small
  omega

theorem mirror_no_menu (α : Type) [Alphabet α] : ¬SlopeMenu (mirrorMarker α) := by
  apply no_menu_of_mirrors Nat.one_lt_two (Nat.zero_le 1)
  intro e i _ lt
  rw [mirrorMarker,from_len_marker_eq_marker_list _ _ (2^e-2^i)
    (by rw [List.length_replicate];exact hit lt),List.length_replicate,Nat.add_zero]

theorem mirror_not_uniform (α : Type) [Alphabet α] :
    ¬(mirrorMarker α).IsUniformlyLocallySimulatable :=
  fun h => mirror_no_menu α (.of_uniform h)

end CellularAutomata.UniformLocal
