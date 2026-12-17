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
private def unpack (slot : ℕ × ℕ) : ℕ × ℕ :=
  let P := 2^Nat.log 2 slot.1
  let Q := 2^Nat.log 2 (2*(slot.1-P)-1)
  (P-Q,P+Q-(8*(P+Q-slot.1)+slot.2))

theorem mirror_stable (α : Type) [Alphabet α] : StableExpansion (mirrorMarker α) := by
  apply (stable_marker_iff α mirrorPosition).mpr
  refine ⟨8,fun m N => ?_⟩
  let slots := Finset.Icc m N ×ˢ Finset.range 8
  have cover : markerAreaFrom mirrorPosition m N ⊆ slots.image unpack := by
    rintro ⟨p,r⟩ h
    obtain ⟨area,hr⟩ := Finset.mem_filter.mp h
    obtain ⟨_,vis,n,lo,hi,mark⟩ := mem_markerArea.mp area
    obtain ⟨e,i,rfl,lt,rfl⟩ := shape mark
    let s := 2^e+2^i-(2^e+2^i-r)/8
    have pos := Nat.two_pow_pos i
    have first : Nat.log 2 s = e := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · unfold s;omega
      rw [pow_succ]
      unfold s;omega
    have second : Nat.log 2 (2*(s-2^e)-1) = i := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · unfold s;omega
      rw [pow_succ]
      unfold s;omega
    refine Finset.mem_image.mpr ⟨(s,(2^e+2^i-r)%8),Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (by unfold s;dsimp at hr;omega),
        Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩,?_⟩
    simp only [unpack,first,second,Prod.mk.injEq,true_and]
    unfold s;omega
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans
    (by simp [slots,Nat.card_Icc]))

private def jump (D i : ℕ) := (2*D+1)*i

private theorem growth {i j : ℕ} (D : ℕ) (lt : i < j) :
    D*(2^jump D i+1) ≤ 2^jump D j := by
  have pos := Nat.two_pow_pos (jump D i)
  have plus : jump D i+2*D ≤ jump D j := by
    have := Nat.mul_le_mul_left (2*D+1) lt
    rw [show i.succ = i+1 from rfl,Nat.mul_add_one] at this
    unfold jump;omega
  calc
    _ ≤ D*(2^jump D i+2^jump D i) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^jump D i*(2*D) := by ring
    _ ≤ 2^jump D i*2^(2*D) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) plus

theorem mirror_no_menu (α : Type) [Alphabet α] : ¬SlopeMenu (mirrorMarker α) := by
  intro h
  obtain ⟨D,K,_,bound⟩ := h.packing
  let e := jump D (K+1)
  let P := 2^e
  let v := List.replicate P (default : α)
  let W := fun i : ℕ => List.replicate (P+2^jump D i) (default : α)
  have size (i) : (W i).length = P+2^jump D i := List.length_replicate
  have rising {i j} (lt : i < j) : jump D i < jump D j :=
    Nat.mul_lt_mul_of_pos_left lt (by omega)
  have inj : Function.Injective W := by
    intro i j eq
    have same := congrArg List.length eq
    rw [size,size] at same
    rcases lt_trichotomy i j with lt|eq|gt
    · have := Nat.pow_lt_pow_right Nat.one_lt_two (rising lt);omega
    · exact eq
    · have := Nat.pow_lt_pow_right Nat.one_lt_two (rising gt);omega
  have different {i j} (lt : i < j) (hj : j < K+1) :
      Clash (mirrorMarker α) D v.length (W i) (W j) := by
    let r := max (depth D v.length (W i)) (depth D v.length (W j))
    have vis : P-2^jump D j ≤ r := by
      apply le_trans _ (le_max_left _ _)
      rw [depth,size,show v.length = P from List.length_replicate,Nat.add_sub_cancel_left]
      exact Nat.sub_le_sub_left (growth D lt) _
    have small : r ≤ P := by
      unfold r depth
      rw [show v.length = P from List.length_replicate]
      exact max_le (Nat.sub_le _ _) (Nat.sub_le _ _)
    have read {u} (hu : u < K+1) :
        (mirrorMarker α (W u)).take r = marker_list r (P-2^jump D u) := by
      rw [mirrorMarker,from_len_marker_eq_marker_list _ _ (P-2^jump D u)
        (by rw [size];exact hit (rising hu)),size,marker_list_take (small.trans (Nat.le_add_right _ _))]
    have first := Nat.pow_lt_pow_right Nat.one_lt_two (rising lt)
    have last : 2^jump D j < P := Nat.pow_lt_pow_right Nat.one_lt_two (rising hj)
    intro clash
    have eq := (read hj).symm.trans (clash.symm.trans (read (lt.trans hj)))
    have := marker_list_inj vis (by omega) eq
    omega
  have small := bound v ((Finset.range (K+1)).image W) (by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨List.replicate (2^jump D i) default,?_⟩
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

theorem mirror_not_uniform (α : Type) [Alphabet α] :
    ¬(mirrorMarker α).IsUniformlyLocallySimulatable :=
  fun h => mirror_no_menu α (.of_uniform h)

end CellularAutomata.UniformLocal
