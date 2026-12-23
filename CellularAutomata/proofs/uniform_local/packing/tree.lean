import CellularAutomata.proofs.uniform_local.packing.shared

/-!
# Discards inside a binary address tree

If a high copy occurs before the final `G` bits, but not before
the first bit, a linear number of its right ancestors are in the
intervening tree. Count a physical place by its prefix, time, sign
and slot. There is no factor for the length of the common stem.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open Classical

variable {α β : Type}

def address (u : Word α) (f : ℕ → Bool → α) {k : ℕ} (b : Fin k → Bool) :=
  u ++ List.ofFn (fun j => f j.val (b j))

noncomputable def variants (u : Word α) (f : ℕ → Bool → α) (k : ℕ) :=
  (Finset.univ : Finset (Fin k → Bool)).image (address u f)

noncomputable def nodes (u : Word α) (f : ℕ → Bool → α) (l : ℕ) :=
  (Finset.range (l+1)).biUnion (variants u f)

variable {n k l G D : ℕ} {f : ℕ → Bool → α} {u x : Word α}

theorem mem_variants : x ∈ variants u f k ↔ ∃ b : Fin k → Bool, address u f b = x := by
  simp [variants]

theorem variants_spec (mem : x ∈ variants u f k) :
    u <+: x ∧ x.length = u.length+k := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp mem
  exact ⟨List.prefix_append ..,by simp [address]⟩

theorem size_nodes (u : Word α) (f : ℕ → Bool → α) (l : ℕ) :
    (nodes u f l).card ≤ 2*2^l := by
  apply Finset.card_biUnion_le.trans
  have size (j : ℕ) : (variants u f j).card ≤ 2^j := by
    apply Finset.card_image_le.trans
    simp
  apply (Finset.sum_le_sum (fun j _ => size j)).trans
  rw [Nat.geomSum_eq (by decide : 2 ≤ 2),pow_succ]
  omega

theorem mem_nodes (mem : x ∈ variants u f k) {a : ℕ}
    (lo : u.length ≤ a) (hi : a ≤ u.length+l) :
    x.take a ∈ nodes u f l := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp mem
  let j := min k (a-u.length)
  let d (i : Fin j) := b ⟨i.val,i.isLt.trans_le (min_le_left ..)⟩
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by unfold j; omega),
    Finset.mem_image.mpr ⟨d,Finset.mem_univ _,?_⟩⟩
  rw [address,address,List.take_append,List.take_of_length_le lo]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take,j,min_comm]
  intro i _ _
  simp [d]

variable [Alphabet α] [Alphabet β] {T : Reader α β} {A : Advice α β}

/-- Failure of confinement to the last `G` columns. -/
def Far (T : Reader α β) (A : Advice α β) (G : ℕ) (x : Word α) :=
  ∃ t p i h, t + Int.natAbs p + G < x.length ∧
    31*x.length ≤ 50*h ∧ Holds T x t p i h (A.retainInput x)

private theorem copies (cost : Bounds T D) (large : scale D ≤ n) (len : u.length+k = n)
    (mem : x ∈ variants u f k) (high : Far T A G x) (late : ¬Before T A u x) :
    ∃ t, ∀ j : Fin (n/scale D), ∃ s p i,
      s+j.val = t ∧ s + Int.natAbs p < n ∧
      x.take (s+p.natAbs+1) ∈ nodes u f (k-G) ∧
      (((T.run x s p).2 i).close.payload.map Prod.fst) = x := by
  obtain ⟨pre,size⟩ := variants_spec mem
  obtain ⟨t,p,i,h,inside,tall,hit⟩ := high
  rw [len] at size
  refine ⟨t,fun j => ?_⟩
  have limit : 100*(D*j.val) ≤ n := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 100 (Nat.le_succ D)) j.isLt.le).trans
      (Nat.mul_div_le n (scale D))
  have pos : 0 < n := (show 0 < scale D by unfold scale; omega).trans_le large
  obtain ⟨s,q,r,e,eq,lo,hi,deep,_,found⟩ := descend_right cost hit j.val (by omega)
  have low : u.length ≤ s+q.natAbs := by
    by_contra! miss
    exact late ⟨pre,s,q,r,e,miss,by omega,found⟩
  refine ⟨s,q,r,eq,by omega,mem_nodes mem (by omega) (by omega),?_⟩
  rw [found,tip_payload _ _ (by rw [advice_len]; omega),Advice.retainInput_fst]

omit [Alphabet α] [Alphabet β] in
private theorem same_payload (T : Reader α β) {x y : Word α} {s : ℕ} {p q : ℤ} (i : T.Slot)
    (hx : s+p.natAbs < x.length) (hy : s+q.natAbs < y.length)
    (sign : decide (0 ≤ p) = decide (0 ≤ q))
    (eq : x.take (s+p.natAbs+1) = y.take (s+q.natAbs+1))
    (left : ((T.run x s p).2 i).close.payload.map Prod.fst = x)
    (right : ((T.run y s q).2 i).close.payload.map Prod.fst = y) : x = y := by
  have wide := congrArg List.length eq
  rw [List.length_take_of_le hx,List.length_take_of_le hy] at wide
  have side : 0 ≤ p ↔ 0 ≤ q := by simpa using sign
  obtain rfl : p = q := by omega
  have earlier : s+p.natAbs < (x.take (s+p.natAbs+1)).length := by
    rw [List.length_take_of_le hx]; omega
  have pre : x.take (s+p.natAbs+1) <+: y := eq.symm ▸ List.take_prefix ..
  rw [same_run T (List.take_prefix _ x) earlier,← same_run T pre earlier,right] at left
  exact left.symm

def treeCost (T : Reader α β) (D : ℕ) := 4*bins D*Fintype.card T.Slot

theorem tree (cost : Bounds T D) (large : scale D ≤ n) (len : u.length+k = n)
    (X : Finset (Word α)) (ok : ∀ x ∈ X,
      x ∈ variants u f k ∧ Far T A G x ∧ ¬Before T A u x) :
    X.card ≤ treeCost T D * 2^(k-G) := by
  have live : 0 < n/scale D := Nat.div_pos large (by unfold scale; omega)
  choose t each using fun x : ↥X => copies cost large len
    (ok x x.property).1 (ok x x.property).2.1 (ok x x.property).2.2
  choose s p i time inside node payload using fun a : ↥X × Fin (n/scale D) => each a.1 a.2
  let code (a : ↥X × Fin (n/scale D)) : Fin n × Bool × T.Slot × ↥(nodes u f (k-G)) :=
    (⟨s a,by have := inside a; omega⟩,decide (0 ≤ p a),i a,⟨_,node a⟩)
  have one : Function.Injective code := by
    intro a b eq
    simp only [code,Prod.mk.injEq,Fin.mk.injEq,Subtype.mk.injEq] at eq
    obtain ⟨ts,sign,slot,pre⟩ := eq
    have size (z : ↥X) := (variants_spec (ok z z.property).1).2.trans len
    have x : a.1 = b.1 := by
      have readA := payload a
      rw [ts,slot] at readA
      rw [ts] at pre
      exact Subtype.ext (same_payload T (i b) (by rw [size,← ts]; exact inside a)
        (by rw [size]; exact inside b) sign pre readA (payload b))
    have t₁ := time a
    rw [x,ts] at t₁
    have := time b
    exact Prod.ext x (Fin.ext (by omega))
  have bound := Fintype.card_le_of_injective code one
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_bool] at bound
  apply Nat.le_of_mul_le_mul_right _ live
  apply bound.trans
  apply (Nat.mul_le_mul (wide_enough large)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (size_nodes u f (k-G))))).trans
  exact le_of_eq (by unfold treeCost; ring)

end CellularAutomata.UniformLocal.Pace.Packing
