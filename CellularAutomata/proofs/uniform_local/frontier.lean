import CellularAutomata.proofs.uniform_local.rays

/-!
# What an endpoint compiler has to keep at a prefix cut

First forbid the parts of the target paths from column `k` up to the
root. Then, on the far side of the cut, forbid the longer paths starting
at any of `L` earlier columns. An offset missed by the registers costs
`L` separate operations on that side.
-/

namespace CellularAutomata.UniformLocal.Frontier

open Probe

variable {σ β ι : Type} [DecidableEq σ] [DecidableEq β]
  (p : Program (Option σ) (Option β) Bool) (pool : Finset (Term (Option β)))

def rim (x : Word σ) (a : ℕ) := ({x.take a, x.take (a-1)} : Finset (Word σ))

private def entry (v : Option ↥pool) : Word β × ℕ :=
  match v with
  | none => ([],0)
  | some z => (z.val.payload,z.val.payload.length-1-z.val.height)

noncomputable def book (x : Word σ) (a N : ℕ) : Finset (Word β × ℕ) :=
  ((rim x a ×ˢ Finset.range N).biUnion fun z =>
    p.stored (ca pool none) ((tip z.2 z.1).eval (p.compile (ca pool none)))).image (entry pool)

theorem book_size (x : Word σ) (a N : ℕ) :
    (book p pool x a N).card ≤ 2*N*p.slots := by
  have small : (rim x a).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  apply Finset.card_image_le.trans
  apply (Finset.card_biUnion_le_card_mul _ _ p.slots (fun _ _ => p.stored_size _ _)).trans
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)

def Ticket (b : Finset (Word β × ℕ)) (y : Word β) (r j : ℕ) :=
  ∃ v, (v,j) ∈ b ∧ r ≤ v.length ∧ v <+: y

def Quiet (x : Word σ) (a N : ℕ) (y : Word β) (k j : ℕ) :=
  ∀ v ∈ rim x a, ∀ t < N,
    p.Related (ca pool none) (ca pool (some (root y))) (avoids pool (Ray.From y j k))
      ((tip t v).eval (p.compile (ca pool none)))
      ((tip t v).eval (p.compile (ca pool (some (root y)))))

theorem before (part : Finset (Word σ)) (a N k m : ℕ)
    (x : ι → Word σ) (y : ι → Word β)
    (closed : ∀ w ∈ part, ∀ v : Word σ, v <+: w → v ∈ part)
    (covers : ∀ i, rim (x i) a ⊆ part)
    (wide : 2*m ≤ k) (pos : 0 < k) (inside : ∀ i, k ≤ (y i).length)
    (distinct : Function.Injective fun i => (y i).take k) :
    ExceptAtMost (part.card*N*(p.cost 1+p.cost 1)) fun z : ι × Fin m =>
      Quiet p pool (x z.1) a N (y z.1) k z.2 := by
  have inj : Function.Injective fun z : ι × Fin m => Ray.base (y z.1) z.2 k := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    change Ray.base (y i) j k = Ray.base (y i') j' k at eq
    have one := Ray.decode_base (by omega : 2*j.val+1 ≤ k) (inside i)
    have two := Ray.decode_base (by omega : 2*j'.val+1 ≤ k) (inside i')
    rw [eq] at one
    exact Prod.ext (distinct (one.1.symm.trans two.1)) (Fin.ext (one.2.2.symm.trans two.2.2))
  let F := Ray.family (fun z : ι × Fin m => y z.1) (fun z => z.2.val) (fun _ => k)
    inj (fun z => pos.trans_le (inside _)) (fun z => inside _)
  apply ((p.sensitivity (paths pool F)).sweep part N (fun _ => False)
    (fun w hw v sub _ => Or.inl (closed w hw v sub))).mono
  intro z good v hv t ht
  have same := (good (by simp) v (covers _ hv) t ht).1
  rw [p.related_iff] at same
  exact same

private def lastPart (x : Word σ) (a : ℕ) :=
  (Finset.Ioc a x.length).image x.take

private theorem lastPart_cover (x : Word σ) (a : ℕ) :
    ∀ w ∈ lastPart x a, ∀ v : Word σ, v <+: w → w.length ≤ v.length+2 →
      v ∈ lastPart x a ∨ v ∈ rim x a := by
  intro w hw v sub close
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hl
  rw [List.length_take,min_eq_left hi] at close
  have pre := sub.trans (List.take_prefix _ _)
  have eq := (List.prefix_iff_eq_take.mp pre).symm
  rcases lt_or_ge a v.length with large|small
  · exact Or.inl (Finset.mem_image.mpr
      ⟨_,Finset.mem_Ioc.mpr ⟨large,pre.length_le⟩,eq⟩)
  right
  rw [rim,Finset.mem_insert,Finset.mem_singleton]
  rcases (by omega : v.length = a ∨ v.length = a-1) with h|h <;> rw [h] at eq <;> tauto

theorem after (x : Word σ) (a N : ℕ) (y : Word β) (k m L : ℕ)
    (lower : a < x.length) (upper : x.length ≤ N)
    (wide : 2*m+L ≤ k) (inside : k ≤ y.length)
    (detect : (p.compile (ca pool none)).trace x (x.length-1) ≠
      (p.compile (ca pool (some (root y)))).trace x (x.length-1)) :
    ExceptAtMost ((x.length-a)*N*(p.cost 1+p.cost 1)) fun z : Fin m × Fin L =>
      Quiet p pool x a N y k z.1 → Ticket (book p pool x a N) y (k-L) z.1 := by
  let col := fun z : Fin m × Fin L => k-L+z.2.val
  have room (z) : 2*z.1.val+1 ≤ col z ∧ col z ≤ y.length := by unfold col;omega
  have inj : Function.Injective fun z : Fin m × Fin L => Ray.base y z.1 (col z) := by
    intro z w eq
    dsimp only at eq
    have one := Ray.decode_base (room z).1 (room z).2
    have two := Ray.decode_base (room w).1 (room w).2
    rw [eq] at one
    have cols := one.2.1.symm.trans two.2.1
    exact Prod.ext (Fin.ext (one.2.2.symm.trans two.2.2))
      (Fin.ext (Nat.add_left_cancel cols))
  let F := Ray.family (fun _ => y) (fun z => z.1.val) col inj
    (fun z => by have := room z;omega) (fun z => (room z).2)
  have size : (lastPart x a).card ≤ x.length-a :=
    Finset.card_image_le.trans (Nat.card_Ioc _ _).le
  have tests := (p.sensitivity (paths pool F)).sweep (lastPart x a) N
    (· ∈ rim x a) (lastPart_cover x a)
  apply (tests.weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size))).mono
  intro z good quiet
  by_contra missing
  apply detect
  have hne := List.ne_nil_of_length_pos (by omega : 0 < x.length)
  rw [← eval_root _ _ hne,← eval_root _ _ hne]
  have mem : x ∈ lastPart x a := Finset.mem_image.mpr
    ⟨x.length,Finset.mem_Ioc.mpr ⟨lower,le_rfl⟩,List.take_length⟩
  refine (good ?_ x mem (x.length-1) (by omega)).2
  intro v hv t ht
  rw [p.related_iff]
  apply Program.Related.extend (quiet v hv t ht)
  intro value held other same
  refine ⟨same.1,?_⟩
  intro node eq hit
  obtain ⟨lo,_,read,offset⟩ := Ray.segment (room z).1 inside
    (show Ray.From y z.1 (col z) node.val from hit) (same.2 node eq)
  apply missing
  refine ⟨node.val.payload,?_,(Nat.le_add_right _ _).trans lo,
    List.prefix_iff_eq_take.mpr read⟩
  have entry_eq : entry pool value = (node.val.payload,z.1.val) := by
    rw [eq,entry,offset]
  exact Finset.mem_image.mpr ⟨value,Finset.mem_biUnion.mpr ⟨(v,t),
    Finset.mem_product.mpr ⟨hv,Finset.mem_range.mpr ht⟩,held⟩,entry_eq⟩

end CellularAutomata.UniformLocal.Frontier
