import CellularAutomata.proofs.uniform_local.frontier

/-!
# Counting the records available on a cut

Keep the source label as part of each record. Many distinct offsets
working on many different labellings guarantee a large set of records
for each continuation, even though the successful offsets can differ.
-/

namespace CellularAutomata.UniformLocal

variable {ι γ : Type} [Fintype ι]

private theorem ExceptAtMost.rows {n : ℕ} {P : ι → γ → Prop}
    (each : ∀ i, ExceptAtMost n (P i)) :
    ExceptAtMost (Fintype.card ι*n) (fun z : ι × γ => P z.1 z.2) := by
  classical
  choose bad bound ok using each
  refine ⟨Finset.univ.biUnion (fun i => (bad i).image (i,·)),?_,?_⟩
  · rw [← Finset.card_univ]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun i _ => Finset.card_image_le.trans (bound i)
  · exact fun ⟨i,j⟩ h => ok i j fun hj => h (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩)

private theorem ExceptAtMost.copies {n L : ℕ} {P : ι → Prop} (pos : 0 < L)
    (h : ExceptAtMost (n*L) (fun z : ι × Fin L => P z.1)) :
    ExceptAtMost n P := by
  classical
  obtain ⟨bad,bound,ok⟩ := h
  let missed := Finset.univ.filter fun i => ¬P i
  refine ⟨missed,?_,fun i hi => by
    by_contra no
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩)⟩
  have sub : missed ×ˢ (Finset.univ : Finset (Fin L)) ⊆ bad := by
    intro z hz
    by_contra out
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2 (ok z out)
  have size := (Finset.card_le_card sub).trans bound
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at size
  exact Nat.le_of_mul_le_mul_right size pos

namespace Frontier

open Probe

variable {σ β : Type} [DecidableEq σ] [DecidableEq β]
  (p : Program (Option σ) (Option β) Bool) (pool : Finset (Term (Option β)))
  [DecidableEq ι]

noncomputable def records (stem : ι → Word σ) (a N : ℕ) :=
  Finset.univ.biUnion fun i => (book p pool (stem i) a N).image (i,·)

theorem records_size (stem : ι → Word σ) (a N : ℕ) :
    (records p pool stem a N).card ≤ Fintype.card ι * (2*N*p.slots) := by
  rw [← Finset.card_univ]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun i _ =>
    Finset.card_image_le.trans (book_size _ _ _ _ _)

def supported (s : Finset (ι × Word β × ℕ)) (y : ι → Word β) (r : ℕ) :=
  s.filter fun z => r ≤ z.2.1.length ∧ z.2.1 <+: y z.1

private theorem many {stem x : ι → Word σ} {a N t r : ℕ}
    (y : ι → Word β) (common : ∀ i, rim (x i) a = rim (stem i) a)
    (tickets : ExceptAtMost (Fintype.card ι*t + Fintype.card ι*t)
      (fun z : ι × Fin (4*t) => Ticket (book p pool (x z.1) a N) (y z.1) r z.2)) :
    Fintype.card ι*t*2 ≤ (supported (records p pool stem a N) y r).card := by
  obtain ⟨bad,bound,ok⟩ := tickets
  let good := Finset.univ \ bad
  have size : Fintype.card ι*t*2 ≤ good.card := by
    have total : good.card + bad.card = Fintype.card ι*(4*t) := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,
        Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_left_comm] at total
    omega
  have witness (z : ↥good) : ∃ v, (z.val.1,v,z.val.2.val) ∈
      supported (records p pool stem a N) y r := by
    obtain ⟨v,hv,len,sub⟩ := ok z.val (Finset.mem_sdiff.mp z.property).2
    rw [book,common] at hv
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,hv,rfl⟩⟩,len,sub⟩⟩
  choose v hv using witness
  let assign := fun z : ↥good => (⟨_,hv z⟩ : ↥(supported (records p pool stem a N) y r))
  have inj : Function.Injective assign := by
    intro z w eq
    have same := congrArg Subtype.val eq
    change (z.val.1,v z,z.val.2.val) = (w.val.1,v w,w.val.2.val) at same
    simp only [Prod.mk.injEq] at same
    exact Subtype.ext (Prod.ext same.1 (Fin.ext same.2.2))
  exact size.trans (by simpa using Fintype.card_le_of_injective assign inj)

/-- `4*t` parallel paths per labelling. The upper sweep can spoil at most
one quarter overall, and the lower sweep another quarter. -/
theorem mass (part : Finset (Word σ)) (a N k t L : ℕ) (stem x : ι → Word σ)
    (y : ι → Word β)
    (common : ∀ i, rim (x i) a = rim (stem i) a)
    (closed : ∀ w ∈ part, ∀ v : Word σ, v <+: w → v ∈ part)
    (covers : ∀ i, rim (stem i) a ⊆ part)
    (wide : 8*t+L ≤ k) (pos : 0 < L)
    (lengths : ∀ i, a < (x i).length ∧ (x i).length ≤ N ∧ k ≤ (y i).length)
    (distinct : Function.Injective fun i => (y i).take k)
    (detect : ∀ i, (p.compile (ca pool none)).trace (x i) ((x i).length-1) ≠
      (p.compile (ca pool (some (root (y i))))).trace (x i) ((x i).length-1))
    (early : part.card*N*(p.cost 1+p.cost 1) ≤ Fintype.card ι*t)
    (late : ∀ i, ((x i).length-a)*N*(p.cost 1+p.cost 1) ≤ t*L) :
    Fintype.card ι*t*2 ≤ (supported (records p pool stem a N) y (k-L)).card := by
  have left := (before p pool part a N k (4*t) x y closed
    (fun i => (common i).symm ▸ covers i) (by omega) (by omega)
    (fun i => (lengths i).2.2) distinct).weaken early
  have right (i : ι) : ExceptAtMost t fun j : Fin (4*t) =>
      Quiet p pool (x i) a N (y i) k j →
        Ticket (book p pool (x i) a N) (y i) (k-L) j :=
    ExceptAtMost.copies pos ((after p pool (x i) a N (y i) k (4*t) L
      (lengths i).1 (lengths i).2.1 (by omega) (lengths i).2.2 (detect i)).weaken (late i))
  exact many p pool y common ((left.and (ExceptAtMost.rows right)).mono fun _ h => h.2 h.1)

end Frontier
end CellularAutomata.UniformLocal
