import CellularAutomata.proofs.uniform_local.records
import CellularAutomata.proofs.uniform_local.fan

/-!
# A cut with an independent retained label

Use every binary labelling of the first `k` positions, making the target
paths from column `k` distinguishable. Put the source cut a fixed number
of columns earlier. All the work before it is shared on a binary tree.
-/

namespace CellularAutomata.UniformLocal.Frontier

open LabelTree Probe

variable {α β : Type} {k : ℕ}

abbrev Label (k : ℕ) := ↥(labels k)

theorem card_label (k : ℕ) : Fintype.card (Label k) = 2^k := by
  rw [Fintype.card_coe,labels_size]

def input (w : Word α) (i : Label k) := w ⨂ extend w.length i.val

theorem input_length {w : Word α} (h : k ≤ w.length) (i : Label k) :
    (input w i).length = w.length := by simp [input,extend_length i.property h]

variable [Alphabet α]

def target (A : Advice α β) (w : Word α) (i : Label k) :=
  (A.lift (Prod.fst : α × Bool → α)).retainInput (input w i)

theorem target_snd (A : Advice α β) {w : Word α} (h : k ≤ w.length) (i : Label k) :
    (target A w i).map Prod.snd = A w := by
  simp only [target,Advice.retainInput_snd,Advice.lift,input,
    List.map_fst_zip (extend_length i.property h).ge]

private theorem distinct (A : Advice α β) {w : Word α} (h : k ≤ w.length) :
    Function.Injective fun i : Label k => (target A w i).take k := by
  let read := fun v : Word ((α × Bool) × β) => (v.map Prod.fst).map Prod.snd
  have eq (i : Label k) : read ((target A w i).take k) = i.val := by
    simp only [read,target,List.map_take,Advice.retainInput_fst,input,
      List.map_snd_zip (extend_length i.property h).le]
    rw [extend,List.take_left' (mem_labels.mp i.property)]
  intro i j same
  exact Subtype.ext ((eq i).symm.trans ((congrArg read same).trans (eq j)))

def stem (v : Word α) (i : Label k) := v ⨂ i.val

private theorem common (v w : Word α) (pre : v <+: w) (a : ℕ) (ha : a ≤ v.length)
    (i : Label v.length) : rim (input w i) a = rim (stem v i) a := by
  have eq : (input w i).take v.length = stem v i := by
    simp only [input,stem,List.zip_eq_zipWith,List.take_zipWith,
      ← List.prefix_iff_eq_take.mp pre,extend,List.take_left' (mem_labels.mp i.property)]
  rw [← eq,rim,rim,List.take_take,List.take_take,min_eq_left ha,min_eq_left (by omega)]

private def part (v : Word α) (a : ℕ) :=
  ((Finset.range (a+1)).biUnion labels).image (v.zip ·)

private theorem part_size (v : Word α) (a : ℕ) : (part v a).card ≤ 2^a+2^a := by
  apply Finset.card_image_le.trans
  apply Finset.card_biUnion_le.trans
  simp only [labels_size,Nat.geomSum_eq (by decide : 2 ≤ 2) (a+1),
    Nat.reduceSub,Nat.div_one,pow_succ]
  omega

omit [Alphabet α] in
private theorem zip_take (w : Word α) (u : Word Bool) (j : ℕ) :
    (w ⨂ u).take j = w ⨂ u.take j := by
  apply List.ext_getElem (by simp;omega)
  intro i _ _
  simp

private theorem closed (v : Word α) (a : ℕ) :
    ∀ w ∈ part v a, ∀ u : Word (α × Bool), u <+: w → u ∈ part v a := by
  intro w hw u hu
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨j,hj,mem⟩ := Finset.mem_biUnion.mp hl
  refine Finset.mem_image.mpr ⟨l.take u.length,?_,(zip_take _ _ _).symm.trans
    (List.prefix_iff_eq_take.mp hu).symm⟩
  refine Finset.mem_biUnion.mpr ⟨_,?_,mem_labels.mpr rfl⟩
  simp only [List.length_take,mem_labels.mp mem]
  exact Finset.mem_range.mpr ((min_le_right _ _).trans_lt (Finset.mem_range.mp hj))

private theorem covers (v : Word α) (a : ℕ) (i : Label v.length) :
    rim (stem v i) a ⊆ part v a := by
  have hit (j : ℕ) (hj : j ≤ a) : (stem v i).take j ∈ part v a := by
    rw [stem,zip_take]
    refine Finset.mem_image.mpr ⟨_,Finset.mem_biUnion.mpr
      ⟨_,?_,mem_labels.mpr rfl⟩,rfl⟩
    exact Finset.mem_range.mpr (by rw [List.length_take];omega)
  exact Finset.insert_subset (hit a le_rfl) (Finset.singleton_subset_iff.mpr
    (hit (a-1) (by omega)))

def gap (c : ℕ) := 128*(c+1)

def span (c : ℕ) := gap c * gap c

theorem gap_pos (c : ℕ) : 128 ≤ gap c := by unfold gap;omega

theorem span_ge (c : ℕ) : gap c ≤ span c :=
  Nat.le_mul_of_pos_left _ (by have := gap_pos c;omega)

private theorem early (v : Word α) (c : ℕ) (large : gap c ≤ v.length) :
    (part v (v.length-gap c)).card * (2*v.length) * c ≤
      Fintype.card (Label v.length)*(v.length/16) := by
  let a := v.length-gap c
  let t := v.length/16
  have h := gap_pos c
  have size : 2*v.length ≤ 64*t := by unfold t;omega
  have power : 128*c ≤ 2^(gap c) := by
    exact le_trans (by unfold gap;omega : 128*c ≤ gap c) Nat.lt_two_pow_self.le
  rw [card_label]
  calc
    _ ≤ (2^a+2^a)*(64*t)*c := Nat.mul_le_mul_right _ (Nat.mul_le_mul (part_size v a) size)
    _ = 2^a*(128*c)*t := by ring
    _ ≤ 2^a*2^(gap c)*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ power)
    _ = _ := by rw [← pow_add,show a+gap c = v.length from Nat.sub_add_cancel large]

private theorem late (c n k : ℕ) (lower : k ≤ n) (large : gap c ≤ k) :
    (n-(k-gap c))*(2*k)*c ≤ k/16*(span c*(n-k+1)) := by
  have h := gap_pos c
  have width : n-(k-gap c) ≤ gap c*(n-k+1) := by
    rw [Nat.mul_add_one]
    have := Nat.le_mul_of_pos_left (n-k) (by omega : 0 < gap c)
    omega
  calc
    _ ≤ gap c*(n-k+1)*(64*(k/16))*c :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul width (by omega))
    _ = k/16*(gap c*(64*c)*(n-k+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by unfold gap;omega : 64*c ≤ gap c)))

variable [Alphabet β]
  (p : Program (Option (α × Bool)) (Option ((α × Bool) × β)) Bool)
  (pool : Finset (Term (Option ((α × Bool) × β))))

def cost := p.cost 1+p.cost 1

noncomputable def archive (v : Word α) :=
  records p pool (stem (k := v.length) v) (v.length-gap (cost p)) (2*v.length)

theorem archive_size (v : Word α) :
    (archive p pool v).card ≤ Fintype.card (Label v.length) * (2*(2*v.length)*p.slots) :=
  records_size _ _ _ _ _

theorem archive_mass (A : Advice α β)
    (correct : CellAutomaton.PreservesRtEndpointOn
      (A.lift (Prod.fst : α × Bool → α)).retainInput (fun _ => True) p.compile)
    {v w : Word α} (pre : v <+: w)
    (near : 2*span (cost p)*(w.length-v.length+1) ≤ v.length)
    (sub : ∀ i : Label v.length, (root (target A w i)).nodes ⊆ pool) :
    Fintype.card (Label v.length)*(v.length/16)*2 ≤
      (supported (archive p pool v) (target A w)
        (v.length-span (cost p)*(w.length-v.length+1))).card := by
  let c := cost p
  let k := v.length
  let L := span c*(w.length-k+1)
  have large : gap c ≤ k := by
    have := span_ge c
    change 2*span c*(w.length-k+1) ≤ k at near
    rw [Nat.mul_add_one] at near
    omega
  have big := gap_pos c
  have len := pre.length_le
  have lo : w.length-k+1 ≤ L :=
    Nat.le_mul_of_pos_left _ (by have := span_ge c;omega)
  have hi : 2*L ≤ k := by unfold L; rw [← Nat.mul_assoc]; exact near
  apply mass p pool (part v (k-gap c)) (k-gap c) (2*k) k (k/16) L
    (stem v) (input w) (target A w) (common v w pre _ (Nat.sub_le _ _))
    (closed _ _) (covers _ _) (by omega) (by omega) _ (distinct A len) _
    (early v c large)
  · intro i
    rw [input_length len]
    exact late c _ _ len large
  · intro i
    rw [target,advice_len,input_length len]
    unfold k at *
    omega
  · intro i
    have hne : input w i ≠ [] := List.ne_nil_of_length_pos
      (by rw [input_length len];unfold k at *;omega)
    have nonempty : target A w i ≠ [] := List.ne_nil_of_length_pos (by
      rw [target,advice_len]
      exact List.length_pos_of_ne_nil hne)
    rw [correct _ _ trivial hne,correct _ _ trivial hne]
    have ne := detects pool _ nonempty (sub i) _ (Term.mem_nodes _)
    simpa only [target,advice_len] using ne

end CellularAutomata.UniformLocal.Frontier
