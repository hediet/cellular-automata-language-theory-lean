import CellularAutomata.proofs.uniform_local.packing.bands

/-!
# Amplifying the number of occupied places

A single good scale and a single depth band suffice for all paths.
After discarding the exceptional launches, charge the whole path or
one side of the depth cut. The upper band endpoint bounds every depth
on the path. Near-line charges above the cut are thus confined to the
chosen band; those below have bounded multiplicity even before pruning.
-/

namespace CellularAutomata.UniformLocal.MovingCuts.Diagram

open Classical

variable {ι σ : Type} [Fintype ι] [Fintype σ] {P : Diagram ι σ}
  {n d D Q W J u s e : ℕ} {S : Finset (Place σ)}

noncomputable def cold (P : Diagram ι σ) (n s : ℕ) :=
  (P.near n).filter fun z => P.depth z < s

omit [Fintype ι] [Fintype σ] in
private theorem inject_times (P : Diagram ι σ) (a : Launch ι) {I : Finset ℕ}
    {B : Finset (Place σ)} (mem : ∀ t ∈ I, P.site a t ∈ B) : I.card ≤ B.card :=
  Finset.card_le_card_of_injOn (P.site a) mem fun _ _ _ _ eq => congrArg Prod.fst eq

private theorem bill (h : P.Valid n d D Q S) {a : Launch ι} (mem : a ∈ P.starts)
    (fit : W*u ≤ d) (lo : 20*Fintype.card σ ≤ u) (hi : D*(W*u) < e) (s : ℕ) :
    let R := Fintype.card σ
    let f := fee P.X W u a
    let pay := P.Duty W u a
    W*f ≤ (S.filter pay).card ∨
    f ≤ 40*R*((P.hot n s e).filter pay).card ∨
    u ≤ 40*R*((P.cold n s).filter pay).card := by
  intro R f pay
  have time := h.time _ mem
  let y := fun t => (P.path a t).1
  have walk : Walk y (a.1-W*u) a.1 := fun t ht => h.walk _ mem t (by omega)
  rcases charges h.lines lo (fit.trans time.1) (a := a) (h.launch a mem) walk with
    ⟨size,use⟩|⟨k,hk,size,use⟩
  · left
    refine size.trans (inject_times P a (fun t ht => Finset.mem_filter.mpr
      ⟨(h.cover a mem t ?_).1,use t ht,rfl⟩))
    have := Finset.mem_Icc.mp ht
    exact Finset.mem_Icc.mpr (by omega)
  right
  let B := (P.hot n s e).filter pay
  let C := (P.cold n s).filter pay
  have cnt : (visits P.X y k a.1).card ≤ (B ∪ C).card := by
    apply inject_times P a
    intro t ht
    obtain ⟨atTime,nearby⟩ := Finset.mem_filter.mp ht
    have := Finset.mem_Icc.mp atTime
    have near := P.near_mem (z := P.site a t) (n := n) (by change t < n; omega) nearby
    have duty : pay (P.site a t) := ⟨use t ht,rfl⟩
    by_cases before : P.depth (P.site a t) < s
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨near,before⟩,duty⟩)
    have bound := (h.cover a mem t (Finset.mem_Icc.mpr (by omega))).2
    have lim := bound.trans_lt ((Nat.mul_le_mul_left D (show a.1-t ≤ W*u by omega)).trans_lt hi)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨near,le_of_not_gt before,lim⟩,duty⟩)
  have both : f ≤ 20*R*(B.card+C.card) :=
    size.trans (Nat.mul_le_mul_left _ (cnt.trans (Finset.card_union_le ..)))
  have uf : u ≤ f := le_max_left ..
  rw [Nat.mul_add] at both
  change f ≤ 40*R*B.card ∨ u ≤ 40*R*C.card
  rw [show 40*R = 2*(20*R) by omega,Nat.mul_assoc 2,Nat.mul_assoc 2]
  omega

private theorem shallow (h : P.Valid n d D Q S) (fit : W*u ≤ d)
    (lo : base (Fintype.card σ) J Q s ≤ u)
    {A : Finset (Launch ι)} (sub : A ⊆ P.starts)
    (many : ∀ a ∈ A, u ≤ 40*Fintype.card σ*((P.cold n s).filter (P.Duty W u a)).card) :
    A.card*J ≤ n*Fintype.card ι := by
  let R := Fintype.card σ
  have bills : u*A.card ≤ 40*R*Q^s*(P.cold n s).card := by
    refine count A (P.cold n s) (P.Duty W u) (fun _ => 1) (fun _ _ => by decide)
      (fun i hi => by simpa only [mul_one] using many i hi) ?_
    intro z hz a _ _
    rw [mul_one]
    apply le_trans _ (h.few s z (Finset.mem_filter.mp hz).2)
    apply Finset.card_le_card
    intro i hi
    obtain ⟨mem,visit⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨sub mem,uses_of_duty fit visit⟩
  have lim := (Finset.card_filter_le (P.near n) (fun z => P.depth z < s)).trans (P.near_size n)
  have small := bills.trans (Nat.mul_le_mul_left _ lim)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u by unfold base at lo; omega)
  calc
    _ = u*A.card*J := by ring
    _ ≤ 40*R*Q^s*(5*R*(n*Fintype.card ι))*J := Nat.mul_le_mul_right J small
    _ = 40*R*J*(5*R)*Q^s*(n*Fintype.card ι) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_add_left _ 1).trans lo)

private theorem pay (h : P.Valid n d D Q S) (fit : W*u ≤ d) (pos : 0 < u)
    {A : Finset (Launch ι)} (sub : A ⊆ P.starts) (keep : ∀ a ∈ A, Kept P.X W u J a)
    {B : Finset (Place σ)} {L H : ℕ}
    (many : ∀ a ∈ A, L*fee P.X W u a ≤ H*(B.filter (P.Duty W u a)).card) :
    L*A.card ≤ H*congestion J*B.card := by
  apply count A B (P.Duty W u) (fee P.X W u) _ many
  · exact fun z _ a ha => h.charged fit sub keep z a ha
  exact fun _ _ => pos.trans_le (le_max_left ..)

/-- The error term is uniform in `W`. For a positive density of
launches one can fix `J` once and then request arbitrary amplification. -/
theorem Valid.occupancy (h : P.Valid n d D Q S)
    (len : d ≤ n) (pos : 0 < W) (jp : 0 < J) (qp : 0 < Q)
    (room : depthBound (Fintype.card σ) J D Q W ≤ d) :
    W*(P.starts.card*J) ≤ congestion J*S.card*J + W*(10*(n*Fintype.card ι)) := by
  let R := Fintype.card σ
  let N := n*Fintype.card ι
  obtain ⟨s,within,discount⟩ := P.band n J D Q W
  let e := next R J D Q W s
  have fits : W*ceiling R J Q W s ≤ d := by
    unfold R
    have := within.trans room
    unfold next at this
    rw [Nat.add_mul,one_mul] at this
    omega
  obtain ⟨u,lo,hi,A,sub,cost,keep⟩ := h.prune pos J s fits len
  have fit := (Nat.mul_le_mul_left W hi).trans fits
  have upper : D*(W*u) < e := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left D (Nat.mul_le_mul_left W hi))
    unfold e R next
    rw [Nat.add_mul,one_mul]
    omega
  have up : 0 < u := by unfold base at lo; omega
  have big : 20*R ≤ u := by
    by_cases r : R = 0
    · simp [r]
    have t : 0 < J*(5*R)*Q^s := by have : 0 < R := Nat.pos_of_ne_zero r; positivity
    have a := Nat.mul_le_mul_left (40*R) (show 1 ≤ J*(5*R)*Q^s from t)
    rw [mul_one,← Nat.mul_assoc,← Nat.mul_assoc] at a
    exact (show 20*R ≤ 40*R by omega).trans (a.trans ((Nat.le_add_left _ 1).trans lo))
  let B := A.filter fun a => W*fee P.X W u a ≤ (S.filter (P.Duty W u a)).card
  let C := A.filter fun a =>
    fee P.X W u a ≤ 40*R*((P.hot n s e).filter (P.Duty W u a)).card
  let E := A.filter fun a => u ≤ 40*R*((P.cold n s).filter (P.Duty W u a)).card
  have split : A ⊆ B ∪ (C ∪ E) := by
    intro a ha
    rcases bill h (sub ha) fit big upper s with b|c|g
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,b⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,c⟩))
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,g⟩))
  have b : W*B.card ≤ congestion J*S.card := by
    have t := pay h fit up (A := B) (B := S) (H := 1) (L := W)
      (fun _ ha => sub (Finset.mem_filter.mp ha).1)
      (fun _ ha => keep _ (Finset.mem_filter.mp ha).1)
      (fun _ ha => by rw [one_mul]; exact (Finset.mem_filter.mp ha).2)
    rwa [one_mul] at t
  have c : C.card*J ≤ N := by
    have t := pay h fit up (A := C) (B := P.hot n s e) (H := 40*R) (L := 1)
      (fun _ ha => sub (Finset.mem_filter.mp ha).1)
      (fun _ ha => keep _ (Finset.mem_filter.mp ha).1)
      (fun _ ha => by rw [one_mul]; exact (Finset.mem_filter.mp ha).2)
    rw [one_mul] at t
    apply (Nat.mul_le_mul_right J t).trans
    rw [Nat.mul_right_comm]
    exact discount
  have g := shallow h fit lo (A := E) (fun _ ha => sub (Finset.mem_filter.mp ha).1)
    (fun _ ha => (Finset.mem_filter.mp ha).2)
  have cnt := (Finset.card_le_card split).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left (Finset.card_union_le ..) _))
  have t := Nat.mul_le_mul_right J cnt
  rw [Nat.add_mul,Nat.add_mul] at t
  have q : P.starts.card*J ≤ B.card*J + 10*N := by unfold N at *; omega
  apply (Nat.mul_le_mul_left W q).trans
  rw [Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _

end CellularAutomata.UniformLocal.MovingCuts.Diagram
