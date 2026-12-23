import CellularAutomata.proofs.uniform_local.packing.buffers

/-!
# A fixed number of samples for all sparse observers at once

Sample at the first epoch boundary strictly after each mesh pulse.
For a root hit use the mesh pulse one interval before its time bin.
The resulting boundary is on the right descent and still above the
event window. No effective test for a free term or a true path occurs
in the buffer recurrence or in the choice of times to sample.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open Classical

def bottom (n : ℕ) := 64*n/100
def top (n : ℕ) := 4*n/5

variable {α β E : Type} (C : CellAutomaton (Option β) (Option E))

def packet (y : Word β) := between C y (bottom y.length) (y.length-1)

def Suitable (y : Word β) (span b : ℕ) :=
  Sparse C y (bottom y.length) span ∧
  between C y (top y.length) (y.length-1) = [] ∧ (packet C y).length ≤ b

theorem packet_eq {y : Word β} {span b h : ℕ} (ok : Suitable C y span b)
    (low : top y.length ≤ h) (high : h < y.length) :
    between C y (bottom y.length) h = packet C y := by
  have le : bottom y.length ≤ h := by unfold bottom; unfold top at low; omega
  have quiet := ok.2.1
  rw [← join C y low (show h ≤ y.length-1 by omega),List.append_eq_nil_iff] at quiet
  rw [packet,← join C y le (show h ≤ y.length-1 by omega),quiet.2,List.append_nil]

def boundary (D H B j : ℕ) := j*(H/scale D)/B+1

variable {D H G B n t : ℕ}

private theorem mesh (band : H ≤ n ∧ n ≤ 2*H) (pos : 0 < B) (room : scale D*B ≤ H)
    (time : t < n) (tall : n-1 ≤ D*(t+1)) :
    ∃ j : Fin (2*bins D), boundary D H B j.val*B ≤ t ∧
      100*(D*(t-boundary D H B j.val*B)) ≤ 2*n := by
  let m := H/scale D
  have step : 0 < scale D := by unfold scale; omega
  have fit : B ≤ m := (Nat.le_div_iff_mul_le step).mpr (by rwa [Nat.mul_comm])
  have wide : scale D ≤ H := by
    have h := (Nat.mul_le_mul_left (scale D) (show 1 ≤ B from pos)).trans room
    rwa [mul_one] at h
  have mp := pos.trans_le fit
  have limit : 100*(D*m) ≤ H := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 100 (Nat.le_succ D))).trans
      (Nat.mul_div_le ..)
  have start : m ≤ t := by
    by_contra! tooSoon
    have := Nat.mul_le_mul_left D (show t+1 ≤ m from tooSoon)
    unfold scale at wide
    omega
  let j := t/m-1
  have idx : j < 2*bins D := by
    have len : n ≤ 2*bins D*m := by
      rw [Nat.mul_assoc]
      exact band.2.trans (Nat.mul_le_mul_left _ (wide_enough wide))
    exact (Nat.sub_le ..).trans_lt ((Nat.div_lt_iff_lt_mul mp).mpr (time.trans_le len))
  have prev := Nat.add_sub_cancel' ((Nat.le_div_iff_mul_le mp).mpr
    (show 1*m ≤ t by simpa))
  have bin : t/m = j+1 := by unfold j; omega
  have before := Nat.div_mul_le_self t m
  have after : t < (t/m+1)*m := (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  rw [bin,Nat.succ_mul] at before
  rw [bin,Nat.succ_mul,Nat.succ_mul] at after
  have high : boundary D H B j*B ≤ j*m + B := by
    rw [boundary,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have low : j*m < boundary D H B j*B := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  refine ⟨⟨j,idx⟩,by dsimp; omega,?_⟩
  have gap : t-boundary D H B j*B ≤ m+m := by omega
  apply (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left D gap)).trans
  rw [Nat.mul_add]
  omega

variable (T : Reader α β) (A : Advice α β)

/-- One sample site works simultaneously for independent event tracks.
It is read in the station for a prefix of the labelled input, not
necessarily the station for the entire address. -/
def Available (D H G B : ℕ) (x : Word α) :=
  ∃ (j : Fin (2*bins D)) (p : ℤ) (i : T.Slot),
    let k := boundary D H B j.val
    let m := k*B + p.natAbs + 1
    m ≤ x.length ∧ x.length < m+G ∧
    ∀ (E : Type) (C : CellAutomaton (Option (α × β)) (Option E)) (b : ℕ),
      Suitable C (A.retainInput x) (D*B) b →
      let v := packet C (A.retainInput x)
      recent v.length (buffer C T (x.take m) x.length G B b k p i) = v

variable {T A} [Alphabet α] [Alphabet β]

theorem available {x : Word α} (cover : T.Covers A.retainInput) (cost : Bounds T D)
    (band : H ≤ x.length ∧ x.length ≤ 2*H) (pos : 0 < B) (room : scale D*B ≤ H)
    (safe : ¬Far T A G x) : Available T A D H G B x := by
  have ample : 100*(D*B) + 100*B ≤ H := by
    rwa [scale,Nat.mul_assoc,Nat.add_mul,one_mul,Nat.mul_add 100] at room
  have big : 100 ≤ x.length := by omega
  obtain ⟨t,p,inside,i,hit⟩ := cover x (List.ne_nil_of_length_pos (by omega))
  rw [root,advice_len] at hit
  change Holds T x t p i (x.length-1) (A.retainInput x) at hit
  obtain ⟨j,early,lag⟩ := mesh band pos room (by omega : t < x.length) (height cost hit)
  let k := boundary D H B j.val
  obtain ⟨s,q,l,h,eq,lo,hi,minH,maxH,found⟩ :=
    descend_right cost hit (t-k*B) (by unfold k; omega)
  have time : s = k*B := by unfold k at eq ⊢; omega
  subst s
  have last : top x.length ≤ h := by unfold top k at *; omega
  have near : x.length ≤ k*B+q.natAbs+G := by
    by_contra! bad
    exact safe ⟨_,q,l,h,bad,by unfold top at last; omega,found⟩
  have legal : k*B+q.natAbs < x.length := by unfold k at *; omega
  refine ⟨j,q,l,legal,?_,?_⟩
  · change x.length < k*B+q.natAbs+1+G
    omega
  intro E obs b ok v
  have done := packet_eq obs ok (h := h) (by rwa [advice_len]) (by rw [advice_len]; omega)
  have sparse := ok.1
  rw [advice_len] at done sparse
  have branch := recorded obs cost safe (lo := bottom x.length)
    (by
      have := Nat.mul_le_mul_left D (show 1 ≤ B from pos)
      rw [mul_one] at this
      unfold bottom
      omega)
    (by unfold bottom; omega) sparse legal found (by omega) (done.symm ▸ ok.2.2)
  rw [done,buffer_before obs (List.take_prefix (k*B+q.natAbs+1) x)
    (by rw [List.length_take_of_le legal]; omega)] at branch
  exact (List.suffix_iff_eq_drop.mp branch).symm

def ReadoutBudget (T : Reader α β) (A : Advice α β) (D C : ℕ) :=
  ∀ (H : ℕ), 0 < H → ∀ (J : Finset ℕ) (trunk : Word α) (name : Word α → ℕ)
    (a : ℕ → Request α) (B : ℕ → ℕ),
    (∀ n ∈ J, (a n).Fits T D H trunk name n ∧ 0 < B n ∧ scale D*B n ≤ H) →
    ∑ n ∈ J, (a n).weight*((a n).words.filter
      (fun x => ¬Available T A D H (a n).G (B n) x)).card ≤ C*(2*H + ∑ n ∈ J, (a n).d)

theorem readout {γ : Type} [Alphabet γ] {B : Advice γ β}
    (h : B.IsUniformlyLocallySimulatable) (π : α → γ) :
    ∃ (T : Reader α β) (D C : ℕ), T.Covers (B.lift π).retainInput ∧ Bounds T D ∧
      ReadoutBudget T (B.lift π) D C := by
  obtain ⟨U,D,C,cover,cost,paid⟩ := confinement h π
  refine ⟨U,D,C,cover,cost,?_⟩
  intro H pos J trunk name a epoch good
  apply le_trans _ (paid H pos J trunk name a (fun n hn => (good n hn).1))
  refine Finset.sum_le_sum (fun n hn => Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro x hx
  obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hx
  obtain ⟨fit,live,room⟩ := good n hn
  have len := (variants_spec mem).2.trans fit.length
  refine Finset.mem_filter.mpr ⟨mem,?_⟩
  by_contra safe
  exact miss (available cover cost (by rw [len]; exact fit.band) live room safe)

end CellularAutomata.UniformLocal.Pace.Packing
