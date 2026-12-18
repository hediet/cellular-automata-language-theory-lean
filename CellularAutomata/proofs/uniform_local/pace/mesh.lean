import CellularAutomata.proofs.uniform_local.pace.visibility
import CellularAutomata.proofs.uniform_local.unit.strip

/-!
# A finite mesh of high exact tips

Round the time of the unknown query down to a multiple of `m = ⌊(n-1)/L⌋`.
This loses at most `D*m` target levels along the right edge. On a good
labelling both ends are visible up to a constant, so the new position is
within a constant of a fixed rational ray of speed at most one. The same
table and denominator work at arbitrarily high confidence.
-/

namespace CellularAutomata.UniformLocal.Pace

open Visibility LabelTree
open UnitRate (Lane seat delta seated)

namespace Mesh

abbrev Ray (L : ℕ) := Fin (L/2+1)
abbrev Site (L K : ℕ) := Ray L × Lane K

variable {α β : Type} {D L K g m n t : ℕ} {p : ℤ}

def time (L m : ℕ) (r : Ray L) := (L-r.val)*m
def pos (m : ℕ) (s : Site L K) := (↑(s.1.val*m) : ℤ) + delta s.2

private theorem locate (block : L*m < n ∧ n ≤ L*m+L) (large : 2*g+L < m)
    (inside : t + p.natAbs < n) (see : ¬blind n g t p) (aligned : m ∣ t) :
    ∃ s : Site L (L+g), time L m s.1 = t ∧ pos m s = p := by
  obtain ⟨r,rfl⟩ := aligned
  rw [mul_comm m r] at inside see ⊢
  have le : r ≤ L := by
    by_contra! gt
    have := Nat.mul_le_mul_right m gt
    rw [Nat.succ_mul] at this
    omega
  let d := L-r
  have sum : r*m + d*m = L*m := by rw [← Nat.add_mul,Nat.add_sub_of_le le]
  unfold blind at see
  have slow : d ≤ r := by
    by_contra! gt
    have := Nat.mul_le_mul_right m gt
    rw [Nat.succ_mul] at this
    omega
  let a : Ray L := ⟨d,by unfold d at *;omega⟩
  refine ⟨(a,seat (L+g) (p-↑(d*m))),?_,?_⟩
  · change (L-(L-r))*m = r*m
    rw [Nat.sub_sub_self le]
  · change ↑(d*m) + delta (seat _ _) = p
    rw [seated (by omega)]
    omega

variable [Alphabet α] [Alphabet β] (U : Machine α β) (A : Advice α β)

def Found (L K rate : ℕ) (w : Word α) (x : Word Bool) :=
  let m := (w.length-1)/L
  ∃ (s : Site L K) (i : U.Slot) (h : ℕ),
    h ≤ w.length-1 ∧ rate*(w.length-1-h) ≤ w.length-1 ∧
    time L m s.1 + (pos m s).natAbs < w.length ∧
    Holds U (w ⨂ x) (time L m s.1) (pos m s) i h (word A w x)

private theorem blocks (pos : 0 < L) (big : L*(2*g+L+2) ≤ n)
    (eq : m = (n-1)/L) :
    L*m < n ∧ n ≤ L*m+L ∧ 2*g+L < m := by
  subst m
  have b := Nat.div_add_mod (n-1) L
  have e := Nat.mod_lt (n-1) pos
  rw [Nat.mul_succ] at big
  have far : 2*g+L+1 ≤ (n-1)/L := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    omega
  omega

private theorem find {rate : ℕ} (cover : U.Covers (A.lift (Prod.fst : Input α → α)).retainInput)
    (cost : Bounds U D) (pace : 8*D+2 ≤ L) (accuracy : rate*D ≤ L)
    (w : Word α) (long : L*(2*g+L+2) ≤ w.length) {x : Word Bool}
    (len : x.length = w.length) (good : ¬Miss U A w g D ((w.length-1)/L) x) :
    Found U A L (L+g) rate w x := by
  let m := (w.length-1)/L
  obtain ⟨lo,hi,large⟩ := blocks (by omega) long (rfl : m = _)
  have ne : w ⨂ x ≠ [] := List.ne_nil_of_length_pos (by simp [len];omega)
  obtain ⟨t,p,inside,i,top⟩ := cover _ ne
  have exactWord : (A.lift (Prod.fst : Input α → α)).retainInput (w ⨂ x) = word A w x := by
    simp [Advice.retainInput,Advice.annotate,Advice.lift,word,List.map_fst_zip len.ge]
  rw [exactWord,root,length_word A w len] at top
  simp only [List.length_zip,len,min_self] at inside
  have room := Nat.mul_le_mul_right m pace
  rw [Nat.add_mul,Nat.mul_assoc] at room
  have d := Nat.mod_lt t (show 0 < m by omega)
  have charge := Nat.mul_le_mul_left D d.le
  obtain ⟨s,q,j,h,eq,left,right,depth,upper,hit⟩ :=
    descend_right cost (w := w ⨂ x) (p := p) (t := t) (i := i) top (t%m) (by omega)
  have within : s + q.natAbs < w.length := by omega
  have see : ¬blind w.length g s q := by
    intro miss
    exact good ⟨s,q,j,h,within,miss,by change w.length ≤ h+2*(D*m)+1;omega,hit⟩
  have align : m ∣ s := ⟨t/m,by have := Nat.div_add_mod t m;omega⟩
  obtain ⟨site,tick,spot⟩ := locate ⟨lo,hi⟩ large within see align
  refine ⟨site,j,h,upper,?_,?_,?_⟩
  · have loss : w.length-1-h ≤ D*m := by omega
    have bound := Nat.mul_le_mul_right m accuracy
    rw [Nat.mul_assoc] at bound
    exact (Nat.mul_le_mul_left _ loss).trans (bound.trans (by omega))
  · change time L m site.1 + (pos m site).natAbs < w.length
    rwa [tick,spot]
  · change Holds U (w ⨂ x) (time L m site.1) (pos m site) j h (word A w x)
    rwa [tick,spot]

theorem sample {rate c : ℕ} (cover : U.Covers (A.lift (Prod.fst : Input α → α)).retainInput)
    (cost : Bounds U D) (pace : 8*D+2 ≤ L) (accuracy : rate*D ≤ L)
    (many : c*(2*L)*(4*Fintype.card U.Slot) < 2^g)
    (w : Word α) (long : L*(2*g+L+2) ≤ w.length) :
    ∃ bad : Finset (Word Bool), bad.card*c < 2^w.length ∧
      ∀ x : Word Bool, x.length = w.length → x ∉ bad → Found U A L (L+g) rate w x := by
  classical
  let m := (w.length-1)/L
  obtain ⟨lo,hi,large⟩ := blocks (by omega) long (rfl : m = _)
  have room := Nat.mul_le_mul_right m pace
  rw [Nat.add_mul,Nat.mul_assoc] at room
  let bad := (labels w.length).filter (Miss U A w g D m)
  refine ⟨bad,?_,fun x len clean => find U A cover cost pace accuracy w long len
    (fun miss => clean (Finset.mem_filter.mpr ⟨mem_labels.mpr len,miss⟩))⟩
  have estimate := count U A w (m := m) (g := g) cost (by omega) bad fun x hx =>
    ⟨mem_labels.mp (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have positive := Nat.le_mul_of_pos_left m (show 0 < L by omega)
  have crude : w.length ≤ 2*L*m := by rw [Nat.mul_assoc];omega
  suffices bad.card*c*m < 2^w.length*m by exact Nat.lt_of_mul_lt_mul_right this
  calc
    _ = bad.card*m*c := by ring
    _ ≤ (2*L*m * (Fintype.card U.Slot * (2 * 2^(w.length-g+1))))*c :=
      Nat.mul_le_mul_right _ (estimate.trans (Nat.mul_le_mul_right _ crude))
    _ = (c*(2*L)*(4*Fintype.card U.Slot))*2^(w.length-g)*m := by rw [pow_succ];ring
    _ < 2^g*2^(w.length-g)*m := by
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right many (by positivity)) (by omega)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le (by omega : g ≤ w.length)]

theorem of_uniform {A : Advice α β} (uniform : A.IsUniformlyLocallySimulatable) :
    ∃ U : Machine α β, U.Covers (A.lift (Prod.fst : Input α → α)).retainInput ∧
      ∀ rate : ℕ, ∃ L > 0, ∀ c : ℕ, ∃ K N, ∀ w : Word α, N ≤ w.length →
        ∃ bad : Finset (Word Bool), bad.card*c < 2^w.length ∧
          ∀ x : Word Bool, x.length = w.length → x ∉ bad → Found U A L K rate w x := by
  obtain ⟨P,ok⟩ := uniform (Input α) Prod.fst Bool
  obtain ⟨U,cover⟩ := P.cover ok
  obtain ⟨D,cost⟩ := bounded U
  refine ⟨U,cover,fun rate => ?_⟩
  let L := 8*D+2+rate*D
  refine ⟨L,by unfold L;omega,fun c => ?_⟩
  let g := c*(2*L)*(4*Fintype.card U.Slot)
  exact ⟨_,_,sample U A cover cost (by unfold L;omega : 8*D+2 ≤ L)
    (by unfold L;omega) (Nat.lt_two_pow_self (n := g))⟩

end Mesh
end CellularAutomata.UniformLocal.Pace
