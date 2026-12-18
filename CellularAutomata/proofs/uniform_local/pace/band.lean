import CellularAutomata.proofs.uniform_local.pace.trajectory

/-!
# A linear bank of actual registers for near-cut words

Sample equally spaced physical times. A long enough spine crosses one
of these rows. The lag then bounds the number of possible columns,
including on the negative half-line. This samples whole *values*, not
their possibly different histories. The grid is mathematical: no CA
is assumed to know the cut length or to compute the colouring.
-/

namespace CellularAutomata.UniformLocal.Pace

open Visibility Diagonal Diagonal.History

variable {α β : Type}

namespace Band

abbrev Address (T : Machine α β) (D L b : ℕ) :=
  Fin (8*(D+1)) × Fin (b+L+2) × Bool × T.Slot

theorem size (T : Machine α β) (D L b : ℕ) :
    Fintype.card (Address T D L b) = 8*(D+1)*((b+L+2)*(2*Fintype.card T.Slot)) := by
  simp [Address]

def stride (D k : ℕ) := (k-1)/(8*(D+1))+1

def inspect (T : Machine α β) (D L b : ℕ) (v : Word (Input α)) (z : Address T D L b) :=
  let s := z.1.val*stride D v.length
  let x : ℤ := ↑v.length-1-z.2.1.val-s
  let p := if z.2.2.1 then x else -1-x
  ((T.run v s p).2 z.2.2.2).close

variable {T : Machine α β} {D L b t : ℕ} {v : Word (Input α)} {y : Word (Output α β)}

private theorem row {k m : ℕ} (lt : t < k) (enough : k ≤ 2*m) :
    t / stride D k < 8*(D+1) ∧ 4*((D+1)*(t % stride D k))+1 ≤ m := by
  let q := 8*(D+1)
  have pos : 0 < q := by unfold q;omega
  have bound : k ≤ q*stride D k := by
    have := Nat.div_add_mod (k-1) q
    have := Nat.mod_lt (k-1) pos
    rw [show stride D k = (k-1)/q+1 from rfl,Nat.mul_succ]
    omega
  refine ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (lt.trans_le bound),?_⟩
  have r : t % stride D k ≤ (k-1)/q :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (show 0 < stride D k from Nat.succ_pos _))
  have h := (Nat.mul_le_mul_left q r).trans (Nat.mul_div_le ..)
  unfold q at h
  rw [mul_assoc] at h
  omega

theorem sample (copy : Spine T D L v y t) (lt : t < v.length)
    (long : v.length ≤ 2*y.length) (lag : v.length ≤ y.length+b) :
    ∃ z : Address T D L b, ∃ e, 3*y.length ≤ 4*(e+1) ∧ inspect T D L b v z = tip e y := by
  obtain ⟨small,room⟩ := row (D := D) lt long
  obtain ⟨s,p,i,e,time,inside,lead,tall,hit⟩ := copy _ room
  let a : Fin (8*(D+1)) := ⟨_,small⟩
  let j : Fin (b+L+2) := ⟨v.length-1-frame s p,by omega⟩
  have atTime : a.val*stride D v.length = s := by
    rw [mul_comm]
    have := Nat.div_add_mod t (stride D v.length)
    change stride D v.length * (t / stride D v.length) = s
    omega
  let x : ℤ := ↑v.length-1-j.val-s
  have atCell : (if decide (0 ≤ p) then x else -1-x) = p := by
    unfold x j
    simp only [frame,decide_eq_true_eq]
    unfold frame at inside
    split <;> omega
  refine ⟨(a,j,decide (0 ≤ p),i),e,tall,?_⟩
  simp only [inspect,atTime]
  rw [show (↑v.length-1-j.val-s : ℤ) = x from rfl,atCell]
  exact hit

variable [Alphabet α] [Alphabet β]

def bank (T : Machine α β) (D L b : ℕ) (v : Word (Input α)) :=
  Finset.univ.image fun z => (inspect T D L b v z).payload

theorem bank_size (T : Machine α β) (D L b : ℕ) (v : Word (Input α)) :
    (bank T D L b v).card ≤ 8*(D+1)*((b+L+2)*(2*Fintype.card T.Slot)) :=
  Finset.card_image_le.trans_eq (Finset.card_univ.trans (size T D L b))

theorem mem (copy : Spine T D L v y t) (lt : t < v.length)
    (long : v.length ≤ 2*y.length) (lag : v.length ≤ y.length+b) :
    y ∈ bank T D L b v := by
  obtain ⟨z,e,high,eq⟩ := sample copy lt long lag
  exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,eq ▸ tip_payload e y (by omega)⟩

end Band

variable [Alphabet α] [Alphabet β] {A : Advice α β}

/-- Pick one split for each complete word. At each nonempty stem, all
these choices on short extensions draw their *entire* emitted words
from the same linear-size bank. There is no truncation to a requested
depth and no separate choice of split at different stems. -/
theorem band_trajectory (uniform : A.IsUniformlyLocallySimulatable) :
    ∃ (T : Machine α β) (D L : ℕ) (G : Advice α (Input α)) (a : Word α → Line T),
      G.causal ∧ (∀ w, (G w).map Prod.fst = w) ∧
      (∀ w, History.output T w.length (a w) = (A.lift Prod.fst).retainInput (G w)) ∧
      ∀ (p : Word α) b, 2*b < p.length → ∀ s, 2*budget T*s.length ≤ b →
        let y := History.output T p.length (a (p ++ s))
        p.length ≤ y.length+b ∧ y.length ≤ p.length+L+1 ∧ y ∈ Band.bank T D L b (G p) := by
  obtain ⟨T,D,L,G,causal,raw,_,_,run⟩ := trajectory uniform
  choose a full good using run
  refine ⟨T,D,L,G,a,causal,raw,full,fun p b near s short => ?_⟩
  intro y
  obtain ⟨back,lo,hi⟩ := good _ p (List.prefix_append p s)
  rw [List.length_append,Nat.add_sub_cancel_left,Nat.add_mul,one_mul] at lo
  have lag : p.length ≤ y.length+b := by unfold y;omega
  refine ⟨lag,hi,?_⟩
  unfold Backed at back
  dsimp only at back
  rw [advice_len] at back
  rcases back with silent|⟨t,q,_,lt,_,_,_,copy⟩
  · have empty : y.length = 0 := by rw [show y = [] from silent];rfl
    omega
  exact Band.mem copy (by rw [advice_len];unfold frame at lt;omega)
    (by rw [advice_len];omega) (by rwa [advice_len])

end CellularAutomata.UniformLocal.Pace
