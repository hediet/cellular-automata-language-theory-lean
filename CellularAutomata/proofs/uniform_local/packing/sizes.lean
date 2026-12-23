import CellularAutomata.proofs.uniform_local.packing.recovery
import CellularAutomata.proofs.uniform_local.packing.towers

/-!
# Choosing all widths from the job size alone

Round the iterated logarithm down to a power of two `L`. A group
contains `L^2` addresses. Even an exponential epoch (a return sweep
of a binary counter for every increment) fits between events. Eleven
possibly overlapping rectangles cover everything before the gate area.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

def epoch (L : ℕ) := 4*L*2^L

private def need {α β : Type} [Alphabet β] (T : Table (Option α) (Option β)) (D x : ℕ) :=
  threshold T D (x*x) + 2*scale D*epoch x + 128*x*(x*x+D*epoch x)

def level (a d : ℕ) := Nat.log 2 (logs a d)

def shape (a n d : ℕ) : Rectangle :=
  let l := level a d
  ⟨n,d,Nat.log 2 d-(6+l),2*l,2^l,0⟩

namespace Rectangle

def slice (r : Rectangle) (i : Fin 11) : Rectangle :=
  {r with stop := min r.stem (r.n-r.d + 12*r.width*(i.val+1))}

variable {β : Type} [Alphabet β]

structure Sized (r : Rectangle) (T : Reader (Label β) β) (D H : ℕ) : Prop where
  lower : 64*r.width ≤ r.d
  upper : r.d < 128*r.width
  ready : ∀ i, (r.slice i).Ready T D H (epoch r.L)

private theorem twice (l : ℕ) : 2*l ≤ 2^l := by
  cases l with
  | zero => decide
  | succ l => rw [pow_succ]; have := Nat.lt_two_pow_self (n := l); omega

private theorem choose_sizes (T : Reader (Label β) β) (D H n d l : ℕ)
    (band : H ≤ n ∧ n ≤ 2*H) (suffix : d ≤ n) (room : need T D (2^l) ≤ d) :
    Sized ⟨n,d,Nat.log 2 d-(6+l),2*l,2^l,0⟩ T D H := by
  let L := 2^l
  let k := Nat.log 2 d-(6+l)
  let m := 2^k
  let w := m*L
  have pos : 0 < L := by unfold L; positivity
  change threshold T D (L*L) + 2*scale D*epoch L + 128*L*(L*L+D*epoch L) ≤ d at room
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [pow_succ] at upper
  have enough : 64*L*(L*L+D*epoch L) ≤ 2^Nat.log 2 d := by
    rw [Nat.mul_assoc 128] at room
    rw [Nat.mul_assoc 64]
    omega
  have many : 0 < L*L+D*epoch L := by positivity
  have safe : 2^(6+l) ≤ 2^Nat.log 2 d := by
    rw [pow_add]
    exact (Nat.le_mul_of_pos_right (64*L) many).trans enough
  have fit := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp safe
  have split : 2^Nat.log 2 d = 64*L*m := by
    calc
      _ = 2^(6+l+k) := by rw [show 6+l+k = Nat.log 2 d by unfold k; omega]
      _ = _ := by rw [pow_add,pow_add]; rfl
  rw [split] at enough
  have grid := Nat.le_of_mul_le_mul_left enough (by positivity)
  have group : 2*l ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [two_mul,pow_add]
    exact (Nat.le_add_right ..).trans grid
  have columns : 64*w = 2^Nat.log 2 d := by rw [split]; unfold w; ring
  have lower : 64*w ≤ d := by
    rw [columns]
    have : 0 < 128*L*(L*L+D*epoch L) := by positivity
    exact Nat.pow_log_le_self _ (by omega)
  have high : d < 128*w := by omega
  have tall : L ≤ w := Nat.le_mul_of_pos_left _ (by unfold m; positivity)
  have small : k+1 ≤ w :=
    (show k+1 ≤ m from Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ pos)
  have tail : 32*(L+k+1) ≤ d := by omega
  have weight : 2^(2*l) = L*L := by rw [two_mul,pow_add]
  refine ⟨lower,high,fun i => ?_⟩
  let r : Rectangle := ⟨n,d,k,2*l,L,0⟩
  have left : n-d+12*w ≤ min (n-(L+k)) (n-d+12*w*(i.val+1)) := by
    rw [Nat.mul_succ]; omega
  have good : (r.slice i).Valid :=
    ⟨suffix,tail,left,min_le_left ..,pos,group,twice l⟩
  refine ⟨good,band,?_,?_,?_,?_,?_⟩
  · change threshold T D (2^(2*l)) ≤ d
    rw [weight]; omega
  · change 0 < epoch L
    unfold epoch; positivity
  · change scale D*epoch L ≤ H
    rw [Nat.mul_assoc 2] at room
    omega
  · exact (Nat.le_add_left ..).trans grid
  · exact weight.ge

theorem sizes (T : Reader (Label β) β) (D : ℕ) :
    ∃ a N, ∀ H n d, H ≤ n → n ≤ 2*H → N ≤ d → d ≤ n → (shape a n d).Sized T D H := by
  have cost : Elementary (epoch) :=
    ((Elementary.const 4).mul .input).mul ((Elementary.const 2).pow .input)
  have sq := Elementary.input.mul .input
  have enough : Elementary (need T D) :=
    ((Elementary.packing T D sq).add ((Elementary.const (2*scale D)).mul cost)).add
      (((Elementary.const 128).mul .input).mul (sq.add ((Elementary.const D).mul cost)))
  obtain ⟨a,good⟩ := enough
  refine ⟨a,tower a 2,fun H n d lo hi big le => ?_⟩
  have pos : 2 ≤ logs a d := (logs_tower a 2).symm.le.trans (logs_mono a big)
  have small : 2^level a d ≤ logs a d := Nat.pow_log_le_self _ (by omega)
  exact choose_sizes T D H n d (level a d) ⟨lo,hi⟩ le ((good _).trans
    ((tower_mono a small).trans (tower_logs ((tower_mono a (by decide : 1 ≤ 2)).trans big))))

end Rectangle
end CellularAutomata.UniformLocal.Pace.Packing
