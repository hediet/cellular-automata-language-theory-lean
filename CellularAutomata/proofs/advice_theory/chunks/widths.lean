import CellularAutomata.proofs.advice_theory.chunks.header
import CellularAutomata.proofs.advice_theory.chunks.sampled
import CellularAutomata.proofs.advice_theory.chunks.subseries
import CellularAutomata.proofs.uniform_local.packing.stride

/-!
# Space and time for the shared fan

Space is summed over the entire ledger, but the receiver and matching
times are maxima. Above a fixed cutoff even a unit-stride epoch pays
for the complete motor run.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Rectangle Station.Cursor

variable {β X : Type} [Alphabet β] {T : Reader (Label β) β} {D a : ℕ}
    {J : ℕ → List X} {r : X → Rectangle}

def lowBits (r : X → Rectangle) (x : X) := (r x).k-(r x).G

abbrev groups (J : ℕ → List X) (r : X → Rectangle) := rows J (branches (lowBits r))

structure Sheet (J : ℕ → List X) (r : X → Rectangle) (T : Reader (Label β) β)
    (D a : ℕ) : Prop where
  ready : ∀ x, (r x).Ready T D ((r x).n-(r x).G) (epoch (r x).L)
  large : ∀ x, ∃ l, 6 ≤ l ∧ (r x).G = 2*l ∧ (r x).L = 2^l
  d : Meter J fun x => (r x).d
  k : Meter J fun x => (r x).k
  G : Meter J fun x => (r x).G
  L : Meter J fun x => (r x).L
  offset : Meter J fun x => (r x).stop-((r x).n-(r x).d)
  space : Fits J fun x => (r x).layout a
  dates : ∀ b x, x ∈ J b → (r x).n ≤ 4*b

namespace Sheet

private theorem room (l : ℕ) (big : 6 ≤ l) : 5*l+16 ≤ 2^l := by
  induction l, big using Nat.le_induction with
  | base => decide
  | succ l _ ih => rw [pow_succ]; omega

private theorem epoch_bound {l : ℕ} (big : 6 ≤ l) :
    65536*((2^l)^3)^2 < epoch (2^l) := by
  have small : 2^(5*l+16) ≤ 2^(2^l) := Nat.pow_le_pow_right (by decide) (room l big)
  rw [epoch]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (4*2^l) small)
  have eq : 65536*((2^l)^3)^2 = 2^l * 2^(5*l+16) := by
    rw [← pow_add,← pow_mul,← pow_mul,show 65536 = 2^16 by decide,← pow_add]
    congr 1; omega
  rw [eq,Nat.mul_assoc]
  exact lt_mul_of_one_lt_left (by positivity) (by decide)

variable (h : Sheet J r T D a)

include h

theorem valid (x : X) : (r x).Valid := (h.ready x).valid

theorem power (x : X) : 2^(r x).clocks = epoch (r x).L := by
  obtain ⟨_,_,_,p⟩ := h.large x
  exact clocks_eq _ p

theorem enough (x : X) : work (r x).G (r x).L < epoch (r x).L := by
  obtain ⟨l,hl,g,p⟩ := h.large x
  have size := Extract.span_bound (h.valid x) g p
  have more : 0 < (2^l)^3 := by positivity
  rw [work]
  refine (Nat.mul_le_mul (show 2*span (r x).G (r x).L+1 ≤ 289*(2^l)^3 by omega) size).trans_lt ?_
  rw [p]
  refine lt_of_le_of_lt ?_ (epoch_bound hl)
  rw [mul_mul_mul_comm,sq]
  exact Nat.mul_le_mul_right _ (by decide)

theorem epoch_le (x : X) : epoch (r x).L ≤ (r x).n :=
  (Nat.le_mul_of_pos_left _ (show 0 < scale D by unfold scale;omega)).trans
    ((h.ready x).room.trans (Nat.sub_le ..))

theorem matching (b : ℕ) (i : X × Word Bool) (hi : i ∈ groups J r b) :
    (2^(r i.1).G*(r i.1).L)^2 ≤ 4*(b+1) := by
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hi
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨l,hl,g,p⟩ := h.large x
  have eq : 2^(r x).G*(r x).L = (2^l)^3 := by rw [g,two_mul,pow_add,p]; ring
  have le := h.epoch_le x
  rw [p] at le
  have := h.dates b x hx
  have := epoch_bound hl
  dsimp only
  rw [eq]
  omega

theorem deadline (x : X) (j b : ℕ) (le : (r x).n ≤ 4*b) :
    Refresh.date (epoch (r x).L) (Terminal.meshTime D j (r x)) < (4*(j+2)+1)*(b+1) := by
  let m := Terminal.meshTime D j (r x)
  have small : m ≤ j*(4*b) := Nat.mul_le_mul_left _
    ((Nat.div_le_self ..).trans ((Nat.sub_le ..).trans le))
  have enough := (h.epoch_le x).trans le
  change (m/epoch (r x).L+2)*epoch (r x).L < _
  rw [Nat.add_mul,show (4*(j+2)+1)*(b+1) = j*(4*b)+9*b+4*j+9 by ring]
  have := Nat.div_mul_le_self m (epoch (r x).L)
  omega

theorem header : Frames J fun x => ((r x).header (β := β)).drop ((r x).n-(r x).d) :=
  Frames.header h.valid h.d h.k h.L h.G h.offset

theorem bits : Meter J (lowBits r) := h.k.sub h.G

theorem addresses : Meter J fun x => 2^(r x).k :=
  h.k.pow h.d fun x => (dimensions (h.valid x)).2.2.trans (Nat.le_succ _)

theorem count : Meter J fun x => 2^lowBits r x :=
  h.bits.pow h.addresses fun _ =>
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans (Nat.le_succ _)

theorem fan : Fits J fun x => Fan.sites a (lowBits r x) :=
  h.space.mono fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem stations : Fits (groups J r) fun i =>
    2^(r i.1).G*((r i.1).G*(r i.1).G+(r i.1).L) := by
  apply Fits.onBranches (d := fun x => 2^(r x).G*((r x).G*(r x).G+(r x).L))
  refine h.space.mono fun x => le_trans ?_ (Nat.le_add_left ..)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem slots : Fits (groups J r) fun i => 2^(r i.1).G*(r i.1).L :=
  h.stations.mono fun _ => Nat.mul_le_mul_left _ (Nat.le_add_left ..)

theorem groupL : Meter (groups J r) fun i => (r i.1).L := by
  refine h.L.onBranches h.count (h.space.mono fun x => le_trans ?_ (Nat.le_add_left ..))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity)))

theorem groupG : Meter (groups J r) fun i => (r i.1).G := by
  refine h.G.onBranches h.count (h.space.mono fun x => le_trans ?_ (Nat.le_add_left ..))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((h.valid x).group.2.trans
    ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity))))

theorem groupPower : Meter (groups J r) fun i => 2^(r i.1).G := by
  refine Meter.onBranches (d := fun x => 2^(r x).G) ?_ h.count ?_
  · exact h.G.pow h.addresses fun x =>
      (Nat.pow_le_pow_right (by decide) (h.valid x).group.1).trans (Nat.le_succ _)
  exact h.addresses.fits.mono fun x => by
    rw [← pow_add,lowBits,Nat.sub_add_cancel (h.valid x).group.1]

end Sheet
end CellularAutomata.Advice.Unary
