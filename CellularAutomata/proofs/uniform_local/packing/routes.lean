import CellularAutomata.proofs.uniform_local.packing.occupancy
import CellularAutomata.proofs.uniform_local.pace.edges

/-!
# Paths through exact opaque terms

Keep the physical site and logical height at every time. Once the
height is small we may freeze the path: only the tall part is used.
Right paths keep the word. On left paths the recovered payload length
and height together determine the height at launch, even across copies.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open MovingCuts

variable {α β σ : Type} {D t H n m : ℕ}

structure Route (σ : Type) where
  site : ℕ → ℤ × σ
  level : ℕ → ℕ

structure MotionOK (r : Route σ) (D t : ℕ) : Prop where
  start : r.level 0 ≤ D
  speed : Walk (fun s => (r.site s).1) 0 t
  change : ∀ s < t, r.level s ≤ r.level (s+1) ∧ r.level (s+1) ≤ r.level s + D

theorem MotionOK.span {r : Route σ} (ok : MotionOK r D t) {a b : ℕ}
    (lo : a ≤ b) (hi : b ≤ t) :
    r.level a ≤ r.level b ∧ r.level b ≤ r.level a + D*(b-a) := by
  induction b, lo using Nat.le_induction with
  | base => simp
  | succ b le ih =>
    have := ih (by omega)
    have := ok.change b hi
    rw [Nat.succ_sub le,Nat.mul_succ]
    omega

variable (T : Table (Option α) (Option β)) (w : Word α)

def read (z : Place T.Slot) :=
  ((T.run w z.1 z.2.1).2 z.2.2).close

def Inside (z : Place T.Slot) := z.1 + z.2.1.natAbs < w.length

def trim (left : Bool) (y : Word β) (k : ℕ) :=
  if left then y.take (y.length-2*k) else y

structure Follows (r : Route T.Slot) (D t H : ℕ) (left : Bool) (y : Word β) : Prop where
  motion : MotionOK r D t
  top : r.level t = H
  exactAt : ∀ s ≤ t, D < r.level s →
    Inside T w (s,r.site s) ∧
    read T w (s,r.site s) = tip (r.level s) (trim left y (H-r.level s))

private theorem trim_twice (left : Bool) (y : Word β) {i j : ℕ} :
    trim left (trim left y i) j = trim left y (i+j) := by
  cases left
  · rfl
  simp only [trim,ite_true,List.take_take,List.length_take]
  congr 1
  omega

variable {T w} {y : Word β} {p : ℤ} {i : T.Slot}

theorem route [Alphabet α] [Alphabet β] (cost : Bounds T D)
    (hit : Holds T w t p i H y) (time : t+p.natAbs < w.length) (left : Bool) :
    ∃ r, Follows T w r D t H left y ∧ r.site t = (p,i) := by
  induction t generalizing p i H y with
  | zero =>
    have small := initial cost hit
    exact ⟨⟨fun _ => (p,i),fun _ => H⟩,⟨⟨small,by simp [Walk],by simp⟩,rfl,
      fun _ _ h => (small.not_gt h).elim⟩,rfl⟩
  | succ t ih =>
    by_cases tall : D < H
    case neg =>
      exact ⟨⟨fun _ => (p,i),fun _ => H⟩,⟨⟨le_of_not_gt tall,by simp [Walk],by simp⟩,
        rfl,fun _ _ h => (tall h).elim⟩,rfl⟩
    obtain ⟨j,k,le,prev,_⟩ := descend cost hit tall left
    have step := UnitRate.bounds j.1
    obtain ⟨r,good,endAt⟩ := ih (y := trim left y k) prev (by omega)
    let q : Route T.Slot :=
      ⟨fun s => if s ≤ t then r.site s else (p,i),
       fun s => if s ≤ t then r.level s else H⟩
    have old (s) (hs : s ≤ t) : q.site s = r.site s ∧ q.level s = r.level s := by
      simp [q,hs]
    have last : q.site (t+1) = (p,i) ∧ q.level (t+1) = H := by simp [q]
    refine ⟨q,⟨⟨by rw [(old 0 (Nat.zero_le _)).2]; exact good.motion.start,?_,?_⟩,
      last.2,?_⟩,last.1⟩
    · intro s _ hs
      dsimp only
      rw [(old s (Nat.le_of_lt_succ hs)).1]
      by_cases lt : s < t
      · rw [(old _ lt).1]
        exact good.motion.speed s (Nat.zero_le _) lt
      have eq : s = t := by omega
      rw [eq,last.1,endAt]
      dsimp
      omega
    · intro s hs
      rw [(old s (Nat.le_of_lt_succ hs)).2]
      by_cases lt : s < t
      · rw [(old _ lt).2]
        exact good.motion.change s lt
      have eq : s = t := by omega
      rw [eq,last.2,good.top]
      omega
    intro s hs
    by_cases le' : s ≤ t
    · rw [(old _ le').1,(old _ le').2]
      intro high
      obtain ⟨inside,eq⟩ := good.exactAt s le' high
      have := (good.motion.span le' le_rfl).1
      rw [good.top] at this
      rw [trim_twice,show k+(H-k-r.level s) = H-r.level s by omega] at eq
      exact ⟨inside,eq⟩
    have eq : s = t+1 := by omega
    rw [eq,last.1,last.2,Nat.sub_self,show trim left y 0 = y by simp [trim]]
    exact fun _ => ⟨time,hit⟩

/-- The payload determines the missing length, and the height of the
same term recovers the launch height. -/
structure From (T : Table (Option α) (Option β)) (w : Word α)
    (y : Word β) (H d : ℕ) (z : Place T.Slot) : Prop where
  inside : Inside T w z
  part : (read T w z).payload <+: y
  missing : y.length ≤ (read T w z).payload.length + d
  level : 2*H + (read T w z).payload.length = 2*(read T w z).height + y.length
  term : read T w z = tip (read T w z).height (read T w z).payload

theorem left_path [Alphabet α] [Alphabet β] (cost : Bounds T D)
    (hit : Holds T w t p i H y) (time : t+p.natAbs < w.length)
    (tall : D+D*m < H) (full : y.length ≤ 2*H+1) (long : 2*(D*m) ≤ y.length) :
    ∃ z : ℕ → ℤ × T.Slot, z t = (p,i) ∧
      Walk (fun s => (z s).1) (t-m) t ∧
      ∀ s ∈ short m t, From T w y H (2*D*(t-s)) (s,z s) := by
  obtain ⟨r,f,eq⟩ := route cost hit time true
  refine ⟨r.site,eq,fun s _ => f.motion.speed s (Nat.zero_le _),?_⟩
  intro s hs
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hs
  have := Nat.mul_le_mul_left D (show t-s ≤ m by omega)
  have bound := f.motion.span hi le_rfl
  rw [f.top] at bound
  obtain ⟨inside,readAt⟩ := f.exactAt s hi (by omega)
  let u := y.take (y.length-2*(H-r.level s))
  have len : u.length = y.length-2*(H-r.level s) := by simp [u]
  have pay : (read T w (s,r.site s)).payload = u := by
    rw [readAt]
    exact tip_payload _ u (by omega)
  have lev : (read T w (s,r.site s)).height = r.level s := by rw [readAt,tip_height]
  refine ⟨inside,pay.symm ▸ List.take_prefix _ _,?_,?_,?_⟩
  · rw [pay,Nat.mul_assoc]
    omega
  · rw [lev,pay]
    omega
  rw [lev,pay]
  exact readAt

end CellularAutomata.UniformLocal.Pace.Packing
