import CellularAutomata.defs
import Mathlib.Data.Fintype.Sum

/-!
# Returning an earlier answer

Every pulse launches a slow mirror and a fast message. The message from
`t` catches the preceding mirror from `r` at distance `t-r`, not its own
mirror. If two echoes coincide, a new reflection takes precedence.
-/

namespace CellularAutomata.UniformLocal.Unlifted

structure Consecutive (mark : ℕ → Prop) (r t : ℕ) : Prop where
  left : mark r
  right : mark t
  lt : r < t
  gap : ∀ j, r < j → j < t → ¬mark j

def Due (mark : ℕ → Prop) (n r t : ℕ) :=
  Consecutive mark r t ∧ t + 2*(t-r) = n

structure Box (X : Type) where
  mirror : Bool
  wait : Bool
  out : Option X
  back : Option X
  deriving DecidableEq, Inhabited, Fintype

namespace Box

variable {X : Type}

def empty : Box X := ⟨false,false,none,none⟩

def send (x : Option X) (c r : Box X) : Box X := ⟨x.isSome,c.mirror,x,r.back⟩

def move (l c r : Box X) : Box X :=
  ⟨l.wait,c.mirror,if l.wait then none else l.out,
    (if l.wait then l.out else none).or r.back⟩

variable (x : ℕ → Option X)

def run : ℕ → ℕ → Box X
  | 0,_ => empty
  | t+1,0 => send (x (t+1)) (run t 0) (run t 1)
  | t+1,p+1 => move (run t p) (run t (p+1)) (run t (p+2))

def on (t : ℕ) := (x t).isSome = true

variable (start : x 0 = none)
include start

private theorem waves (t p : ℕ) :
    ((run x t p).mirror = true ↔ ∃ j, on x j ∧ j+2*p = t) ∧
    ((run x t p).wait = true ↔ ∃ j, on x j ∧ j+2*p+1 = t) := by
  have off : ¬on x 0 := by simp [on,start]
  induction t generalizing p with
  | zero =>
    constructor <;> refine ⟨by simp [run,empty],?_⟩ <;>
      rintro ⟨j,h,eq⟩ <;> exact (off ((show j = 0 by omega) ▸ h)).elim
  | succ t ih =>
    cases p with
    | zero =>
      simp only [run,send,Nat.mul_zero,Nat.add_zero,Nat.succ.injEq,exists_eq_right,on]
      exact ⟨trivial,by simpa [on] using (ih 0).1⟩
    | succ p =>
      rw [run]
      simp only [move,(ih p).2,(ih (p+1)).1]
      constructor <;> apply exists_congr <;> intro j <;> exact and_congr_right (fun _ => by omega)

private theorem outgoing (t p : ℕ) (a : X) :
    (run x t p).out = some a ↔ ∃ u, x u = some a ∧ u+p = t ∧
      ∀ j, on x j → j < u → j+p < u := by
  induction t generalizing p with
  | zero =>
    refine ⟨by simp [run,empty],?_⟩
    rintro ⟨u,h,eq,_⟩
    rw [show u = 0 by omega,start] at h
    contradiction
  | succ t ih =>
    cases p with
    | zero =>
      rw [run]
      exact ⟨fun h => ⟨_,h,rfl,fun _ _ lt => lt⟩,by rintro ⟨u,h,eq,_⟩;exact eq ▸ h⟩
    | succ p =>
      rw [run]
      simp only [move]
      split
      next h =>
        obtain ⟨j,hj,eq⟩ := (waves x start t p).2.mp h
        refine ⟨by simp,?_⟩
        rintro ⟨u,_,e,far⟩
        have := far j hj (by omega)
        omega
      next h =>
        rw [ih]
        constructor
        · rintro ⟨u,msg,eq,far⟩
          refine ⟨u,msg,by omega,fun j hj lt => ?_⟩
          have := far j hj lt
          by_contra bad
          exact h ((waves x start t p).2.mpr ⟨j,hj,by omega⟩)
        · rintro ⟨u,msg,eq,far⟩
          exact ⟨u,msg,by omega,fun j hj lt => by have := far j hj lt;omega⟩

private theorem collision (t p : ℕ) (a : X) :
    (if (run x t p).wait then (run x t p).out else none) = some a ↔
      ∃ r u, Consecutive (on x) r u ∧ x u = some a ∧ u-r = p+1 ∧ u+p = t := by
  have both (m : Bool) (b : Option X) :
      (if m then b else none) = some a ↔ m = true ∧ b = some a := by cases m <;> simp
  rw [both,(waves x start t p).2,outgoing x start]
  constructor
  · rintro ⟨⟨r,hr,eq⟩,u,msg,atU,far⟩
    have hot : on x u := by simp [on,msg]
    exact ⟨r,u,⟨hr,hot,by omega,fun j _ lt hj => by have := far j hj lt;omega⟩,
      msg,by omega,atU⟩
  · rintro ⟨r,u,pair,msg,dist,atU⟩
    have := pair.lt
    refine ⟨⟨r,pair.left,by omega⟩,u,msg,atU,fun j hj lt => ?_⟩
    have le := le_of_not_gt fun gt => pair.gap j gt lt hj
    omega

private def Target (n p : ℕ) (a : X) :=
  ∃ r u, Due (on x) n r u ∧ x u = some a ∧ p ≤ u-r

private theorem received (t p : ℕ) :
    match (run x t p).back with
    | some a => Target x (t+p) p a
    | none => ∀ a, ¬Target x (t+p) p a := by
  induction t generalizing p with
  | zero =>
    simp only [run,empty,Nat.zero_add]
    rintro a ⟨r,u,⟨pair,eq⟩,_,le⟩
    have := pair.lt
    omega
  | succ t ih =>
    have relay (p) (no : ∀ a r u, Due (on x) (t+1+p) r u → x u = some a → u-r ≠ p) :
        match (run x t (p+1)).back with
        | some a => Target x (t+1+p) p a
        | none => ∀ a, ¬Target x (t+1+p) p a := by
      have prev := ih (p+1)
      rw [show t+(p+1) = t+1+p by omega] at prev
      cases e : (run x t (p+1)).back <;> simp only [e] at prev
      · rintro a ⟨r,u,h,msg,le⟩
        exact prev a ⟨r,u,h,msg,lt_of_le_of_ne le (no a r u h msg).symm⟩
      · obtain ⟨r,u,h,msg,le⟩ := prev
        exact ⟨r,u,h,msg,by omega⟩
    cases p with
    | zero => exact relay 0 (by rintro a r u ⟨pair,_⟩ _;have := pair.lt;omega)
    | succ p =>
      rw [run]
      simp only [move]
      cases hit : (if (run x t p).wait then (run x t p).out else none) with
      | some a =>
        obtain ⟨r,u,pair,msg,dist,eq⟩ := (collision x start t p a).mp hit
        simp only [Option.some_or]
        exact ⟨r,u,⟨pair,by omega⟩,msg,by omega⟩
      | none =>
        apply relay (p+1)
        rintro a r u ⟨pair,eq⟩ msg dist
        have bad := (collision x start t p a).mpr ⟨r,u,pair,msg,dist,by omega⟩
        rw [hit] at bad
        contradiction

theorem delivery (n : ℕ) :
    match (run x n 0).back with
    | some a => ∃ r t, Due (on x) n r t ∧ x t = some a
    | none => ∀ r t, ¬Due (on x) n r t := by
  have h := received x start n 0
  cases e : (run x n 0).back with
  | some a => simpa only [e,Target,Nat.add_zero,Nat.zero_le,and_true] using h
  | none =>
    rw [e] at h
    intro r t due
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp due.1.right
    exact h a ⟨r,t,due,ha,Nat.zero_le _⟩

end Box
end CellularAutomata.UniformLocal.Unlifted
