import CellularAutomata.proofs.uniform_local.packing.shuttle

/-!
# Sending the old page to all records

On the way left take the rightmost unsent symbol. On the way right
carry it unchanged and run a transducer on the destination track.
Both tracks may have gaps. An empty return trip stops the machine;
it does not get a counter or a bound as input.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

structure Broadcast (A X S : Type) where
  start : A → S
  write : A → S → X → S × X

namespace Broadcast

open Shuttle

variable {A X S : Type} (B : Broadcast A X S)

abbrev Cell (A X : Type) := Option A × Option X

private def pull (a : Option A) (c : Cell A X) : Option A × Cell A X :=
  if a.isSome then (a,c) else (c.1,none,c.2)

private def push (s : A × S) (c : Cell A X) : (A × S) × Cell A X :=
  match c.2 with
  | none => (s,c)
  | some x =>
    let d := B.write s.1 s.2 x
    ((s.1,d.1),c.1,some d.2)

def motor : Shuttle (Cell A X) (Option A) (A × S) where
  left := pull
  right := B.push
  atLeft a := a.map fun v => (v,B.start v)
  atRight _ := some none

def send (a : A) (w : Word X) := (sweep (B.write a) (B.start a) w).2

private theorem take_one (a : Option A) (w : Word (Cell A X)) :
    let d := sweep pull a w
    a.toList ++ w.filterMap Prod.fst = d.1.toList ++ d.2.filterMap Prod.fst ∧
    (d.1 = none → d.2.filterMap Prod.fst = []) ∧
    d.2.filterMap Prod.snd = w.filterMap Prod.snd := by
  induction w generalizing a with
  | nil => simp [sweep]
  | cons c w ih =>
    have full (x : A) (v : Word (Cell A X)) : sweep pull (some x) v = (some x,v) := by
      induction v <;> simp_all only [sweep,pull,Option.isSome_some,ite_true]
    cases a with
    | some x => simp [full]
    | none =>
      obtain ⟨b,y⟩ := c
      specialize ih b
      cases b <;> cases y <;> simp_all [sweep,pull] <;> exact ih.2.1

private theorem give_one (a : A) (q : S) (w : Word (Cell A X)) :
    let v := (sweep B.push (a,q) w).2
    v.filterMap Prod.fst = w.filterMap Prod.fst ∧
    v.filterMap Prod.snd = (sweep (B.write a) q (w.filterMap Prod.snd)).2 := by
  induction w generalizing q with
  | nil => simp [sweep]
  | cons c w ih =>
    obtain ⟨b,_|x⟩ := c
    · cases b <;> simpa [sweep,push] using ih q
    cases b <;> simp [sweep,push,(ih (B.write a q x).1).1,(ih (B.write a q x).1).2]

def ticks (n k : ℕ) := (2*k+1)*n

def active (c : Cell A X) := c.2.isSome

theorem positions {w v : Word (Cell A X)} {k : ℕ}
    (done : B.motor.tick^[k] (west (some none) w) = quiet v) :
    v.map active = w.map active := by
  have keep := B.motor.preserved active
    (by intro s c; simp only [motor,pull]; split <;> rfl)
    (by rintro s ⟨b,_|x⟩ <;> rfl) (west (some none) w) k
  rw [done] at keep
  cases w using List.reverseRecOn <;> simpa [west,quiet,Function.comp_def] using keep

theorem run (w : Word (Cell A X)) :
    ∃ v : Word (Cell A X),
      B.motor.tick^[ticks w.length (w.filterMap Prod.fst).length] (west (some none) w) =
        quiet v ∧
      v.length = w.length ∧ v.filterMap Prod.fst = [] ∧
      v.filterMap Prod.snd = (w.filterMap Prod.fst).foldr B.send (w.filterMap Prod.snd) := by
  induction sizeEq : (w.filterMap Prod.fst).length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    by_cases empty : w = []
    · subst w
      exact ⟨[],by simp [ticks,west,quiet]⟩
    let d := sweep pull none w.reverse
    let u := d.2.reverse
    have len : u.length = w.length := by simp [u,d]
    have live : u ≠ [] := by
      intro eq
      apply empty
      exact List.eq_nil_of_length_eq_zero (len.symm.trans (by rw [eq];rfl))
    obtain ⟨first,stop,same⟩ := take_one none w.reverse
    have input : w.filterMap Prod.fst = u.filterMap Prod.fst ++ d.1.toList := by
      have rev : ∀ x : Option A, x.toList.reverse = x.toList := by rintro (_|x) <;> rfl
      simpa [u,d,rev] using congrArg List.reverse first
    have output : u.filterMap Prod.snd = w.filterMap Prod.snd := by
      simpa [u,d] using congrArg List.reverse same
    have step : B.motor.tick^[w.length] (west (some none) w) =
        east (B.motor.atLeft d.1) u := B.motor.left_run _ _ empty
    cases h : d.1 with
    | none =>
      have nil : u.filterMap Prod.fst = [] := by
        rw [List.filterMap_reverse,stop h]; rfl
      rw [h,nil] at input
      simp only [Option.toList_none,List.append_nil] at input
      refine ⟨u,?_,len,nil,by rw [input];exact output⟩
      rw [input,List.length_nil] at sizeEq
      rw [← sizeEq,show ticks w.length 0 = w.length by simp [ticks],step,h]
      cases u <;> rfl
    | some a =>
      let v := (sweep B.push (a,B.start a) u).2
      have back : B.motor.tick^[u.length] (east (B.motor.atLeft d.1) u) =
          west (some none) v := by
        rw [h]
        exact B.motor.right_run u (a,B.start a) live
      obtain ⟨keep,data⟩ := B.give_one a (B.start a) u
      change v.filterMap Prod.fst = _ at keep
      change v.filterMap Prod.snd = B.send a _ at data
      rw [h,← keep,Option.toList_some] at input
      have count : k = (v.filterMap Prod.fst).length+1 := by rw [← sizeEq,input]; simp
      have size : v.length = w.length := by simp [v,len]
      obtain ⟨z,finish,length,off,correct⟩ := ih (v.filterMap Prod.fst).length
        (by rw [count]; exact Nat.lt_succ_self _) v rfl
      refine ⟨z,?_,length.trans size,off,?_⟩
      · rw [count,show ∀ j, ticks w.length (j+1) =
          ticks v.length j + (u.length+w.length) by
            intro j; rw [size,len,ticks,ticks,Nat.mul_succ]
            ring,Function.iterate_add_apply,Function.iterate_add_apply,step,back,finish]
      rw [correct,data,output,input,List.foldr_append]
      rfl

theorem budget (w : Word (Cell A X)) :
    ticks w.length (w.filterMap Prod.fst).length ≤ (2*w.length+1)*w.length :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (Nat.mul_le_mul_left 2 (List.length_filterMap_le _ _)))

end Broadcast
end CellularAutomata.UniformLocal.Pace.Packing
