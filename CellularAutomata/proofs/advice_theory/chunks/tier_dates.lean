import CellularAutomata.proofs.advice_theory.chunks.tier_clock

/-!
# Reading the two dates for a cap

Follow a finite name backwards through copy instructions. A write
marks its own tick; if there is no write the date is zero. Applied to
the first and the requested witnesses of the old tier, this gives
exactly the two tracks for `compare_test`.
-/

namespace CellularAutomata.Advice.Tiers

open FiniteStateTransducer MenuTests

namespace Dates

variable {I : Type} [Alphabet I]

abbrev Move (I : Type) := I → Option I

def bit (atDate : Bool) (d k : ℕ) :=
  if atDate then decide (d = k) else decide (d < k)

private def scan (atDate : Bool) (target : I) : FiniteStateTransducer (Move I) Bool where
  Q := Option I × Bool
  q0 := (some target,false)
  δ s f := (s.1.bind f,s.1.isSome && (s.1.bind f).isNone)
  f s := if atDate then s.2 else s.1.isSome

variable {d : ℕ → I → ℕ} {f : ℕ → Move I}
    (init : ∀ i, d 0 i = 0)
    (step : ∀ t i, d (t+1) i = ((f (t+1) i).map (d t)).getD (t+1))

omit [Alphabet I] in
include init step in
private theorem bound (t : ℕ) (i : I) : d t i ≤ t := by
  induction t generalizing i with
  | zero => exact (init i).le
  | succ t ih =>
    rw [step]
    cases f (t+1) i with
    | none => exact le_rfl
    | some j => exact (ih j).trans (Nat.le_succ _)

include init step in
theorem tape (input : Seen f) (atDate : Bool) (target : I) :
    ∃ M : Advice Unit Bool, Nonempty M.rt_closed ∧
      ∀ w : Word Unit, ∀ k, ∀ hk : k < (M w).length,
        (M w)[k] = bit atDate (d w.length target) (k+1) := by
  obtain ⟨C,ok⟩ := input.trace
  let R := scan atDate target
  let A : TwoStageAdvice Unit Bool := ⟨_,C,R⟩
  refine ⟨A.advice,⟨two_stage_is_rt_closed A⟩,fun w k => ?_⟩
  have nil (u : Word (Move I)) (b : Bool) :
      R.scanr_q (none,b) u = List.replicate u.length false := by
    induction u using List.reverseRecOn generalizing b with
    | nil => rfl
    | append_singleton u a ih =>
      rw [scanr_q_append]
      change R.scanr_q (none,false) u ++ [if atDate then false else false] = _
      simp [ih,List.replicate_add]
  have next (u : Word (Move I)) (x : Move I) (i : I) (b : Bool) :
      R.scanr_q (some i,b) (u ++ [x]) =
        R.scanr_q (x i,(x i).isNone) u ++ [if atDate then (x i).isNone else (x i).isSome] := by
    rw [scanr_q_append]; rfl
  have read (t : ℕ) (i : I) (b : Bool) (p : ℕ)
      (hp : p < (R.scanr_q (some i,b) (ticks f t)).length) :
      (R.scanr_q (some i,b) (ticks f t))[p] = bit atDate (d t i) (p+1) := by
    induction t generalizing i b p with
    | zero => simp at hp
    | succ t ih =>
      simp only [scanr_q_len,ticks_length] at hp
      simp only [ticks,next,step]
      by_cases earlier : p < t
      · rw [List.getElem_append_left (by simpa)]
        cases h : f (t+1) i with
        | none => simp [nil,bit,earlier.ne',show ¬t+1 < p+1 by omega]
        | some j => exact ih j _ p (by simpa)
      have eq : p = t := by omega
      subst p
      rw [List.getElem_append_right (by simp)]
      simp only [scanr_q_len,ticks_length,Nat.sub_self,List.getElem_cons_zero]
      cases h : f (t+1) i with
      | none => cases atDate <;> simp [bit]
      | some j =>
        have lt := Nat.lt_succ_of_le (bound init step t j)
        cases atDate <;> simp [bit,lt,lt.ne]
  change ∀ hk : k < (R.scanr_q (some target,false) (C.trace_rt w)).length,
    (R.scanr_q (some target,false) (C.trace_rt w))[k] = _
  rw [ok]
  exact read w.length target false k

end Dates

variable {β : Type}

section
variable [DecidableEq β] (y : ℕ → Word β) (c j : ℕ)

theorem first_date (t j : ℕ) (pos : 0 < j) :
    (ledger y c t j).time 1 = (ledger y c t j).base := by
  induction t generalizing j with
  | zero => simp [ledger,pos.ne']
  | succ t ih =>
    rw [ledger,update,ite_eq_right pos.ne']
    split
    · dsimp only
      split
      next h => subst j; simp [zero]
      exact ih _ (by omega)
    exact ih j pos

def dateMove (r : ℕ) (v : Clock.Bits j) : Dates.Move (Option (Ix j))
  | none => some (some (Clock.last j))
  | some i =>
    if i.val = 0 then some (some i)
    else if v i then if r = i.val then none else some (some (Clock.prev j i))
    else some (some i)

private def witness (r t : ℕ) : Option (Ix j) → ℕ
  | none => (before y c t j).time r
  | some i => (ledger y c t i.val).time r

private theorem witness_step (r t : ℕ) (k : Option (Ix j)) :
    witness y c j r (t+1) k =
      ((dateMove j r (flags y c j (t+1)) k).map (witness y c j r t)).getD (t+1) := by
  obtain _|i := k
  · rfl
  by_cases h : i.val = 0
  · have old (s) : (ledger y c s 0).time r = 0 := by cases s <;> rfl
    simp [dateMove,h,witness,old]
  simp only [dateMove,ite_eq_right h,flags,lamp,Fresh,Nat.zero_lt_succ,true_and,before,
    Nat.add_sub_cancel,decide_eq_true_eq,witness,ledger,update]
  split_ifs <;> simp_all only [witness,Clock.prev,Option.map_some,Option.map_none,
    Option.getD_some,Option.getD_none,ite_true,ite_false]

def track (v : ℕ → Clock.Bits j) (r : ℕ) : ℕ → Option (Ix j) → ℕ
  | 0,_ => 0
  | t+1,k => ((dateMove j r (v (t+1)) k).map (track v r t)).getD (t+1)

theorem track_eq (r t : ℕ) (i : Ix j) :
    track j (flags y c j) r t (some i) = (ledger y c t i.val).time r := by
  suffices track j (flags y c j) r t = witness y c j r t from congrFun this (some i)
  induction t with
  | zero => funext k; cases k <;> rfl
  | succ t ih => funext k; rw [track,ih,← witness_step]

theorem date_tape (ready : Seen (flags y c j)) (r : ℕ) (atDate : Bool) :
    ∃ M : Advice Unit Bool, Nonempty M.rt_closed ∧
      ∀ w : Word Unit, ∀ k, ∀ hk : k < (M w).length,
        (M w)[k] = Dates.bit atDate ((before y c w.length j).time r) (k+1) := by
  apply Dates.tape (d := witness y c j r) (f := fun n => dateMove j r (flags y c j n))
    _ (witness_step y c j r) (ready.map (dateMove j r)) atDate none
  rintro (_|i) <;> rfl

end

variable (c j : ℕ)

private theorem marked {A : Advice Unit β} {z : Word Mark} {a i : ℕ}
    (lo : a ≤ i) (hi : i ≤ z.length)
    (track : ∀ k, ∀ h : k < z.length, z[k] = (decide (a < k+1),decide (i = k+1))) :
    (Compare A c z ∨ ¬∃ x ∈ z, x.2 = true) ↔
      (A (List.replicate i ())).take (cap c a i) <+: A (List.replicate z.length ()) := by
  have last (q : Word Mark) (pre : q <+: z) :
      q.getLast?.map Prod.snd = some true ↔ 0 < i ∧ q.length = i := by
    by_cases h : q.length = 0
    · simp [List.eq_nil_of_length_eq_zero h]; omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),
      pre.getElem,track]
    simp; omega
  have count : ((z.take i).countP Prod.fst) = i-a := by
    have head : ((z.take i).take a).countP Prod.fst = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take,List.getElem_take,track]
      simp only [List.length_take] at hk
      simp; omega
    have rest : ((z.take i).drop a).countP Prod.fst = ((z.take i).drop a).length := by
      rw [List.countP_eq_length]
      intro x hx
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop,List.getElem_take,track]
      simp
    conv => lhs; arg 2; rw [← List.take_append_drop a (z.take i)]
    rw [List.countP_append,head,rest,List.length_drop,List.length_take,min_eq_left hi,zero_add]
  by_cases h : i = 0
  · subst i
    have missing : ¬∃ x ∈ z, x.2 = true := by
      rintro ⟨x,hx,yes⟩
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hx
      simp [track k hk] at yes
    simp [missing,cap,show a = 0 by omega]
  have found : ∃ x ∈ z, x.2 = true := by
    exact ⟨z[i-1]'(by omega),List.getElem_mem _,by rw [track]; simp; omega⟩
  rw [or_iff_left (not_not.mpr found),← at_witness c lo (z.take i) (List.length_take_of_le hi) count]
  constructor
  · rintro ⟨q,pre,t,ok⟩
    have e := ((last q pre).mp t).2
    rwa [← e,← List.prefix_iff_eq_take.mp pre]
  intro ok
  exact ⟨z.take i,List.take_prefix ..,(last _ (List.take_prefix ..)).mpr
    ⟨by omega,List.length_take_of_le hi⟩,ok⟩

abbrev answers (A : Advice Unit β) (n : ℕ) := A (List.replicate n ())

theorem comparison [Alphabet β] {A : Advice Unit β} (cl : A.rt_closed)
    (ready : Seen (flags (answers A) c j)) (r : ℕ) (lo : 1 ≤ r) (hi : r ≤ j) :
    Light fun n => held (answers A) c (before (answers A) c n j) r <+: answers A n := by
  obtain ⟨M,⟨l⟩,left⟩ := date_tape _ _ _ ready 1 false
  obtain ⟨N,⟨u⟩,right⟩ := date_tape _ _ _ ready r true
  have test := (compare_test cl c).disj (Test.marked Prod.snd).neg
  refine (test.read (M.rt_closed_zip N l u)).congr fun w => ?_
  have h := (consistent (answers A) c (w.length-1) j).dates r lo hi
  have same : ((M.zip N) w).length = w.length := advice_len ..
  refine (marked (A := A) c h.1 (h.2.trans (by omega)) ?_).trans ?_
  · intro k hk
    change (M w ⨂ N w)[k]'hk = _
    simp only [List.zip_eq_zipWith,List.getElem_zipWith,left,right,Dates.bit,before,
      first_date _ _ _ j (by omega),Bool.false_eq_true,ite_false,ite_true]
  rw [same]; rfl

end CellularAutomata.Advice.Tiers
