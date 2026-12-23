import CellularAutomata.proofs.advice_theory.chunks.cap_tests
import CellularAutomata.proofs.advice_theory.chunks.narrow
import CellularAutomata.proofs.advice_theory.chunks.replay.relay

/-!
# Deciding a tier installation at the endpoint

The incoming trace gives lower installations and the current attempt,
not the current installation. Store all positive parts
`cap c baseᵢ t - baseⱼ`, with an extra date zero equal to the current
time. Redirecting the two indices suffices for simultaneous copies.
The only shifts are one step up and `c` steps down.
-/

namespace CellularAutomata.Advice.Tiers

open Chunks Chunks.Replay MenuTests Indexed

variable {X Y β : Type}

def Seen (v : ℕ → X) := Letter fun w : Word Unit => v w.length
def Light (P : ℕ → Prop) := Test fun w : Word Unit => P w.length

def ticks (v : ℕ → X) : ℕ → Word X
  | 0 => []
  | t+1 => ticks v t ++ [v (t+1)]

@[simp] theorem ticks_length (v : ℕ → X) (t : ℕ) : (ticks v t).length = t := by
  induction t <;> simp_all [ticks]

theorem Seen.trace [Alphabet X] {v : ℕ → X} (h : Seen v) :
    ∃ C : CArtTransducer Unit X, ∀ w, C.trace_rt w = ticks v w.length := by
  obtain ⟨C,ok⟩ := trace_of_tests _ h
  refine ⟨C,fun w => ?_⟩
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have e := ok (w ++ [a])
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at e
    rw [C.trace_rt_snoc,ih,e,List.length_append,List.length_singleton,ticks]

theorem Seen.read [Alphabet X] {v : ℕ → X} (h : Seen v) {P : Word X → Prop} (t : Test P) :
    Light fun n => P (ticks v n) := by
  obtain ⟨C,ok⟩ := h.trace
  exact (t.read (cart_is_rt_closed C)).congr fun w => by
    change P (C.trace_rt w) ↔ P (ticks v w.length)
    rw [ok]

theorem Seen.map [Fintype X] {v : ℕ → X} (h : Seen v) (f : X → Y) :
    Seen fun n => f (v n) := Letter.map h f

theorem Seen.pair {v : ℕ → X} {u : ℕ → Y} (h : Seen v) (k : Seen u) :
    Seen fun n => (v n,u n) := Letter.pair h k

theorem Seen.pi [Fintype X] {v : ℕ → X → Y} (h : ∀ i, Seen fun n => v n i) :
    Seen v := Letter.pi h

noncomputable section
open Classical

def lamp (P : ℕ → Prop) (n : ℕ) := decide (P n)

theorem Light.seen {P : ℕ → Prop} (h : Light P) : Seen (lamp P) := Letter.bit h

variable [DecidableEq β] (y : ℕ → Word β) (c j : ℕ)

abbrev Ix (j : ℕ) := Fin (j+1)

def flags (n : ℕ) (i : Ix j) := lamp (fun t => Fresh y c t i.val) n

namespace Clock

abbrev Bits (j : ℕ) := Ix j → Bool
abbrev Input (j : ℕ) := Bits j × Bool
abbrev Matrix (j : ℕ) := Ix j → Ix j → ℕ
abbrev Layer (j c : ℕ) := Ix j → Ix j → Fin (c+1) → Bool

def prev (i : Ix j) : Ix j := ⟨i.val-1,by omega⟩

def fromDate (f : Bits j) (i : Ix j) : Option (Ix j) :=
  if i.val = 0 then none
  else if f i then if i.val = 1 then none else some (prev j i)
  else some i

def change (m : Matrix j) (f : Bits j) : Matrix j := fun i k =>
  match fromDate j f k,fromDate j f i with
  | none,_ => 0
  | some b,none => m 0 b + 1
  | some b,some a => m a b - c

def last : Ix j := ⟨j,Nat.lt_succ_self _⟩

def choose (x : Input j) (ok : Bool) : Bits j := fun i =>
  if i.val = j then x.2 && (decide (j = 1) || ok) else x.1 i

def act (s : Matrix j × Bool) (x : Input j) :=
  let f := choose j x (decide (c < s.1 (prev j (last j)) (last j)))
  (change c j s.1 f,f (last j))

def state (w : Word (Input j)) := w.foldl (act c j) (fun _ _ => 0,false)

def plane (m : Matrix j) (p : ℕ) : Layer j c := fun i k r =>
  decide ((c+1)*p+r.val < m i k)

def shift (f : Bits j) (l : Option (Layer j c)) (u v : Layer j c) : Layer j c :=
  fun i k r =>
    match fromDate j f k,fromDate j f i with
    | none,_ => false
    | some b,none =>
      if r.val = 0 then (l.map fun a => a 0 b (Fin.last c)).getD true
      else u 0 b ⟨r.val-1,by omega⟩
    | some b,some a =>
      if r.val = 0 then u a b (Fin.last c) else v a b ⟨r.val-1,by omega⟩

private theorem shift_eq (m : Matrix j) (p : ℕ) (f : Bits j) :
    plane c j (change c j m f) p = shift c j f
      (if p = 0 then none else some (plane c j m (p-1))) (plane c j m p) (plane c j m (p+1)) := by
  funext i k r
  apply Bool.eq_iff_iff.mpr
  simp only [plane,change,shift,decide_eq_true_eq]
  cases fromDate j f k <;> cases fromDate j f i <;> simp only
  · simp
  · simp
  all_goals
    cases p <;> by_cases h : r.val = 0 <;>
      simp only [h,plane,Nat.mul_zero,Nat.mul_succ,Nat.add_sub_cancel,Nat.succ_ne_zero,
        ite_false,ite_true,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
        Fin.val_last,decide_eq_true_eq] <;> first | omega | simp_all

def row (w : Word (Input j)) (p : ℕ) :=
  let s := state c j w
  (plane c j s.1 p,s.2)

def line : Relay (Input j) (Layer j c × Bool) where
  seed := (fun _ _ _ => false,false)
  step x root l u v :=
    let f := choose j x (root.1 (prev j (last j)) (last j) (Fin.last c))
    (shift c j f (l.map Prod.fst) u.1 v.1,f (last j))

private theorem runs : (line c j).Runs (row c j) := by
  have next (w : Word (Input j)) (x p) :
      row c j (w ++ [x]) p = (line c j).step x (row c j w 0)
        (if p = 0 then none else some (row c j w (p-1))) (row c j w p) (row c j w (p+1)) := by
    simp only [row,state,List.foldl_append,List.foldl_cons,List.foldl_nil,act,shift_eq,line]
    cases p <;> simp [plane]
  exact ⟨fun p => by simp [row,state,line]; rfl,
    fun w x => next w x 0,fun w x p => by simpa using next w x (p+1)⟩

def date (t : ℕ) (i : Ix j) :=
  if i.val = 0 then t else (ledger y c t i.val).base

def gain (t : ℕ) : Matrix j := fun i k => cap c (date y c j t i) t - date y c j t k

def feed (n : ℕ) : Input j :=
  (fun i => if i.val < j then flags y c j n i else false,lamp (fun n => Attempt y c n j) n)

theorem le (t : ℕ) (i : Ix j) : date y c j t i ≤ t := by
  unfold date
  split
  · exact le_rfl
  exact base_le y c t (by omega)

private theorem redirected (t : ℕ) (i : Ix j) :
    date y c j (t+1) i =
      ((fromDate j (flags y c j (t+1)) i).map (date y c j t)).getD (t+1) := by
  simp only [fromDate,date,flags,lamp,Fresh,before,Nat.add_sub_cancel,decide_eq_true_eq,ledger,update]
  split
  · rfl
  next nz =>
    by_cases inst : Install y c (ledger y c t) (t+1) i.val
    · simp only [Nat.zero_lt_succ,true_and,ite_eq_left inst]
      by_cases one : i.val = 1
      · simp [one,zero]
      simp [one,prev,date,show i.val-1 ≠ 0 by omega]
    simp [inst,date,nz]

private theorem gain_step (t : ℕ) :
    gain y c j (t+1) = change c j (gain y c j t) (flags y c j (t+1)) := by
  funext i k
  rw [gain,change,redirected,redirected]
  cases h : fromDate j (flags y c j (t+1)) k <;>
    cases g : fromDate j (flags y c j (t+1)) i <;>
      simp only [Option.map_some,Option.map_none,Option.getD_none,Option.getD_some,gain,cap]
  · omega
  · next a => have := le y c j t a; omega
  · next b =>
      have := le y c j t b
      rw [show date y c j t 0 = t by simp [date]]; simp; omega
  next b a =>
    have := le y c j t a
    rw [show t+1-date y c j t a = t-date y c j t a+1 by omega,Nat.mul_succ]
    omega

variable {j} (pos : 0 < j)
include pos

private theorem decision (t : ℕ) :
    choose j (feed y c j (t+1)) (decide (c < gain y c j t (prev j (last j)) (last j))) =
      flags y c j (t+1) := by
  funext i
  by_cases eq : i.val = j
  · apply Bool.eq_iff_iff.mpr
    have a := base_le y c t pos
    simp only [choose,eq,ite_true,feed,flags,lamp,Attempt,Fresh,Install,before,Nat.add_sub_cancel,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.zero_lt_succ,true_and]
    apply and_congr_right
    intro _
    by_cases one : j = 1
    · subst j; simp [zero,cap]; omega
    have b := base_le y c t (show 0 < j-1 by omega)
    simp only [one,false_or,gain,date,prev,last,ite_eq_right (show j-1 ≠ 0 by omega),
      ite_eq_right pos.ne',cap]
    rw [show t+1-(ledger y c t (j-1)).base = t-(ledger y c t (j-1)).base+1 by omega,
      Nat.mul_succ]
    omega
  simp [choose,eq,feed,show i.val < j by omega]

private theorem aligned (t : ℕ) :
    state c j (ticks (feed y c j) t) = (gain y c j t,flags y c j t (last j)) := by
  induction t with
  | zero =>
    refine Prod.ext ?_ (by simp [state,ticks,flags,lamp,Fresh])
    funext i k
    have e := Nat.eq_zero_of_le_zero (le y c j 0 i)
    simp [gain,e,cap,state,ticks]
  | succ t ih =>
    rw [ticks,state,List.foldl_append,List.foldl_cons,List.foldl_nil,← state,ih]
    simp only [act,decision y c pos,gain_step]

theorem visible (tries : Light fun n => Attempt y c n j)
    (earlier : ∀ i < j, Light fun n => Fresh y c n i) :
    Light fun n => Fresh y c n j := by
  have lower : Seen fun n (i : Ix j) => if i.val < j then flags y c j n i else false := by
    apply Seen.pi
    intro i
    by_cases h : i.val < j
    · simp only [ite_eq_left h,flags]
      exact (earlier _ h).seen
    simp only [ite_eq_right h]
    exact Letter.const _
  have input : Seen (feed y c j) := lower.pair tries.seen
  have raw := input.read ((runs c j).test Prod.snd)
  apply Test.congr raw
  intro w
  simp only [row,aligned y c pos,flags,lamp,last,decide_eq_true_eq]

end Clock
end
end CellularAutomata.Advice.Tiers
