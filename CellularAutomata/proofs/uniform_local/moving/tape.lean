import CellularAutomata.proofs.uniform_local.centered.table

/-!
# Logging a sparse moving computation

An event at `(t,p)` reaches the origin at `t + |p|`. Number marked
events on each incoming diagonal from the outside in. The rank travels
with the event, and is already known where its successor needs it.
An overflow seat absorbs arbitrarily many later events without replacing
any of the first `k`. Both directions run everywhere, including outside
the input; no cell needs to know its own position.
-/

namespace CellularAutomata.UniformLocal.Motion

open CellAutomaton
open Flat (near)

def move (d : Fin 3) : ℤ := d.val - (1 : ℤ)

def out (s : Bool) : ℤ := if s then 1 else -1

def faces (s : Bool) (p : ℤ) := if s then 0 ≤ p else p ≤ 0

def arrival (t : ℕ) (p : ℤ) := t + p.natAbs

abbrev Seat (k : ℕ) := Fin (k+2)

private def cap (k n : ℕ) : Seat k := ⟨min (k+1) n,by omega⟩

abbrev Note (k : ℕ) (X : Type) := X × (Fin 3 → Bool → Seat k)
abbrev Strip (k : ℕ) (X : Type) := Seat k × (Seat k → Note k X)
abbrev Tape (k : ℕ) (X : Type) := Bool → Strip k X
abbrev Frame (k : ℕ) (X : Type) := Bool × Tape k X

variable {α X : Type} (C : CArtTransducer α (Bool × X)) (w : Word α)

def marked (t : ℕ) (p : ℤ) := (C.comp w t p).1

def count (s : Bool) : ℕ → ℤ → ℕ
  | 0,p => (marked C w 0 p).toNat
  | t+1,p => count s t (p+out s) + (marked C w (t+1) p).toNat

variable (k : ℕ)

def rank (t : ℕ) (p : ℤ) (s : Bool) := cap k (count C w s t p)

def record (t : ℕ) (p : ℤ) : Note k X :=
  ((C.comp w t p).2,match t with
    | 0 => fun _ _ => 0
    | t+1 => fun d => rank C w k t (p+move d))

variable [Alphabet X]

private def extend (x : Bool × X) (info : Fin 3 → Bool → Seat k)
    (old : Strip k X) : Strip k X :=
  let n := cap k (old.1.val+x.1.toNat)
  (n,fun i => if x.1 ∧ i = n then (x.2,info) else old.2 i)

private def blank : Strip k X := (0,default)

def logCA : CArtTransducer α (Frame k X) where
  Q := C.Q × Tape k X
  embed a :=
    let q := C.embed a
    (q,fun _ => extend k (C.project q) (fun _ _ => 0) (blank k))
  δ l m r :=
    let q := C.δ l.1 m.1 r.1
    (q,fun s => extend k (C.project q) (fun d b => (near l.2 m.2 r.2 d b).1)
      (if s then r.2 s else l.2 s))
  project q := ((C.project q.1).1,q.2)

private def strip (s : Bool) (t : ℕ) (p : ℤ) : Strip k X :=
  ((logCA C k).nextt w t p).2 s

private theorem source (t : ℕ) (p : ℤ) :
    ((logCA C k).nextt w t p).1 = C.nextt w t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    change C.δ _ _ _ = _
    rw [ih,ih,ih]

private theorem prior (s : Bool) (t : ℕ) (p : ℤ) :
    strip C w k s (t+1) p = extend k (C.comp w (t+1) p)
      (fun d b => (strip C w k b t (p+move d)).1) (strip C w k s t (p+out s)) := by
  let row := (logCA C k).nextt w t
  have input : C.comp w (t+1) p = C.project (C.δ (row (p-1)).1 (row p).1 (row (p+1)).1) := by
    unfold row
    rw [source,source,source,comp_apply,nextt_succ,next_apply]
  rw [input]
  conv_lhs => unfold strip;rw [nextt_succ,next_apply]
  change extend k _ (fun d b => (near (row (p-1)).2 (row p).2 (row (p+1)).2 d b).1)
    (if s then (row (p+1)).2 s else (row (p-1)).2 s) = _
  congr 1
  · funext d b
    fin_cases d <;> simp [near,move,strip,row,sub_eq_add_neg]
  · cases s <;> simp [out,strip,row,sub_eq_add_neg]

private theorem number (s : Bool) (t : ℕ) (p : ℤ) :
    (strip C w k s t p).1 = rank C w k t p s := by
  induction t generalizing p with
  | zero =>
    change cap k (0+(marked C w 0 p).toNat) = _
    rw [zero_add];rfl
  | succ t ih =>
    rw [prior,extend]
    dsimp only
    rw [ih]
    apply Fin.ext
    simp only [rank,count,cap,marked]
    omega

private theorem here (t : ℕ) (p : ℤ) (s : Bool) (on : marked C w t p = true) :
    (strip C w k s t p).2 (rank C w k t p s) = record C w k t p := by
  rw [← number]
  cases t with
  | zero =>
    change (extend k (C.comp w 0 p) (fun _ _ => 0) (blank k)).2
      (extend k (C.comp w 0 p) (fun _ _ => 0) (blank k)).1 = _
    unfold marked at on
    simp only [extend,on,true_and,ite_true,record]
  | succ t =>
    rw [prior]
    unfold marked at on
    simp only [extend,on,true_and,ite_true,record,number]

private theorem keep (t : ℕ) (p : ℤ) (s : Bool) (i : Seat k)
    (small : i.val ≤ k) (earlier : i.val ≤ count C w s t (p+out s)) :
    (strip C w k s (t+1) p).2 i = (strip C w k s t (p+out s)).2 i := by
  rw [prior,extend]
  dsimp only
  split
  next h =>
    obtain ⟨yes,eq⟩ := h
    have e := congrArg Fin.val eq
    simp only [number,rank,cap,yes,Bool.toNat_true] at e
    omega
  · rfl

private theorem send (t : ℕ) (s : Bool) (n : ℕ) (p : ℤ)
    (on : marked C w t (p+n*out s) = true) (low : count C w s t (p+n*out s) ≤ k) :
    count C w s t (p+n*out s) ≤ count C w s (t+n) p ∧
    (strip C w k s (t+n) p).2 (rank C w k t (p+n*out s) s) =
      record C w k t (p+n*out s) := by
  induction n generalizing p with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,le_refl,true_and] at on ⊢
    exact here C w k t p s on
  | succ n ih =>
    have shift : p+↑(n+1 : ℕ)*out s = p+out s+n*out s := by push_cast;ring
    rw [shift] at on low ⊢
    have prev := ih (p+out s) on low
    rw [Nat.add_succ]
    refine ⟨prev.1.trans (by rw [count];omega),?_⟩
    rw [keep C w k _ p s _ (by simp only [rank,cap];omega)
      (by simp only [rank,cap];omega)]
    exact prev.2

def home (e : Frame k X) (s : Bool) (i : Seat k) : Bool :=
  e.1 && decide (i = (e.2 s).1)

theorem delivered (t : ℕ) (p : ℤ) (s : Bool) (facing : faces s p)
    (on : marked C w t p = true) (low : count C w s t p ≤ k) :
    let e := (logCA C k).trace w (arrival t p)
    let i := rank C w k t p s
    (e.2 s).2 i = record C w k t p ∧ (home k e s i = true ↔ p = 0) := by
  have atZero : (0:ℤ) + p.natAbs*out s = p := by
    cases s <;> simp only [faces,out,Bool.false_eq_true,ite_true,ite_false,
      mul_one,mul_neg,zero_add] at facing ⊢ <;> omega
  have sent := send C w k t s p.natAbs 0 (by rwa [atZero]) (by rwa [atZero])
  rw [atZero] at sent
  refine ⟨sent.2,?_⟩
  change ((C.project (((logCA C k).nextt w (arrival t p) 0).1)).1 && decide (rank C w k t p s =
    (strip C w k s (arrival t p) 0).1)) = true ↔ p = 0
  rw [source]
  change (marked C w (arrival t p) 0 && decide (rank C w k t p s =
    (strip C w k s (arrival t p) 0).1)) = true ↔ p = 0
  rw [Bool.and_eq_true,decide_eq_true_eq,number]
  constructor
  · rintro ⟨h,e⟩
    by_contra nonzero
    obtain ⟨n,d⟩ := Nat.exists_eq_succ_of_ne_zero (show p.natAbs ≠ 0 by omega)
    have eq : (0:ℤ)+out s+n*out s = p := by
      rw [d] at atZero
      rw [← atZero]
      push_cast
      ring
    have prev := (send C w k t s n (0+out s) (by rwa [eq]) (by rwa [eq])).1
    rw [eq] at prev
    have val := congrArg Fin.val e
    rw [arrival,d,Nat.add_succ] at h
    simp only [rank,arrival,d,Nat.add_succ,cap,count,h,Bool.toNat_true] at val
    omega
  · rintro rfl
    simpa only [arrival,Int.natAbs_zero,add_zero,and_true] using on

end CellularAutomata.UniformLocal.Motion
