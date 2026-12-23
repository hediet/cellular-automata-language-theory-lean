import CellularAutomata.proofs.uniform_local.packing.screen

/-!
# The actual receiver state at every logical row

With diagonal serialization a logical restart is simultaneous.
Positive multiples of the epoch load a row, all other rows run
the motor. At a boundary the previous page is still available.
-/

namespace CellularAutomata.Advice.Unary.Refresh

open UniformLocal.Pace.Packing Station Cursor

section Motor

open Shuttle

variable {A L R : Type} (M : Shuttle A L R)

private def fromLeft (l : Option (Site A L R)) (w : Word (Site A L R)) :=
  l.elim (M.tick w) fun a => (M.tick (a :: w)).tail

private theorem move (l : Option (Site A L R)) (a : Site A L R) (w : Word (Site A L R)) :
    fromLeft M l (a :: w) = M.step l a w.head? :: fromLeft M (some a) w := by
  cases l <;> rfl

private theorem motor_size (w : Word (Site A L R)) (l : Option (Site A L R)) :
    (fromLeft M l w).length = w.length := by
  induction w generalizing l with
  | nil => cases l <;> rfl
  | cons a w ih => rw [move,List.length_cons,ih,List.length_cons]

private theorem motor (w : Word (Site A L R)) (l : Option (Site A L R)) (i : ℕ) (h : i < w.length) :
    (fromLeft M l w)[i]? = some (M.step (if i = 0 then l else w[i-1]?) w[i] w[i+1]?) := by
  induction w generalizing l i with
  | nil => simp at h
  | cons a w ih =>
    rw [move]
    cases i with
    | zero => simp [List.head?_eq_getElem?]
    | succ i =>
      rw [List.getElem?_cons_succ,ih _ _ (by simpa using h)]
      cases i <;> rfl

theorem tick_get (w : Word (Site A L R)) (i : ℕ) (h : i < w.length) :
    (M.tick w)[i]? = some (M.step (if i = 0 then none else w[i-1]?) w[i] w[i+1]?) :=
  motor M w none i h

theorem tick_size (w : Word (Site A L R)) : (M.tick w).length = w.length := motor_size M w none

private theorem launch (w : Word A) (l : Option L) :
    (west (R := R) l w).length = w.length ∧
    ∀ i (h : i < w.length), (west (R := R) l w)[i]? =
      some (w[i],if i+1 = w.length then l else none,none) := by
  induction w using List.reverseRecOn with
  | nil => simp [west]
  | append_singleton w a _ =>
    simp only [west,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.reverse_reverse,List.length_append,List.length_singleton,quiet,List.length_map,true_and]
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · rw [List.getElem?_append_left (by simpa using lt),List.getElem_append_left lt,
        List.getElem?_map,List.getElem?_eq_getElem lt,ite_eq_right (by omega)]
      rfl
    simp

end Motor

variable {σ E : Type} {G b B : ℕ}

abbrev Bank (σ E : Type) := Bool → σ → Node σ E

def bank (w : Line σ E) (j : ℕ) : Bank σ E :=
  fun s i => (w s i)[j]?.getD default

def boundaryRow (B t : ℕ) := 0 < t ∧ t%B = 0

instance (B t : ℕ) : Decidable (boundaryRow B t) := by unfold boundaryRow; infer_instance

variable (B b : ℕ) (input : Feed G σ E)

def install (k : ℕ) : Line σ E :=
  fun s i => Receiver.ready ((Cursor.tape G b (page b input k) (input k)).map (load s i))

def before : ℕ → Line σ E
  | 0 => fresh (span G b)
  | t+1 =>
    if boundaryRow B t then install b input (t/B-1)
    else coast 1 (before t)

theorem length (t : ℕ) (s i) : (before B b input t s i).length = span G b := by
  induction t with
  | zero => simp [before,fresh,Shuttle.quiet]
  | succ t ih =>
    rw [before]
    split
    · rw [install,Receiver.ready,(launch ..).1,List.length_map,span_eq]
    rw [coast,Function.iterate_one,tick_size,ih]

variable {B}

theorem ready (pos : 0 < B) (enough : work G b < B) (k : ℕ) :
    Holds (before B b input ((k+1)*B)) (storeAt G b (page b input k)) := by
  induction k with
  | zero =>
    have first (j : ℕ) (le : j ≤ B) : before B b input j = fresh (span G b) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have miss : ¬boundaryRow B j := by
          simp [boundaryRow,Nat.mod_eq_of_lt (show j < B from le)]
          omega
        rw [before,ite_eq_right miss,ih (by omega)]
        funext s i
        exact Shuttle.stopped _ _
    rw [zero_add,one_mul,first _ le_rfl,blank]
    constructor <;> intros <;> simp [fresh,Shuttle.quiet,stored,Receiver.showCell,save]
  | succ k ih =>
    let t := (k+1)*B
    have go (j : ℕ) (le : j < B) :
        before B b input (t+1+j) = coast j (install b input k) := by
      induction j with
      | zero =>
        rw [Nat.add_zero,before,ite_eq_left (show boundaryRow B t from
          ⟨by unfold t; positivity,by simp [t]⟩),show t/B-1 = k by
            rw [show t = (k+1)*B from rfl,Nat.mul_div_cancel _ pos,Nat.add_sub_cancel]]
        rfl
      | succ j ih =>
        have miss : ¬boundaryRow B (t+1+j) := by
          simp [boundaryRow,t,Nat.add_assoc,Nat.mod_eq_of_lt
            (show 1+j < B by omega)]
        rw [← Nat.add_assoc,before,ite_eq_right miss,ih (by omega)]
        funext s i
        exact (Function.iterate_succ_apply' ..).symm
    have eq : t+1+(B-1) = (k+1+1)*B := by rw [Nat.succ_mul];unfold t;omega
    rw [← eq,go _ (by omega)]
    have same : (tags G b (input k)).length = (storeAt G b (page b input k)).length := by
      simp [tags,storeAt,span_eq]
    have loaded := update (delta := work G b + (B-1-work G b) + span G b)
      (by omega) input ih
    have reset : wave (before B b input ((k+1)*B)) (tags G b (input k))
        (tags G b (input k)).length = install b input k := by
      funext s i
      rw [mounted ih same,Cursor.join]; rfl
    rw [cycle,reset,show (tags G b (input k)).length = span G b by simp [tags,span_eq],
      Nat.add_sub_cancel,show work G b+(B-1-work G b) = B-1 by omega] at loaded
    exact loaded

def saveAt (x : Bank σ E) : Cursor.Data σ E := fun s i => stored (x s i)

def runMotor (l : Option (Bank σ E)) (x : Bank σ E) (r : Option (Bank σ E)) : Bank σ E :=
  fun s i => reader.circuit.motor.step (l.map (· s i)) (x s i) (r.map (· s i))

def reset (tag : Tag (Files σ E)) (x : Bank σ E) (last : Bool) : Bank σ E :=
  fun s i => (load s i (tag,saveAt x),if last then some none else none,none)

def neighbour (w : Line σ E) (n j : ℕ) : Option (Bank σ E) :=
  if j < n then some (bank w j) else none

private theorem atSite {w : Line σ E} {n : ℕ} (h : ∀ s i, (w s i).length = n)
    (s i j) : (neighbour w n j).map (· s i) = (w s i)[j]? := by
  by_cases hit : j < n
  · simp [neighbour,hit,bank,List.getElem?_eq_getElem (show j < (w s i).length by rw [h];omega)]
  simp [neighbour,hit,List.getElem?_eq_none (show (w s i).length ≤ j by rw [h];omega)]

theorem coast_step (t j : ℕ) (hit : j < span G b) (off : ¬boundaryRow B t) :
    let w := before B b input t
    bank (before B b input (t+1)) j = runMotor
      (if j = 0 then none else some (bank w (j-1))) (bank w j) (neighbour w (span G b) (j+1)) := by
  intro w
  have len := length B b input t
  funext s i
  have left : (if j = 0 then none else some (bank w (j-1))).map (· s i) =
      if j = 0 then none else (w s i)[j-1]? := by
    split
    · rfl
    · simpa only [neighbour,ite_eq_left (by omega : j-1 < span G b)] using atSite len s i (j-1)
  have inside : j < (w s i).length := by rw [len];exact hit
  rw [before,ite_eq_right off]
  change ((reader.circuit.motor.tick (w s i))[j]?).getD _ = _
  rw [tick_get _ _ _ inside,runMotor,left,atSite len]
  simp only [bank,List.getElem?_eq_getElem inside,Option.getD_some]
  rfl

theorem restart_step (pos : 0 < B) (enough : work G b < B) (t j : ℕ)
    (hit : j < span G b) (on : boundaryRow B t) :
    bank (before B b input (t+1)) j =
      reset ((tags G b (input (t/B-1)))[j]'(by simp [tags,span_eq,hit]))
        (bank (before B b input t) j) (decide (j+1 = span G b)) := by
  let k := t/B-1
  have time : t = (k+1)*B := by
    have exactDiv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero on.2)
    have posD : 0 < t/B := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,zero_mul] at exactDiv
      exact on.1.ne exactDiv
    rw [show k+1 = t/B by unfold k;omega,exactDiv]
  have h : Holds (before B b input t) (storeAt G b (page b input k)) := time.symm ▸
    ready b input pos enough k
  have old : saveAt (bank (before B b input t) j) =
      (storeAt G b (page b input k))[j]'(by simp [storeAt,span_eq,hit]) := by
    funext s i
    have here := congrArg (fun x => x[j]?) (h.contents s i)
    simp only [List.getElem?_map,List.getElem?_eq_getElem
      (show j < (before B b input t s i).length by rw [length];exact hit),
      List.getElem?_eq_getElem (show j < (storeAt G b (page b input k)).length by
        simp [storeAt,span_eq,hit]),Option.map_some,Option.some.injEq] at here
    simp only [saveAt,bank,List.getElem?_eq_getElem
      (show j < (before B b input t s i).length by rw [length];exact hit),Option.getD_some,here]
  funext s i
  rw [before,ite_eq_left on,reset,old]
  change ((install b input k s i)[j]?).getD _ = _
  rw [install,Receiver.ready,(launch ..).2 j (by rw [List.length_map,span_eq];exact hit)]
  simp only [List.length_map,span_eq,Option.getD_some,decide_eq_true_eq,List.getElem_map]
  simp only [← Cursor.join,List.getElem_zip,k]

end CellularAutomata.Advice.Unary.Refresh
