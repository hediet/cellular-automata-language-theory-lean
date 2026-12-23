import CellularAutomata.proofs.advice_theory.chunks.meters
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Clocks for unary record lengths

Use distance to the next threshold. A threshold tick can reset the
entire countdown by copying a track of the current row.
-/

namespace CellularAutomata.Advice.Unary

variable {X Q : Type} {s : X → ℕ} {v : X → ℕ → Q} {n : X → ℕ}

theorem From.units (h : From s v fun x => segment (n x)) :
    From s v fun x => tape (List.replicate (n x) ()) := by
  refine (h.map fun b => if b then some () else none).congr fun x p => ?_
  by_cases lt : p < n x <;> simp [segment,tape,lt]

theorem From.fixed (s : X → ℕ) (v : X → ℕ → Q) (d : ℕ) :
    From s v (fun _ => segment d) := by
  have z : From s v (fun _ => segment 0) := (From.const false).congr fun _ _ => by simp [segment]
  simpa using z.increase d

namespace Meter

variable {J : ℕ → List X} {d e : X → ℕ}

theorem tally (h : Meter J d) {u : ℕ → ℕ → Q} [Alphabet Q] {f : ℕ → ℕ}
    (start : Local (fun _ : ℕ => fun _ => ()) (fun _ => u 0))
    (tick : Local u (fun n => u (n+1))) (read : Local u (fun n => segment (f n)))
    (cost : Fits J fun x => f (d x)) : Meter J fun x => f (d x) := by
  refine h.units.scan (v := u) 0 (fun n _ => n+1) (fun n => List.replicate (f n) ())
    start (fun _ => tick) read.units (by simpa) ?_
  intro x
  have size (k i : ℕ) : (List.replicate k ()).foldl (fun n _ => n+1) i = i+k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.foldl_cons,ih];omega
  simp [size]

theorem sqrt (h : Meter J d) : Meter J fun x => (d x).sqrt := by
  let left (n : ℕ) := (n.sqrt+1)*(n.sqrt+1)-1-n
  let row (n p : ℕ) := (segment n.sqrt p,segment (2*n.sqrt) p,segment (left n) p)
  have input := From.input (fun _ => 0) row
  have a : Local row (fun n => segment n.sqrt) := input.map Prod.fst
  have b : Local row (fun n => segment (2*n.sqrt)) := input.map fun z => z.2.1
  have c : Local row (fun n => segment (left n)) := input.map fun z => z.2.2
  refine h.tally (u := row) ((From.fixed _ _ _).pair
    ((From.fixed _ _ _).pair (From.fixed _ _ _))) ?_ a (h.fits.mono fun _ => Nat.sqrt_le_self _)
  refine (From.branch c.root (a.pair (b.pair (c.decrease 1)))
    ((a.increase 1).pair ((b.increase 2).pair (b.increase 2)))).congr ?_
  intro n p
  have upper : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
  by_cases small : n+1 < (n.sqrt+1)*(n.sqrt+1)
  · have eq : (n+1).sqrt = n.sqrt :=
      (Nat.eq_sqrt.mpr ⟨(Nat.sqrt_le n).trans (Nat.le_succ _),small⟩).symm
    have live : segment (left n) 0 = true := by simp [segment,left]; omega
    simp only [live,ite_true,row,left,eq,show
      (n.sqrt+1)*(n.sqrt+1)-1-n-1 = (n.sqrt+1)*(n.sqrt+1)-1-(n+1) by omega]
  have atEnd : n+1 = (n.sqrt+1)*(n.sqrt+1) := by omega
  have eq : (n+1).sqrt = n.sqrt+1 := by rw [atEnd,Nat.sqrt_eq]
  have reset : left (n+1) = 2*n.sqrt+2 := by
    unfold left
    rw [eq,atEnd]
    simp only [Nat.mul_succ,Nat.succ_mul];omega
  have off : segment (left n) 0 = false := by simp [segment,left]; omega
  simp only [off,Bool.false_eq_true,ite_false,row,eq,Nat.mul_succ,reset]

private def remaining (n : ℕ) := 2^(Nat.log 2 n + 1)-1-n

private theorem advance (n : ℕ) (pos : 0 < n) :
    (0 < remaining n → Nat.log 2 (n+1) = Nat.log 2 n ∧
      remaining (n+1) = remaining n-1) ∧
    (remaining n = 0 → Nat.log 2 (n+1) = Nat.log 2 n+1 ∧ remaining (n+1) = n) := by
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  constructor
  · intro h
    unfold remaining at h
    have eq := Nat.log_eq_of_pow_le_of_lt_pow
      ((Nat.pow_log_le_self 2 pos.ne').trans (Nat.le_succ _)) (by omega)
    exact ⟨eq,by rw [remaining,eq,remaining]; omega⟩
  intro h
  unfold remaining at h
  have eq : n+1 = 2^(Nat.log 2 n+1) := by omega
  have log : Nat.log 2 (n+1) = Nat.log 2 n+1 := by rw [eq,Nat.log_pow (by decide : 1 < 2)]
  refine ⟨log,?_⟩
  rw [remaining,log,pow_succ,← eq]
  omega

theorem log (h : Meter J d) : Meter J fun x => Nat.log 2 (d x) := by
  let row (n p : ℕ) := (segment n p,segment (Nat.log 2 n) p,segment (remaining n) p)
  have input := From.input (fun _ => 0) row
  have a : Local row segment := input.map Prod.fst
  have b : Local row (fun n => segment (Nat.log 2 n)) := input.map fun z => z.2.1
  have c : Local row (fun n => segment (remaining n)) := input.map fun z => z.2.2
  refine h.tally (u := row) ((From.fixed _ _ _).pair
    ((From.fixed _ _ _).pair (From.fixed _ _ _))) ?_ b (h.fits.mono fun _ => Nat.log_le_self ..)
  refine ((a.increase 1).pair (From.branch a.root
    (From.branch c.root (b.pair (c.decrease 1)) ((b.increase 1).pair a))
    ((From.fixed _ _ (Nat.log 2 1)).pair (From.fixed _ _ (remaining 1))))).congr ?_
  intro n p
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · rfl
  have live : segment n 0 = true := decide_eq_true pos
  rcases Nat.eq_zero_or_pos (remaining n) with z|nz
  · obtain ⟨k,r⟩ := (advance n pos).2 z
    have no : segment (remaining n) 0 = false := by simp [segment,z]
    simp only [live,ite_true,no,Bool.false_eq_true,ite_false,row,k,r]
  obtain ⟨k,r⟩ := (advance n pos).1 nz
  have yes : segment (remaining n) 0 = true := decide_eq_true nz
  simp only [live,yes,ite_true,row,k,r]

end Meter
end CellularAutomata.Advice.Unary
