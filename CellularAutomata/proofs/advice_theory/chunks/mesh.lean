import CellularAutomata.proofs.advice_theory.chunks.fabric
import CellularAutomata.proofs.advice_theory.chunks.refresh

/-!
# A mesh pulse on the same trunk as the query

Use a separate run for each of the fixed mesh indices `j`.
Every `s` ordinary letters delay the initial pulse by `j` rows.
Divider instructions neither count nor delay. This lets successive
jobs sample with different mesh sizes in one run.
-/

namespace CellularAutomata.Advice.Unary.Mesh

open UniformLocal.Pace.Packing Station

variable {A S X T Y : Type}

def pair (P : Pipe A S X) (Q : Pipe A T Y) : Pipe A (S × T) (X × Y) where
  seed := (P.seed,Q.seed)
  send a s x :=
    let l := P.send a s.1 x.1
    let r := Q.send a s.2 x.2
    ((l.1,r.1),(l.2,r.2))

theorem parallel (P : Pipe A S X) (Q : Pipe A T Y) (x : Trace X) (y : Trace Y) (w : Word A) :
    (pair P Q).scan (fun t => (x t,y t)) w = fun t => (P.scan x w t,Q.scan y w t) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [Pipe.snoc,Pipe.snoc,Pipe.snoc,ih]
    have both (t : ℕ) :
        (pair P Q).run a (fun r => (P.scan x w r,Q.scan y w r)) t =
          let l := P.run a (P.scan x w) t
          let r := Q.run a (Q.scan y w) t
          ((l.1,r.1),(l.2,r.2)) := by
      induction t with
      | zero => rfl
      | succ t h => rw [Pipe.run,h,Pipe.run,Pipe.run]; rfl
    exact funext fun t => congrArg Prod.snd (both t)

abbrev Bus (s : ℕ) := Fin (s+1) × Bool
abbrev Delay (j : ℕ) := Fin (j+1) → Bool

def start (s : ℕ) (t : ℕ) : Bus s := (0,decide (t = 0))

def shift (s j : ℕ) : Pipe (Option A) (Delay j) (Bus s) where
  seed := fun _ => false
  send a mem x :=
    let next (k : Fin (j+1)) := if k.val = 0 then x.2 else mem ⟨k.val-1,by omega⟩
    let crossed := x.1.val+1 = s
    (next,if a.isSome then
      if crossed then (0,next ⟨j,by omega⟩)
      else (⟨min s (x.1.val+1),by omega⟩,x.2)
    else x)

def signal (s j n : ℕ) (t : ℕ) : Bus s :=
  (⟨min s (n%s),by omega⟩,decide (t = j*(n/s)))

variable {s : ℕ} (j : ℕ)

private theorem single (pos : 0 < s) (a : Option A) (n : ℕ) :
    (shift s j).feed (signal s j n) a = signal s j (if a.isSome then n+1 else n) := by
  have history (t : ℕ) (k : Fin (j+1)) :
      ((shift s j).run a (signal s j n) t).1 k = decide (t = j*(n/s)+k.val) := by
    induction t generalizing k with
    | zero =>
      by_cases eq : k.val = 0
      · simp only [Pipe.run,shift,ite_true,signal,eq,Nat.add_zero]
      simp only [Pipe.run,shift,ite_eq_right eq,decide_eq_false (show 0 ≠ j*(n/s)+k.val by omega)]
    | succ t ih =>
      rw [Pipe.run]
      by_cases eq : k.val = 0
      · simp only [shift,ite_true,signal,eq,Nat.add_zero]
      change (if k.val = 0 then (signal s j n (t+1)).2 else
        ((shift s j).run a (signal s j n) t).1 ⟨k.val-1,by omega⟩) = _
      simp only [ite_eq_right eq,ih,decide_eq_decide]
      omega
  funext t
  have output :
      (shift s j).feed (signal s j n) a t =
        let x := signal s j n t
        if a.isSome then
          if x.1.val+1 = s then (0,decide (t = j*(n/s)+j))
          else (⟨min s (x.1.val+1),by omega⟩,x.2)
        else x := by
    rw [← history t ⟨j,by omega⟩]
    cases t <;> rfl
  rw [output]
  cases a with
  | none => rfl
  | some a =>
    have small := Nat.mod_lt n pos
    have mod : (n+1)%s = (n%s+1)%s := (Nat.mod_add_mod ..).symm
    by_cases hit : n%s+1 = s
    · rw [hit,Nat.mod_self] at mod
      have div := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero mod)
      exact Prod.ext (Fin.ext (by simp [signal,min_eq_right small.le,hit,mod]))
        (by simp [signal,min_eq_right small.le,hit,div,Nat.mul_succ])
    rw [Nat.mod_eq_of_lt (show n%s+1 < s by omega)] at mod
    have div := Nat.succ_div_of_not_dvd (show ¬s ∣ n+1 by rw [Nat.dvd_iff_mod_eq_zero,mod];omega)
    exact Prod.ext (Fin.ext (by simp [signal,min_eq_right small.le,hit,mod]))
      (by simp [signal,min_eq_right small.le,hit,div])

theorem after (pos : 0 < s) (w : Word A) (k : ℕ) :
    (shift s j).scan (start s) (w.map some ++ List.replicate k none) =
      signal s j w.length := by
  induction k with
  | zero =>
    rw [List.replicate_zero,List.append_nil]
    induction w using List.reverseRecOn with
    | nil => funext t; simp [start,signal,Pipe.scan]
    | append_singleton w a ih =>
      rw [List.map_append,List.map_singleton,Pipe.snoc,ih,single _ pos,List.length_append]
      rfl
  | succ k ih =>
    rw [List.replicate_add,List.replicate_one,← List.append_assoc,Pipe.snoc,ih,single _ pos]
    rfl

theorem starts (s : ℕ) (x : X) : Signal (fun t => (x,start s t)) := by
  let v (t _ : ℕ) := decide (t = 0)
  exact ⟨Bool,inferInstance,v,⟨.const true,(From.const false).congr fun t _ => by simp [v]⟩,
    (From.input _ v).map fun p => (x,0,p)⟩

end CellularAutomata.Advice.Unary.Mesh
