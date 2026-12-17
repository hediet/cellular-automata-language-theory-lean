import CellularAutomata.proofs.advice_theory.fuel.primitive
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Unbounded search on a fixed counter network

The three loop variables are the input, the evaluator bound, and the
encoded optional result. Only a successful bounded evaluation exits the
loop. In particular, a divergent program can never release a result.
-/

namespace CellularAutomata.Fuel

open Nat.Partrec.Code Encodable

private def advance (c : Nat.Partrec.Code) (x : Row (Fin 3)) : Row (Fin 3) :=
  ![x 0,x 1 + 1,encode (evaln (x 1 + 1) c (x 0))]

private theorem advance_computes (c : Nat.Partrec.Code) : Computes (advance c) := by
  have arg (i : Fin 3) : Primrec fun x : Row (Fin 3) => x i :=
    Primrec.fin_app.comp .id (.const i)
  apply Computes.parallel
  intro j
  apply Computes.primrec
  fin_cases j
  · exact arg 0
  · exact Primrec.succ.comp (arg 1)
  · exact Primrec.encode_iff.2 (primrec_evaln.comp
      (((Primrec.succ.comp (arg 1)).pair (.const c)).pair (arg 0)))

def Net.unary {n : ℕ} {J : Type} (P : Net (Fin (n+1)) J) (out : J) : Net Unit Unit where
  R := P.R
  Q := P.Q
  load i := (P.load i).bind fun j => if j = 0 then some () else none
  start := P.start
  done := P.done
  step := P.step
  out _ := P.out out

theorem Net.unary_initial {n : ℕ} {J : Type} (P : Net (Fin (n+1)) J) (out : J)
    (r : ℕ) (x : Row (Fin (n+1))) (hx : ∀ i, x i = if i = 0 then r else 0) :
    (P.unary out).initial (fun _ => r) = P.initial x := by
  refine Prod.ext rfl ?_
  funext i
  simp only [initial,unary]
  cases P.load i with
  | none => rfl
  | some j => by_cases h : j = 0 <;> simp [h,hx]

private theorem unary_runs (P : Net (Fin 3) (Fin 3)) (r z : ℕ) :
    (P.unary 2).Runs (fun _ => r) (fun _ => z) ↔ ∃ y, P.Runs ![r,0,0] y ∧ y 2 = z := by
  unfold Net.Runs
  rw [P.unary_initial 2 r ![r,0,0] (by intro i; fin_cases i <;> rfl)]
  constructor
  · rintro ⟨t,h,d,e⟩
    exact ⟨_,⟨t,h,d,rfl⟩,congrFun e ()⟩
  · rintro ⟨_,⟨t,h,d,rfl⟩,rfl⟩
    exact ⟨t,h,d,rfl⟩

/-- A finite register program for *any* partial recursive function. A
successful value `y` is returned as `y+1`. -/
theorem compile {f : ℕ →. ℕ} (hf : Partrec f) :
    ∃ P : Net Unit Unit, ∀ r z : ℕ,
      P.Runs (fun _ => r) (fun _ => z) ↔ ∃ y ∈ f r, z = y+1 := by
  obtain ⟨c,rfl⟩ := exists_code.mp (Partrec.nat_iff.mp hf)
  obtain ⟨B,hB⟩ := advance_computes c
  refine ⟨(B.loop (fun z => z 2)).unary 2,?_⟩
  intro r z
  have orbit (k : ℕ) :
      (advance c)^[k] ![r,0,0] = ![r,k,encode (evaln k c r)] := by
    induction k with
    | zero => simp [evaln]
    | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
  have test (k : ℕ) : zeros ((advance c)^[k] ![r,0,0]) 2 = true ↔ evaln k c r = none := by
    rw [orbit]
    change decide (encode (evaln k c r) = 0) = true ↔ _
    cases evaln k c r <;> simp
  rw [unary_runs]
  constructor
  · rintro ⟨y,run,rfl⟩
    obtain ⟨k,_,stop,rfl⟩ := (B.loop_runs _ hB _ _).mp run
    rw [orbit]
    cases h : evaln k c r with
    | none => exact absurd ((test k).mpr h) (by simp [stop])
    | some y => exact ⟨y,evaln_sound h,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    have ex : ∃ k, evaln k c r = some y := evaln_complete.mp hy
    let k := Nat.find ex
    have ek : evaln k c r = some y := Nat.find_spec ex
    refine ⟨_,(B.loop_runs _ hB _ _).mpr ⟨k,?_,?_,rfl⟩,?_⟩
    · intro i hi
      apply (test i).mpr
      cases e : evaln i c r with
      | none => rfl
      | some a =>
        have eq : a = y := Part.mem_unique (evaln_sound e) hy
        exact False.elim (Nat.find_min ex hi (eq ▸ e))
    · exact Bool.eq_false_iff.mpr (fun h => by have := (test k).mp h; simp [ek] at this)
    · rw [orbit,ek]; rfl

end CellularAutomata.Fuel
