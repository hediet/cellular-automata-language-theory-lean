import CellularAutomata.proofs.advice_theory.chunks.names
import CellularAutomata.proofs.advice_theory.chunks.powers

/-!
# Generating address fans, not just counting their sites

At a split, the tape of subjobs is indexed by pairs of names. Their
concatenation has exactly the old order, so the leaves can carry
different scripts without copying the long names into their records.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {X α : Type} {J : ℕ → List X} {k : X → ℕ}

def branches (k : X → ℕ) (x : X) := (Fan.names (k x)).map (x,·)

@[simp] theorem branch_count (k : X → ℕ) (x : X) :
    (branches k x).length = 2^k x := by simp [branches]

theorem Meter.branchCount (power : Meter J fun x => 2^k x) :
    Meter J fun x => (Unary.branches k x).length := by simpa using power

theorem Meter.branch_names (bits : Meter J k) (power : Meter J fun x => 2^k x)
    (cost : Fits J fun x => 2^k x*k x) :
    Frames (rows J (branches k)) Prod.snd := by
  have h : Frames (rows J (branches k)) fun i => i.2.reverse := by
    refine Frames.split ((bits.names power cost).congr ?_)
    intro x
    rw [branches,List.flatMap_map]; rfl
  exact h.rev.congr fun _ => List.reverse_reverse _

theorem Meter.onBranches {d : X → ℕ} (m : Meter J d) (power : Meter J fun x => 2^k x)
    (cost : Fits J fun x => 2^k x*d x) :
    Meter (rows J (branches k)) fun i => d i.1 :=
  m.scatter power cost (branch_count k) fun x y hy => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy; rfl

theorem Fits.onBranches {d : X → ℕ} (cost : Fits J fun x => 2^k x*d x) :
    Fits (Unary.rows J (branches k)) fun i => d i.1 := by
  rw [Fits.rows]
  simpa [branches,List.map_map,Function.comp_def,List.map_const'] using cost

namespace Printed

variable [Alphabet α] {g : X → Word Bool → Script α}

omit [Alphabet α] in
private theorem split {j u : X → ℕ} (sum : ∀ x, u x+j x = k x)
    (h : Printed (rows J (branches k)) (fun i => g i.1 i.2)) :
    Printed (rows (rows J (branches u)) (branches (fun y => j y.1)))
      (fun i => g i.1.1 (i.1.2 ++ i.2)) := by
  intro m p
  refine Printable.congr (h m p) fun b => ?_
  simp only [rows,branches,List.flatMap_assoc,List.flatMap_map,Function.comp_def]
  apply List.flatMap_congr
  intro x _
  have eq := Fan.parts (u x) (j x)
  rw [sum] at eq
  rw [← eq,List.flatMap_assoc]
  simp only [List.flatMap_map]

theorem tree (f : Bool → α) (a : ℕ) (bits : Meter J k) (power : Meter J fun x => 2^k x)
    (cost : Fits J fun x => Fan.sites a (k x))
    (leaves : Printed (rows J (branches k)) (fun i => g i.1 i.2)) :
    Printed J fun x => Fan.tree f a (k x) (g x) := by
  induction a generalizing X with
  | zero =>
    have budget : Fits J fun x => 2^k x*k x :=
      cost.mono fun x => Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    have names := bits.branch_names power budget
    have printed := ((Printed.write (names.map f)).seq leaves).each power.branchCount
    intro m p
    refine (printed m p).congr fun x => ?_
    simp [Fan.tree,branches,Script.each,List.foldr_map]
  | succ a ih =>
    let j (x : X) := Nat.log 2 (k x)
    let u (x : X) := k x-j x
    have sum (x) : u x+j x = k x := Nat.sub_add_cancel (Nat.log_le_self ..)
    have short : Meter J j := bits.log
    have head : Meter J u := bits.sub short
    have top := head.pow power fun x =>
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans (Nat.le_succ _)
    have space := short.pow bits fun x => by
      by_cases z : k x = 0
      · simp [j,z]
      exact (Nat.pow_log_le_self 2 z).trans (Nat.le_succ _)
    have count : Fits J fun x => 2^u x*2^j x := power.fits.mono fun x => by
      rw [← pow_add,sum]
    have names := head.branch_names top (cost.mono fun x =>
      Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
    have small := short.onBranches top (count.mono fun x =>
      Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
    have child : Fits J fun x => 2^u x*Fan.sites a (j x) :=
      cost.mono fun x => Nat.mul_le_mul_left _ (Nat.le_add_left ..)
    have body := ih (g := fun y v => g y.1 (y.2 ++ v)) small
      (space.onBranches top count) child.onBranches (split sum leaves)
    have printed := ((Printed.write (names.map f)).seq body).each top.branchCount
    intro m p
    refine (printed m p).congr fun x => ?_
    simp [Fan.tree,branches,Script.each,List.foldr_map,u,j]

end Printed

end CellularAutomata.Advice.Unary
