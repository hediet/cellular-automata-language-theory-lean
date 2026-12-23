import CellularAutomata.proofs.advice_theory.chunks.shuffle
import CellularAutomata.proofs.advice_theory.chunks.names

/-!
# Undoing low-bit-first address order on a line

The controller prints the phase lengths in increasing order and
reverses that word. All blocks in a record split together. No site
stores a binary address and different records can have different sizes.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {X α : Type} {J : ℕ → List X} {k : X → ℕ}

namespace Shuffle

def phases : ℕ → Word Bool
  | 0 => []
  | j+1 => (List.replicate (2^j) false ++ [true]) ++ phases j

private def advance (z : ℕ × ℕ) (_ : Unit) :=
  (z.1+1,if z.2 = 0 then z.1 else z.2-1)

private def write (z : ℕ × ℕ) (_ : Unit) := if z.2 = 0 then [true,false] else [false]

private def row (z : ℕ × ℕ) (p : ℕ) := (segment z.1 p,segment z.2 p)

private theorem one (n : ℕ) :
    Press.run advance write (n,0) (List.replicate (n+1) ()) =
      ((n+1+n,0),true :: List.replicate (n+1) false) := by
  have wait (m s : ℕ) :
      Press.run advance write (s,m) (List.replicate m ()) =
        ((s+m,0),List.replicate m false) := by
    induction m generalizing s with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ,List.replicate_succ,Press.run]
      simpa [advance,write,Nat.add_right_comm s 1 m,← Nat.add_assoc] using
        congrArg (fun x => (x.1,false :: x.2)) (ih (s+1))
  rw [List.replicate_succ,List.replicate_succ,Press.run]
  simp [advance,write,wait]

private theorem up (j : ℕ) :
    Press.run advance write (0,0) (List.replicate (2^j-1) ()) =
      ((2^j-1,0),(phases j).reverse) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have pos : 0 < 2^j := by positivity
    have split : 2^(j+1)-1 = 2^j-1+(2^j-1+1) := by rw [pow_succ];omega
    rw [split,List.replicate_add,Press.append,ih]
    simp only [one,phases,List.reverse_append,List.reverse_replicate,List.reverse_singleton,
      List.singleton_append,Prod.mk.injEq]
    rw [Nat.sub_add_cancel pos]
    simp [Nat.add_comm]

theorem clock (power : Meter J fun x => 2^k x) : Frames J fun x => phases (k x) := by
  have count := power.sub (power.const 1)
  have a : Local row (fun z => segment z.1) := (From.input _ row).map Prod.fst
  have b : Local row (fun z => segment z.2) := (From.input _ row).map Prod.snd
  have next (_ : Unit) : Local row (fun z => row (advance z ())) := by
    refine ((a.increase 1).pair (From.branch b.root (b.decrease 1) a)).congr ?_
    intro z p
    rcases Nat.eq_zero_or_pos z.2 with h|h
    · simp [advance,row,segment,h]
    simp [advance,row,segment,h,h.ne']
  have out (_ : Unit) : Local row (fun z => tape (write z ())) := by
    refine (From.branch b.root (.list [false]) (.list [true,false])).congr ?_
    intro z p
    by_cases h : z.2 = 0 <;> simp [segment,write,h,Nat.pos_of_ne_zero]
  have size (j : ℕ) : (phases j).length ≤ 2*(2^j-1) := by
    induction j with
    | zero => simp [phases]
    | succ j ih =>
      have : 0 < 2^j := by positivity
      simp only [phases,List.length_append,List.length_replicate,List.length_singleton,pow_succ]
      omega
  have h : Frames J fun x => (phases (k x)).reverse :=
    count.units.expand (v := row) (0,0) advance write
      ((From.fixed _ _ 0).pair (From.fixed _ _ 0)) next out
      ((count.fits.mul 2).mono fun x => by rw [List.length_reverse]; exact size _)
      (fun x => congrArg Prod.snd (up (k x)))
  exact h.rev.congr fun _ => List.reverse_reverse _

variable [Alphabet α]

private theorem sublist (j : ℕ) (f : Word Bool → α) (d : Bool) :
    half ((Fan.names (j+1)).map f) (2^j) d.toNat =
      (Fan.names j).map (fun v => f (v ++ [d])) := by
  rw [binary_names,binary_names,half,List.map_map,List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have small : 2*i+d.toNat < 2^(j+1) := by
    have := List.mem_range.mp hi
    rw [pow_succ];cases d <;> simp <;> omega
  rw [List.getElem?_map,List.getElem?_range small,Option.map_some,Option.getD_some]
  simp only [Function.comp_apply,digits,List.reverse_cons]
  cases d <;> simp [show (2*i+1)/2=i by omega]

private def single (a : α) := initial true a true

private theorem sorted (j : ℕ) (f : Word Bool → α) :
    Section.Runs step (start ((Fan.names j).map f)) (phases j)
      ((Fan.names j).map fun v => single (f v.reverse)) := by
  induction j generalizing f with
  | zero => exact .nil _
  | succ j ih =>
    have go := split ((Fan.names (j+1)).map f) (2^j) (by simp [pow_succ'])
    have even := sublist j f false
    have odd := sublist j f true
    simp only [Bool.toNat_false,Bool.toNat_true] at even odd
    rw [even,odd] at go
    rw [phases]
    refine go.thenDo ?_
    simpa only [Fan.names,List.map_append,List.map_map,Function.comp_def,List.reverse_cons]
      using (ih (fun v => f (v ++ [false]))).pair (ih (fun v => f (v ++ [true])))

theorem permute {f : X → Word Bool → α} (power : Meter J fun x => 2^k x)
    (input : Frames J fun x => (Fan.names (k x)).map (f x)) :
    Frames J fun x => (Fan.names (k x)).map fun u => f x u.reverse := by
  have init : Frames J fun x => start ((Fan.names (k x)).map (f x)) :=
    input.act start (Section.local_apply _) (by simpa [start,Section.apply] using input.fits)
  refine ((Section.run init (clock power) fun x => sorted (k x) (f x)).map Cell.data).congr ?_
  intro x
  rw [List.map_map];rfl

end Shuffle

theorem Frames.ordered [Alphabet α] {f : X → ℕ → α} (power : Meter J fun x => 2^k x)
    (input : Frames J fun x => (Fan.names (k x)).map fun u => f x (number u)) :
    Frames J fun x => (List.range (2^k x)).map (f x) := by
  refine (Shuffle.permute (f := fun x u => f x (number u)) power input).congr ?_
  intro x
  rw [binary_names,List.map_map]
  exact List.map_congr_left fun i hi => by
    simp [number_digits (List.mem_range.mp hi)]

end CellularAutomata.Advice.Unary
