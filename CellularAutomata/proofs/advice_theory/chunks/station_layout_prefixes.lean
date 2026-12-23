import CellularAutomata.proofs.advice_theory.chunks.fans
import CellularAutomata.proofs.advice_theory.chunks.singles

/-!
# Enumerating the records of a station group

Run a binary counter at each length from zero through `G`. The
delimiters count the records, including the empty name. Spread `L`
only across the actual records, not across all lengths at full size.
-/

namespace CellularAutomata.Advice.Unary.StationLayout

open UniformLocal.Pace.Packing

variable {X : Type} {J : ℕ → List X} {g b : X → ℕ}

def records (g : X → ℕ) (x : X) := (Fan.prefixes (g x)).map (x,·)

def name (g : X → ℕ) (i : X × Word Bool) := i.2.take (g i.1)

private theorem names (bits : Meter J g) (power : Meter J fun x => 2^g x)
    (le : ∀ x, g x ≤ b x) (live : ∀ x, 0 < b x)
    (cost : Fits J fun x => 2^g x*(g x*g x+b x)) :
    Frames J fun x => (records g x).flatMap fun i => enclose i.2.reverse := by
  let d (x : X) := g x+1
  have count : Meter J d := bits.add (bits.const 1)
  have len (x) : (indices d x).length = d x := by simp [indices]
  have square : Fits J fun x => g x*g x := cost.mono fun x =>
    (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have work : Fits J fun x => d x*d x :=
    (square.add (bits.fits.add count.fits)).mono fun x => by
      unfold d; rw [Nat.succ_mul,Nat.mul_succ]; omega
  have spread {a : X → ℕ} (h : Meter J a) (room : Fits J fun x => d x*a x) :
      Meter (rows J (indices d)) fun i => a i.1 := by
    refine h.scatter count room len ?_
    intro x i hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    rfl
  have bound := spread bits (work.mono fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _))
  have space := spread power (cost.mono fun x => by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_self _) (live x)))
  let cap (i : X × ℕ) := min i.2 (g i.1)
  have levels : Meter (rows J (indices d)) cap := (count.indices work).min bound
  have powers := levels.pow space fun i =>
    (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans (Nat.le_succ _)
  have budget : Fits (rows J (indices d)) fun i => 2^cap i*cap i := by
    rw [Fits.rows]
    refine cost.mono fun x => ?_
    calc
      _ ≤ ((indices d x).map (fun _ => 2^g x*g x)).sum := by
        apply List.sum_le_sum
        intro i hi
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (min_le_right ..)) (min_le_right ..)
      _ = 2^g x*(g x*g x+g x) := by
        rw [List.map_const',List.sum_replicate,smul_eq_mul,len]
        unfold d; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (le x) _)
  have printed := (levels.names powers budget).join (by simpa only [len] using count)
  refine printed.congr fun x => ?_
  simp only [indices,records,Fan.prefixes,List.flatMap_map,List.flatMap_assoc,d]
  refine List.flatMap_congr fun i hi => ?_
  simp only [cap,min_eq_left (Nat.le_of_lt_succ (List.mem_range.mp hi))]

structure Copies (J : ℕ → List X) (g : X → ℕ) (v : X → Word Bool) : Prop where
  bits : Meter J g
  word : Frames J v
  short : ∀ x, (v x).length ≤ g x
  cost : Fits J fun x => g x*g x

theorem enumerate (bits : Meter J g) (storage : Meter J b) (power : Meter J fun x => 2^g x)
    (le : ∀ x, g x ≤ b x) (live : ∀ x, 0 < b x)
    (cost : Fits J fun x => 2^g x*(g x*g x+b x)) :
    (Meter J fun x => (records g x).length) ∧
    (Meter (rows J (records g)) fun i => b i.1) ∧
    Copies (rows J (records g)) (fun i => g i.1) (name g) := by
  have tape := names bits power le live cost
  have count : Meter J fun x => (records g x).length := by
    refine (tape.filterMap fun a => if a.isSome then none else some ()).congr fun x => ?_
    simp [List.filterMap_flatMap,enclose,List.filterMap_map,← List.map_eq_flatMap,List.map_const']
  have room {a : X → ℕ} (small : ∀ x, a x ≤ g x*g x+b x) :
      Fits J fun x => (records g x).length*a x := (cost.mul 2).mono fun x => by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by simpa [records] using Fan.count_prefixes (g x)) (small x)
  have spread {a : X → ℕ} (h : Meter J a) (small : ∀ x, a x ≤ g x*g x+b x) :
      Meter (rows J (records g)) fun i => a i.1 := by
    refine h.scatter count (room small) (fun _ => rfl) ?_
    intro x i hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    rfl
  have width := spread bits fun x => (le x).trans (Nat.le_add_left ..)
  have backwards : Frames (rows J (records g)) fun i => i.2.reverse := Frames.split tape
  have keys : Frames (rows J (records g)) Prod.snd :=
    backwards.rev.congr fun _ => List.reverse_reverse _
  refine ⟨count,spread storage (fun _ => Nat.le_add_left ..),width,keys.take width,
    fun _ => List.length_take_le ..,?_⟩
  rw [Fits.rows]
  simpa [records,List.map_map,Function.comp_def,List.map_const'] using
    (room (a := fun x => g x*g x) fun _ => Nat.le_add_right ..)

end CellularAutomata.Advice.Unary.StationLayout
