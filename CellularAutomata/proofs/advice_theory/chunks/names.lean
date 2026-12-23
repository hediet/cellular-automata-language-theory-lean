import CellularAutomata.proofs.advice_theory.chunks.groups
import CellularAutomata.proofs.uniform_local.packing.fan
import CellularAutomata.proofs.uniform_local.packing.serial

/-!
# Printing binary branches

The order of the leaves matters. Print a low-bit-first counter and
reverse each name separately. This costs a traversal in each direction
per printed name, including the delimiter for a zero-bit name.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

theorem binary_names (k : ℕ) :
    Fan.names k = (List.range (2^k)).map (fun j => (digits k j).reverse) := by
  have append (u : Word Bool) (b : Bool) :
      number (u ++ [b]) = number u + 2^u.length*b.toNat := by
    induction u with
    | nil => simp [number]
    | cons a u ih => rw [List.cons_append,number,ih,number,List.length_cons,pow_succ];ring
  induction k with
  | zero => rfl
  | succ k ih =>
    have last (b : Bool) (i : ℕ) (lt : i < 2^k) :
        digits (k+1) (i+2^k*b.toNat) = digits k i ++ [b] := by
      have h := digits_number (digits k i ++ [b])
      rwa [append,number_digits lt,List.length_append,digits_length,List.length_singleton] at h
    rw [Fan.names,ih,pow_succ,mul_two,List.range_add,List.map_append,
      List.map_map,List.map_map,List.map_map]
    congr 1
    · exact List.map_congr_left fun i hi => by
        simpa using (congrArg List.reverse (last false i (List.mem_range.mp hi))).symm
    exact List.map_congr_left fun i hi => by
      simpa [Nat.add_comm i] using (congrArg List.reverse (last true i (List.mem_range.mp hi))).symm

namespace Names

private inductive Action
  | load | print | add | back
  deriving DecidableEq, Fintype, Inhabited

private abbrev State := Bool × Word Bool × Word Bool

private def step (s : State) : Action → State
  | .load => (true,false :: s.2.1,[])
  | .print => (true,s.2)
  | .add =>
    let b := s.2.1.head?.getD false
    (s.1 && b,s.2.1.tail,(s.1 != b) :: s.2.2)
  | .back => (true,s.2.2.head?.getD false :: s.2.1,s.2.2.tail)

private def emit (s : State) : Action → Word (Option Bool)
  | .print => enclose s.2.1
  | _ => []

private def row (s : State) (p : ℕ) := (s.1,tape s.2.1 p,tape s.2.2 p)

private theorem next (a : Action) : Local row (fun s => row (step s a)) := by
  have input := From.input (fun _ => 0) row
  have l : Local row (fun s => tape s.2.1) := input.map fun z => z.2.1
  have r : Local row (fun s => tape s.2.2) := input.map fun z => z.2.2
  have c := (input.map Prod.fst |>.root).pair (l.top.map (·.getD false))
  cases a with
  | load => exact (From.const true).pair ((l.push (.const false)).pair .empty)
  | print => exact (From.const true).pair (l.pair r)
  | add =>
    exact (c.map fun z => z.1 && z.2).pair
      (l.pop.pair (r.push (c.map fun z => z.1 != z.2)))
  | back => exact (From.const true).pair ((l.push (r.top.map (·.getD false))).pair r.pop)

private theorem read (a : Action) : Local row (fun s => tape (emit s a)) := by
  cases a with
  | print => exact ((From.input _ row).map (fun z => z.2.1)).enclose
  | _ => exact .empty

private abbrev run := Press.run step emit

private theorem carry (k i : ℕ) (c : Bool) (v : Word Bool) :
    ∃ b, run (c,digits k i,v) (List.replicate k .add) =
      ((b,[],(digits k (i+c.toNat)).reverse ++ v),[]) := by
  induction k generalizing i c v with
  | zero => exact ⟨c,rfl⟩
  | succ k ih =>
    let d := decide (i%2 = 1)
    have lo : decide ((i+c.toNat)%2 = 1) = (c != d) := by
      cases c <;> by_cases e : i%2 = 1 <;> simp [d,e] <;> omega
    have hi : (i+c.toNat)/2 = i/2+(c && d).toNat := by
      cases c <;> by_cases e : i%2 = 1 <;> simp [d,e] <;> omega
    obtain ⟨b,h⟩ := ih (i/2) (c && d) ((c != d) :: v)
    refine ⟨b,?_⟩
    rw [List.replicate_succ,digits,digits,lo,hi,List.reverse_cons,List.append_assoc]
    exact h

private theorem rewind (u v : Word Bool) (c : Bool) :
    run (c,v,u) (List.replicate u.length .back) =
      ((if u = [] then c else true,u.reverse ++ v,[]),[]) := by
  induction u generalizing v c with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons,List.replicate_succ]
    simp [run,Press.run,emit,step,ih (a :: v) true,List.append_assoc] at *

private def cycle (k : ℕ) : Word Action :=
  .print :: (List.replicate k .add ++ List.replicate k .back)

private theorem single (k i : ℕ) :
    run (true,digits k i,[]) (cycle k) =
      ((true,digits k (i+1),[]),enclose (digits k i)) := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨b,inc⟩ := carry (k+1) i true []
    have endAt := rewind (digits (k+1) (i+1)).reverse [] b
    rw [List.length_reverse,digits_length,List.reverse_reverse,List.append_nil,
      ite_eq_right (List.ne_nil_of_length_pos (by simp [digits_length]))] at endAt
    simp only [Bool.toNat_true,List.append_nil,run] at inc endAt
    simp only [run,cycle,Press.run,step,emit,Press.append,inc,endAt,List.append_nil]

private theorem cycles (k m i : ℕ) :
    (run (true,digits k i,[]) (List.replicate m (cycle k)).flatten).2 =
      (List.range' i m).flatMap (fun j => enclose (digits k j)) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,run,Press.append,← run,single]
    exact (congrArg (enclose (digits k i) ++ ·) (ih (i+1))).trans
      (by rw [List.range'_succ,List.flatMap_cons])

private theorem load (k : ℕ) :
    run (true,[],[]) (List.replicate k .load) = ((true,digits k 0,[]),[]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_add,run,Press.append,← run,ih]
    rfl

end Names

open Names in
theorem Meter.names {X : Type} {J : ℕ → List X} {k : X → ℕ}
    (bits : Meter J k) (power : Meter J fun x => 2^k x)
    (size : Fits J fun x => 2^k x*k x) :
    Frames J fun x => (Fan.names (k x)).flatMap fun u => enclose u.reverse := by
  have clock : Frames J fun x => cycle (k x) :=
    (bits.units.const [Action.print]).append
      ((bits.fill Action.add).append (bits.fill Action.back))
  have cost : Fits J fun x => 2^k x*(cycle (k x)).length :=
    ((size.mul 2).add power.fits).mono fun x => by
      simp [cycle,Nat.mul_add]; omega
  refine ((bits.fill Action.load).append (clock.copies power cost)).expand
    (v := row) (true,[],[]) step emit ((From.const true).pair (From.pair .empty .empty))
    next read ?_ ?_
  · exact (size.add power.fits).mono fun x => by
      rw [List.length_flatMap]
      have eq := List.map_congr_left (l := Fan.names (k x))
        (f := fun u => (enclose u.reverse).length) (g := fun _ => k x + 1)
        (fun u hu => by simp [Fan.mem.mp hu])
      simp only [eq,List.map_const',Fan.length,List.sum_replicate,smul_eq_mul,Nat.mul_succ]
      exact le_rfl
  intro x
  rw [Press.append,← Names.run,load]
  change [] ++ (Names.run (true,digits (k x) 0,[]) _).2 = _
  rw [List.nil_append,Names.cycles,binary_names,List.range_eq_range',List.flatMap_map]
  simp only [List.reverse_reverse]

end CellularAutomata.Advice.Unary
