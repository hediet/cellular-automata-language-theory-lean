import CellularAutomata.proofs.advice_theory.chunks.tallies

/-!
# Dyadic record sizes

Given a printed upper bound, run the clock only as far as the
requested power of two. The exponent is a countdown, not a part of
the finite control.
-/

namespace CellularAutomata.Advice.Unary.Meter

variable {X : Type} {J : ℕ → List X} {d k : X → ℕ}

private abbrev State := ℕ × ℕ × ℕ

private def tick (s : State) (run : Bool) : State :=
  if !run then (s.1+1,s.2)
  else if s.1 = 0 then s
  else if s.2.2 = 0 then (s.1-1,s.2.1+1,s.2.1)
  else (s.1,s.2.1+1,s.2.2-1)

private def row (s : State) (p : ℕ) :=
  (segment s.1 p,segment s.2.1 p,segment s.2.2 p)

private theorem advance (run : Bool) : Local row (fun s => row (tick s run)) := by
  have h := From.input (fun _ => 0) row
  have a : Local row (fun s => segment s.1) := h.map Prod.fst
  have b : Local row (fun s => segment s.2.1) := h.map fun z => z.2.1
  have c : Local row (fun s => segment s.2.2) := h.map fun z => z.2.2
  cases run
  · exact (a.increase 1).pair (b.pair c)
  refine (From.branch a.root (From.branch c.root
    (a.pair ((b.increase 1).pair (c.decrease 1)))
    ((a.decrease 1).pair ((b.increase 1).pair b))) h).congr ?_
  intro s p
  rcases Nat.eq_zero_or_pos s.1 with z|pos
  · simp [tick,row,segment,z]
  rcases Nat.eq_zero_or_pos s.2.2 with z|more
  · simp [tick,row,segment,pos.ne',pos,z]
  simp [tick,row,segment,pos.ne',pos,more.ne',more]

private def count (n : ℕ) := List.replicate n true

private theorem double (r a j : ℕ) :
    (count (j+1)).foldl tick (r+1,a,j) = (r,a+j+1,a+j) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [count,List.replicate_succ,List.foldl_cons]
    change (count (j+1)).foldl tick (r+1,a+1,j) = _
    rw [ih,Nat.add_right_comm a 1 j,Nat.add_assoc a j 1]

private theorem reached (k r : ℕ) :
    (count (2^k-1)).foldl tick (r+k,1,0) = (r,2^k,2^k-1) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have pos : 0 < 2^k := by positivity
    have split : 2^(k+1)-1 = 2^k-1+(2^k-1+1) := by rw [pow_succ]; omega
    rw [split,count,List.replicate_add,List.foldl_append,
      show r+(k+1) = r+1+k by omega,← count,ih,← count,double,pow_succ]
    congr 1
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem pow (bits : Meter J k) (space : Meter J d)
    (limit : ∀ x, 2^k x ≤ d x+1) : Meter J fun x => 2^k x := by
  have cost := (space.add (space.const 1)).fits.mono limit
  refine ((bits.fill false).append (space.fill true)).scan (v := row) (0,1,0) tick
    (fun s => List.replicate s.2.1 ()) ((From.fixed _ _ _).pair
    ((From.fixed _ _ _).pair (From.fixed _ _ _))) advance
    ((From.input _ row).map (fun z => z.2.1) |>.units) (by simpa using cost) ?_
  intro x
  have load (n) : (List.replicate n false).foldl tick (0,1,0) = (n,1,0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_add,List.foldl_append,ih]; rfl
  have wait (s : State) (z : s.1 = 0) (n) : (count n).foldl tick s = s := by
    induction n with
    | zero => rfl
    | succ n ih => simp [count,List.replicate_succ,tick,z] at ih ⊢; exact ih
  have h := limit x
  obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le (by omega : 2^k x-1 ≤ d x)
  have done := reached (k x) 0
  rw [zero_add] at done
  rw [List.foldl_append,load,eq,List.replicate_add,List.foldl_append,← count,done,← count,
    wait _ rfl]

end CellularAutomata.Advice.Unary.Meter
