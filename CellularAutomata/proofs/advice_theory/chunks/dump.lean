import CellularAutomata.proofs.advice_theory.chunks.ages

/-!
# Writing successive prefixes of a local track to a compact tape

The main clock pauses during each copy. Use a separate countdown and
a shifting copy of the data, so the next clock update still sees the
entire old row. Durations may be zero.
-/

namespace CellularAutomata.Advice.Unary

variable {A Q : Type}

theorem Printable.map {w : ℕ → Word A} (h : Printable w) (g : A → Q) :
    Printable (fun b => (w b).map g) :=
  (From.map h (Option.map g)).congr fun _ _ => by simp [tape]

theorem Printable.reverse [Alphabet A] {w : ℕ → Word A} (h : Printable w) (k : ℕ)
    (size : ∀ b, (w b).length ≤ k*(b+1)) : Printable (fun b => (w b).reverse) := by
  have step (z : A) : Local tape (fun l => tape (z :: l)) :=
    (From.input _ tape).push (.const z)
  have start : Built (fun _ => tape ([] : Word A)) :=
    (From.const none).congr fun _ _ => by simp [tape]
  have done := Built.fold [] (fun l z => z :: l) h start step k size
  have eq (l v : Word A) : l.foldl (fun u z => z :: u) v = l.reverse ++ v := by
    induction l generalizing v <;> simp_all
  exact done.congr fun _ _ => by simp [eq]

namespace Clock

variable (d : ℕ → ℕ) (letters : ℕ → ℕ → A)

def gather : ℕ → Word A
  | 0 => []
  | n+1 => gather n ++ (List.range (d (n+1))).map (letters n)

theorem gather_length (n : ℕ) :
    (gather d letters n).length + d 0 = ∑ i ∈ Finset.range (n+1), d i := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    rw [gather,List.length_append,List.length_map,List.length_range,Finset.sum_range_succ _ (n+1)]
    omega

private structure Buffer (A : Type) where
  ticks : ℕ
  date : ℕ
  left : ℕ
  data : ℕ → A
  out : Word A

private def write (x : Buffer A) : Buffer A :=
  if 0 < x.left then
    {x with left := x.left-1,data := fun p => x.data (p+1),out := x.data 0 :: x.out}
  else if 0 < x.ticks then
    ⟨x.ticks-1,x.date+1,d (x.date+1),letters x.date,x.out⟩
  else x

private theorem copy (j n k : ℕ) (l : Word A) (u : ℕ → A) :
    (write d letters)^[k] ⟨j,n,k,u,l⟩ =
      ⟨j,n,0,fun p => u (p+k),((List.range k).map u).reverse ++ l⟩ := by
  induction k generalizing l u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [write,Nat.zero_lt_succ,ite_true,Nat.add_sub_cancel]
    rw [ih,List.range_succ_eq_map]
    simp [List.map_map,Function.comp_def,Nat.add_assoc]

variable [Alphabet A] [Alphabet Q] {d letters} {v : ℕ → ℕ → Q}

private def view (v : ℕ → ℕ → Q) (b : Buffer A) (p : ℕ) :=
  (segment b.ticks p,v b.date p,segment b.left p,b.data p,tape b.out p)

private theorem runOne (clk : Clock v) (len : Local v (fun t => segment (d (t+1))))
    (data : Local v letters) : Local (view (A := A) v) (view v ∘ write d letters) := by
  let a := view (A := A) v
  have input := From.input (fun _ => 0) a
  have timer : Local a (fun b => segment b.ticks) := input.map Prod.fst
  have time : Local a (fun b => v b.date) := input.map fun z => z.2.1
  have left : Local a (fun b => segment b.left) := input.map fun z => z.2.2.1
  have lineData : Local a Buffer.data := input.map fun z => z.2.2.2.1
  have result : Local a (fun b => tape b.out) := input.map fun z => z.2.2.2.2
  have take := timer.pair (time.pair ((left.decrease 1).pair
    (lineData.right.pair (result.push lineData.root))))
  have next := (timer.decrease 1).pair
    ((Local.trans time (clk.tick.specialize Buffer.date)).pair
      ((Local.trans time (len.specialize Buffer.date)).pair
        ((Local.trans time (data.specialize Buffer.date)).pair result)))
  refine (From.branch (b := fun b => segment b.left 0) left.root take
    (From.branch (b := fun b => segment b.ticks 0) timer.root next input)).congr ?_
  intro x p
  by_cases active : 0 < x.left
  · simp only [segment,decide_eq_true_eq,ite_eq_left active,write,Function.comp_apply]
    rfl
  by_cases more : 0 < x.ticks <;>
    simp only [segment,decide_eq_true_eq,write,active,more,ite_true,ite_false,
      Function.comp_apply] <;> rfl

theorem dump (clk : Clock v) (len : Local v (fun t => segment (d (t+1))))
    (data : Local v letters) (C : ℕ)
    (bound : ∀ N, ∑ i ∈ Finset.range (N+1), d i ≤ C*(N+1)) :
    Printable (fun b => gather d letters (4*b-1)) := by
  let init (N) : Buffer A := ⟨N,0,0,fun _ => default,[]⟩
  have run (n j : ℕ) : ∃ u,
      (write d letters)^[n+(gather d letters n).length] (init (n+j)) =
        ⟨j,n,0,u,(gather d letters n).reverse⟩ := by
    induction n generalizing j with
    | zero => exact ⟨fun _ => default,by simp [gather,init]⟩
    | succ n ih =>
      obtain ⟨u,done⟩ := ih (j+1)
      rw [gather,List.length_append,List.length_map,List.length_range,
        show n+1+((gather d letters n).length+d (n+1)) =
          d (n+1)+1+(n+(gather d letters n).length) by omega,
        show n+1+j = n+(j+1) by omega,Function.iterate_add_apply,done,Function.iterate_succ_apply]
      simp only [write,lt_self_iff_false,ite_false,Nat.zero_lt_succ,ite_true,Nat.add_sub_cancel,
        List.reverse_append]
      rw [copy]
      exact ⟨_,rfl⟩
  let count (b) := 4*b-1
  have small (b) :
      count b + (gather d letters (count b)).length ≤ (1+C)*4*(b+1) := by
    have h := (gather_length d letters (count b)).le.trans ((bound _).trans
      (Nat.mul_le_mul_left C (by unfold count; omega : count b+1 ≤ 4*(b+1))))
    rw [Nat.mul_assoc,Nat.add_mul,one_mul]
    unfold count at *
    omega
  choose u done using fun b => run (count b) 0
  simp only [Nat.add_zero] at done
  let final (b) : Buffer A := ⟨0,count b,0,u b,(gather d letters (count b)).reverse⟩
  have finish (b t) (le : (1+C)*4*(b+1) ≤ t) :
      (write d letters)^[t] (init (count b)) = final b := by
    have stay : write d letters (final b) = final b := by simp [write,final]
    rw [← Nat.sub_add_cancel ((small b).trans le),Function.iterate_add_apply,done b]
    exact Function.iterate_fixed stay _
  have empty : Built (fun _ => tape ([] : Word A)) :=
    (From.const none).congr fun _ _ => by simp [tape]
  have start : Built (view v ∘ (init ∘ count)) :=
    Built.horizon.pair (clk.start.pair ((Built.fixed 0).pair ((From.const default).pair empty)))
  have rev : Printable (fun b => (gather d letters (count b)).reverse) :=
    (Built.loop start (runOne clk len data) _ finish).map fun c => c.2.2.2.2
  simpa only [List.reverse_reverse,count] using
    rev.reverse ((1+C)*4) (fun b => by rw [List.length_reverse]; exact (Nat.le_add_left ..).trans (small b))

end Clock
end CellularAutomata.Advice.Unary
