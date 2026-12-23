import CellularAutomata.proofs.advice_theory.chunks.dump

/-!
# Variable-length output for a scan of a finite tape

The scan can keep auxiliary tracks. Each input letter changes the
tracks by a local circuit and exposes a finite output tape. Charge
one tick per input and one per output, even if the rates vary.
-/

namespace CellularAutomata.Advice.Unary

variable {A B X Q : Type}

def Short (w : ℕ → Word A) := ∃ C, ∀ b, (w b).length ≤ C*(b+1)

theorem Printable.short {w : ℕ → Word A} (h : Printable w) : Short w := by
  obtain ⟨k,Q,_,a,d,r,ok⟩ := h
  refine ⟨k+1,fun b => ?_⟩
  let u (t) := (line d)^[t] (a ∘ segment b)
  have same (t p q : ℕ) (hp : b+t < p) (hq : b+t < q) : u t p = u t q := by
    induction t generalizing p q with
    | zero => simp [u,segment,show ¬p < b by omega,show ¬q < b by omega]
    | succ t ih =>
      obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      rw [show u (t+1) = line d (u t) from Function.iterate_succ_apply' ..]
      rw [line,line,ih p q (by omega) (by omega),ih (p+1) (q+1) (by omega) (by omega),
        ih (p+2) (q+2) (by omega) (by omega)]
  by_contra! long
  let j := (k+1)*(b+1)
  have past : b+k*(b+1) < j := by unfold j; rw [Nat.succ_mul]; omega
  have eq : tape (w b) j = tape (w b) (w b).length := by
    have printed := ok b (k*(b+1)) le_rfl
    dsimp only at printed
    rw [← printed]
    exact congrArg r (same _ _ _ past (past.trans long))
  simp [tape,j,List.getElem?_eq_getElem long] at eq

namespace Press

variable (step : X → A → X) (emit : X → A → Word B)

def run : X → Word A → X × Word B
  | x,[] => (x,[])
  | x,i :: l =>
    let endAt := run (step x i) l
    (endAt.1,emit x i ++ endAt.2)

theorem append (x : X) (l r : Word A) :
    run step emit x (l ++ r) =
      let first := run step emit x l
      let second := run step emit first.1 r
      (second.1,first.2 ++ second.2) := by
  induction l generalizing x <;> simp_all [run]

private structure State (X A B : Type) where
  mode : X
  input : Word A
  rest : Word B
  out : Word B

private def advance (s : State X A B) : State X A B :=
  match s.rest with
  | i :: r => {s with rest := r,out := i :: s.out}
  | [] => match s.input with
    | [] => s
    | i :: l => ⟨step s.mode i,l,emit s.mode i,s.out⟩

private theorem drain (x : X) (l : Word A) (r u : Word B) :
    (advance step emit)^[r.length] ⟨x,l,r,u⟩ = ⟨x,l,[],r.reverse ++ u⟩ := by
  induction r generalizing u with
  | nil => rfl
  | cons a r ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    simpa [advance] using ih (a :: u)

private theorem finished (x : X) (l : Word A) (u : Word B) (t : ℕ)
    (time : l.length + (run step emit x l).2.length ≤ t) :
    (advance step emit)^[t] ⟨x,l,[],u⟩ =
      ⟨(run step emit x l).1,[],[],(run step emit x l).2.reverse ++ u⟩ := by
  induction l generalizing x u t with
  | nil => exact Function.iterate_fixed (by rfl) _
  | cons a l ih =>
    simp only [run,List.length_append,List.length_cons] at time
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le
      (show (emit x a).length+1 ≤ t by omega)
    rw [hj,Nat.add_comm,Function.iterate_add_apply,Function.iterate_succ_apply]
    change (advance step emit)^[j]
      ((advance step emit)^[ _ ] ⟨step x a,l,emit x a,u⟩) = _
    rw [drain,ih _ _ j (by omega)]
    simp [run]

private def view (v : X → ℕ → Q) (s : State X A B) (p : ℕ) :=
  (v s.mode p,tape s.input p,tape s.rest p,tape s.out p)

variable [Alphabet Q] [Alphabet A] [Alphabet B] {v : X → ℕ → Q}
    (next : ∀ a, Local v (fun x => v (step x a)))
    (write : ∀ a, Local v (fun x => tape (emit x a)))

include next write in
private theorem local_step :
    Local (view v) (view v ∘ advance step emit) := by
  let row := view (A := A) (B := B) v
  have input := From.input (fun _ => 0) row
  have mode : Local row (fun s => v s.mode) := input.map Prod.fst
  have raw : Local row (fun s => tape s.input) := input.map fun z => z.2.1
  have rest : Local row (fun s => tape s.rest) := input.map fun z => z.2.2.1
  have out : Local row (fun s => tape s.out) := input.map fun z => z.2.2.2
  let load (a : Option A) (s : State X A B) :=
    a.elim s fun i => ⟨step s.mode i,s.input.tail,emit s.mode i,s.out⟩
  have first (a : Option A) : Local row (view v ∘ load a) := by
    cases a with
    | none => exact input
    | some a =>
      exact (Local.trans mode ((next a).specialize State.mode)).pair
        (raw.pop.pair ((Local.trans mode ((write a).specialize State.mode)).pair out))
  have go := From.select (f := fun i => view v ∘ load i) first raw.top
  let take (b : Option B) (s : State X A B) :=
    b.elim (load s.input.head? s) fun i => {s with rest := s.rest.tail,out := i :: s.out}
  have second (b : Option B) : Local row (view v ∘ take b) := by
    cases b with
    | none => exact go
    | some b => exact mode.pair (raw.pair (rest.pop.pair (out.push (.const b))))
  refine (From.select (f := fun i => view v ∘ take i) second rest.top).congr ?_
  rintro ⟨x,l,r,u⟩ _
  cases r <;> cases l <;> rfl

include next write in
theorem print {w : ℕ → Word A} (h : Printable w) (init : ℕ → X) (start : Built (v ∘ init))
    (cost : Short fun b => (run step emit (init b) (w b)).2) :
    Printable fun b => (run step emit (init b) (w b)).2 := by
  obtain ⟨C,small⟩ := h.short
  obtain ⟨D,bound⟩ := cost
  let before (b : ℕ) : State X A B := ⟨init b,w b,[],[]⟩
  let after (b : ℕ) : State X A B :=
    ⟨(run step emit (init b) (w b)).1,[],[],(run step emit (init b) (w b)).2.reverse⟩
  have done (b t) (time : (C+D)*(b+1) ≤ t) :
      (advance step emit)^[t] (before b) = after b := by
    rw [Nat.add_mul] at time
    simpa only [before,after,List.append_nil] using
      finished step emit (init b) (w b) [] t ((Nat.add_le_add (small b) (bound b)).trans time)
  have empty : Built (fun _ => tape ([] : Word B)) :=
    (From.const none).congr fun _ _ => by simp [tape]
  have start' : Built (view v ∘ before) := start.pair (From.pair h (empty.pair empty))
  have rev : Printable fun b => (run step emit (init b) (w b)).2.reverse :=
    (Built.loop start' (local_step step emit next write) _ done).map fun c => c.2.2.2
  simpa only [List.reverse_reverse] using rev.reverse D fun b => by
    rw [List.length_reverse]
    exact bound b

end Press

end CellularAutomata.Advice.Unary
