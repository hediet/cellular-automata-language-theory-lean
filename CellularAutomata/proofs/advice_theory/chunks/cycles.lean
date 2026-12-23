import CellularAutomata.proofs.advice_theory.chunks.circuit

/-!
# Running a circuit repeatedly

The first timer waits for the input tracks to be stable. An inner
cycle holds the simulated row still while its successor settles.
No signal from the far end of a work tape is required.
-/

namespace CellularAutomata.Advice.Unary

variable {X A B C Q : Type}

private abbrev Timer (k : ℕ) := Fin (k+1) × Bool × Bool

private def count (k : ℕ) : Rule (Timer k) (Timer k) := fun a _ c r =>
  if h : a.1.val < k then (⟨a.1.val+1,Nat.succ_lt_succ h⟩,c.2)
  else (0,r.2.1,!a.2.1)

private theorem timer (k b t p : ℕ) :
    ((line (count k))^[t] (fun q => (0,segment b q,false)) p).2.2 =
      decide ((k+1)*(b+1) ≤ t) := by
  let u (n : ℕ) := (line (count k))^[n] (fun q => (0,segment b q,false))
  have block (j : ℕ) (start : ∀ p, u ((k+1)*j) p = (0,segment b (p+j),decide (b < j)))
      (i : ℕ) (le : i ≤ k) (p : ℕ) :
      u ((k+1)*j+i) p = (⟨i,Nat.lt_succ_of_le le⟩,segment b (p+j),decide (b < j)) := by
    induction i generalizing p with
    | zero => exact start p
    | succ i ih =>
      have prev := ih (by omega)
      rw [← Nat.add_assoc,show u (_+i+1) = line (count k) (u ((k+1)*j+i)) from
        Function.iterate_succ_apply' ..]
      cases p <;> simp [line,count,prev,show i < k from le]
  have start (j p : ℕ) : u ((k+1)*j) p = (0,segment b (p+j),decide (b < j)) := by
    induction j generalizing p with
    | zero => simp [u]
    | succ j ih =>
      have prev := block j ih k le_rfl
      rw [Nat.mul_succ,← Nat.add_assoc,show u (_+k+1) = line (count k) (u ((k+1)*j+k)) from
        Function.iterate_succ_apply' ..]
      have flip : decide (j < b) = !decide (b ≤ j) := by
        by_cases lt : j < b <;> simp [lt,show b ≤ j ↔ ¬ j < b by omega]
      cases p <;> simp [line,count,prev,segment,Nat.add_assoc,Nat.add_comm 1 j,
        show 2+j = 1+(j+1) by omega,flip]
  let j := t/(k+1)
  let i := t%(k+1)
  have eq : (k+1)*j+i = t := Nat.div_add_mod _ _
  have m := block j (start j) i (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) p
  rw [eq] at m
  change (u t p).2.2 = _
  rw [m,decide_eq_decide]
  exact (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).trans (by rw [Nat.mul_comm])

theorem From.seq {s : X → ℕ} {v : X → ℕ → A} {w : X → ℕ → B} {y : X → ℕ → C}
    (h : From s v w) (g : From s w y) (mark : A → Bool)
    (size : ∀ x p, mark (v x p) = segment (s x) p) : From s v y := by
  obtain ⟨k,Q,_,a,d,r,ok⟩ := h
  obtain ⟨l,R,_,b,e,u,good⟩ := g
  let S := Timer k × Q × R
  let load (z : A) : S := ((0,mark z,false),a z,default)
  let step : Rule S S := fun root left c right =>
    (count k root.1 (left.map Prod.fst) c.1 right.1,
     d root.2.1 (left.map (fun z => z.2.1)) c.2.1 right.2.1,
     if root.1.2.2 then
       e root.2.2 (left.map (fun z => z.2.2)) c.2.2 right.2.2
     else b (r (d root.2.1 (left.map (fun z => z.2.1)) c.2.1 right.2.1)))
  refine ⟨k+1+l,S,inferInstance,load,step,fun z => u z.2.2,fun x t le => ?_⟩
  let start := (k+1)*(s x+1)
  let run (n) := (line step)^[n] (load ∘ v x)
  have advance (n) : run (n+1) = line step (run n) := Function.iterate_succ_apply' ..
  have first (n p) :
      (run n p).1 = (line (count k))^[n] (fun q => (0,segment (s x) q,false)) p ∧
      (run n p).2.1 = (line d)^[n] (a ∘ v x) p := by
    induction n generalizing p with
    | zero => simp [run,load,size]
    | succ n ih =>
      rw [advance]
      cases p <;> simp [Function.iterate_succ_apply',line,step,(ih _).1,(ih _).2]
  have go (n) : (run n 0).1.2.2 = decide (start ≤ n) := by
    rw [(first ..).1,timer]
  have init (p) : (run start p).2.2 = b (w x p) := by
    have enough : k*(s x+1) ≤ start := Nat.mul_le_mul_right _ (by omega)
    have same : r (run start p).2.1 = w x p :=
      (congrArg r (first ..).2).trans (congrFun (ok x _ enough) p)
    rw [← same]
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by unfold start; positivity : start ≠ 0)
    have off : (run i 0).1.2.2 = false := by rw [go,decide_eq_false (by omega)]
    rw [hi,advance]
    cases p <;> simp [line,step,off]
  have second (n p) : (run (start+n) p).2.2 = (line e)^[n] (b ∘ w x) p := by
    induction n generalizing p with
    | zero => exact init p
    | succ n ih =>
      have on : (run (start+n) 0).1.2.2 = true := by rw [go,decide_eq_true (by omega)]
      rw [← Nat.add_assoc,advance]
      cases p <;> simp [line,step,on,Function.iterate_succ_apply',ih]
  rw [Nat.add_mul] at le
  change start+_ ≤ t at le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega : start ≤ t)
  funext p
  change u (run (start+n) p).2.2 = _
  rw [second]
  exact congrFun (good x _ (by omega : l*(s x+1) ≤ n)) p

theorem Built.thenRun {w : ℕ → ℕ → A} {y : ℕ → ℕ → B} (h : Built w)
    (g : From id w y) : Built y := h.seq g id (fun _ _ => rfl)

theorem Local.trans {v : X → ℕ → A} {w : X → ℕ → B} {y : X → ℕ → C}
    (h : Local v w) (g : Local w y) : Local v y :=
  h.seq g (fun _ => false) (fun _ _ => by simp [segment])

theorem From.specialize {Y : Type} {s : X → ℕ} {v : X → ℕ → A} {w : X → ℕ → B}
    (h : From s v w) (g : Y → X) : From (s ∘ g) (v ∘ g) (w ∘ g) := by
  obtain ⟨k,Q,_,a,d,r,ok⟩ := h
  exact ⟨k,Q,inferInstance,a,d,r,fun y => ok (g y)⟩

theorem Built.feed {v : ℕ → ℕ → A} {w : ℕ → ℕ → B} (h : Built v)
    (g : Local v w) : Built w := by
  obtain ⟨k,Q,_,a,d,r,ok⟩ := g
  exact h.thenRun ⟨k,Q,inferInstance,a,d,r,fun x t le => ok x t
    ((Nat.mul_le_mul_left k (Nat.le_add_left 1 (id x))).trans le)⟩

private abbrev Latch (k : ℕ) (A Q : Type) := Fin (k+1) × A × Q

private def latch (k : ℕ) (a : A → Q) (d : Rule Q Q) (r : Q → A) :
    Rule (Latch k A Q) (Latch k A Q) := fun root left c right =>
  if h : root.1.val < k then
    (⟨root.1.val+1,Nat.succ_lt_succ h⟩,c.2.1,d root.2.2 (left.map fun z => z.2.2) c.2.2 right.2.2)
  else (0,r c.2.2,a (r c.2.2))

theorem Built.loop [Alphabet A] {row : X → ℕ → A} {init finish : ℕ → X} {f : X → X}
    (input : Built (row ∘ init)) (round : Local row (row ∘ f)) (k : ℕ)
    (done : ∀ b t, k*(b+1) ≤ t → f^[t] (init b) = finish b) : Built (row ∘ finish) := by
  obtain ⟨l,Q,_,a,d,r,ok⟩ := round
  let S := Latch l A Q
  let load (z : A) : S := (0,z,a z)
  let step := line (latch l a d r)
  refine input.thenRun ⟨(l+1)*k,S,inferInstance,load,latch l a d r,fun z => z.2.1,
    fun b t le => ?_⟩
  let run (n) := step^[n] (load ∘ row (init b))
  have advance (n) : run (n+1) = step (run n) := Function.iterate_succ_apply' ..
  let frame (x : X) (i : Fin (l+1)) (p) : S :=
    (i,row x p,(line d)^[i.val] (a ∘ row x) p)
  have block (j : ℕ) (start : run ((l+1)*j) = frame (f^[j] (init b)) 0)
      (i : ℕ) (hi : i ≤ l) : run ((l+1)*j+i) =
        frame (f^[j] (init b)) ⟨i,Nat.lt_succ_of_le hi⟩ := by
    induction i with
    | zero => exact start
    | succ i ih =>
      rw [← Nat.add_assoc,advance,ih (by omega)]
      funext p
      cases p <;> simp [step,line,latch,frame,show i < l from hi,Function.iterate_succ_apply']
  have start (j) : run ((l+1)*j) = frame (f^[j] (init b)) 0 := by
    induction j with
    | zero => simp [run,load,frame,Function.comp_def]
    | succ j ih =>
      have same (p) : r ((line d)^[l] (a ∘ row (f^[j] (init b))) p) =
          row (f (f^[j] (init b))) p := congrFun (ok _ l (by simp)) p
      rw [Nat.mul_succ,← Nat.add_assoc,advance,block j ih _ le_rfl,Function.iterate_succ_apply']
      funext p
      cases p <;> simp [step,line,latch,frame,same]
  let j := t/(l+1)
  let i := t%(l+1)
  have eq : (l+1)*j+i = t := Nat.div_add_mod _ _
  have settled := block j (start j) i (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))
  have enough : k*(b+1) ≤ j := by
    rw [Nat.mul_assoc] at le
    exact (Nat.le_div_iff_mul_le (by omega : 0 < l+1)).mpr ((Nat.mul_comm ..).le.trans le)
  rw [eq,done _ _ enough] at settled
  funext p
  change (run t p).2.1 = row (finish b) p
  rw [settled]

end CellularAutomata.Advice.Unary
