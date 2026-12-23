import CellularAutomata.proofs.advice_theory.chunks.ages

/-!
# A forward stream with a simultaneous two-way computation

The new left neighbour may be used for forwarding. The other inputs
are from the previous logical row, including the old left neighbour.
Write site `i` of row `t+1` at physical step `i+2*t+1`. The left
neighbour has already advanced once, the right one not yet.
-/

namespace CellularAutomata.Advice.Unary

variable {A B E Q : Type}

theorem Built.atTime [Alphabet A] {u : ℕ → ℕ → ℕ → A}
    (init : Built (fun b => u b 0))
    (next : Local (fun z : ℕ × ℕ => u z.1 z.2) (fun z => u z.1 (z.2+1))) (k : ℕ) :
    Built (fun b => u b (k*(b+1))) := by
  let row (z : (ℕ × ℕ) × ℕ) (p) := (u z.1.1 z.1.2 p,segment z.2 p)
  let f (z : (ℕ × ℕ) × ℕ) :=
    if 0 < z.2 then ((z.1.1,z.1.2+1),z.2-1) else z
  have tick : Local row (row ∘ f) := by
    have a : Local row (fun z => u z.1.1 z.1.2) := (From.input _ row).map Prod.fst
    have d : Local row (fun z => segment z.2) := (From.input _ row).map Prod.snd
    refine (From.branch (b := fun z => segment z.2 0) d.root
      ((Local.trans a (next.specialize Prod.fst)).pair (d.decrease 1)) (From.input _ row)).congr ?_
    intro z i
    by_cases h : 0 < z.2 <;> simp [f,segment,h,row]
  have start : Built (row ∘ fun b => ((b,0),k*(b+1))) := by
    simp only [Nat.mul_succ]
    exact init.pair ((Built.scale k).increase k)
  have endAt (b t n j : ℕ) (le : n ≤ t) :
      f^[t] ((b,j),n) = ((b,j+n),0) := by
    induction t generalizing n j with
    | zero => simp [show n = 0 by omega]
    | succ t ih =>
      rw [Function.iterate_succ_apply]
      cases n with
      | zero => exact ih 0 _ (by omega)
      | succ n =>
        change f^[t] ((b,j+1),n) = _
        rw [ih n _ (by omega),Nat.add_right_comm,Nat.add_assoc]
  exact (Built.loop (finish := fun b => ((b,k*(b+1)),0)) start tick k
    (fun b t le => by simpa using endAt b t _ 0 le)).map Prod.fst

def Signal (e : ℕ → E) :=
  ∃ (Q : Type) (_ : Alphabet Q) (v : ℕ → ℕ → Q), Clock v ∧ Local v (fun t _ => e t)

namespace Diagonal

abbrev Rule (A E : Type) := E ⊕ (A × A) → A → A → A

def Advances (f : Rule A E) (e : ℕ → E) (u : ℕ → ℕ → ℕ → A) :=
  (∀ b t, u b (t+1) 0 = f (.inl (e t)) (u b t 0) (u b t 1)) ∧
  ∀ b t i, u b (t+1) (i+1) =
    f (.inr (u b t i,u b (t+1) i)) (u b t (i+1)) (u b t (i+2))

private def n (t i : ℕ) := (t+1-i)/2
private def onRow (t i : ℕ) := decide (i ≤ t ∧ (t-i)%2 = 0)

private def view (v : ℕ → ℕ → Q) (u : ℕ → ℕ → ℕ → A) (z : ℕ × ℕ) (i : ℕ) :=
  (v (z.2/2) i,onRow z.2 i,u z.1 (n z.2 i-1) i,u z.1 (n z.2 i) i)

variable [Alphabet A] [Alphabet Q] {v : ℕ → ℕ → Q} {u : ℕ → ℕ → ℕ → A} {e : ℕ → E}

private theorem advance (clock : Clock v) (send : Local v (fun t _ => e t))
    {f : Rule A E} (ok : Advances f e u) :
    Local (view v u) (fun z => view v u (z.1,z.2+1)) := by
  let w := view v u
  have inp := From.input (fun _ => 0) w
  have time : Local w (fun z => v (z.2/2)) := inp.map Prod.fst
  have active : Local w (fun z => onRow z.2) := inp.map fun a => a.2.1
  have old : Local w (fun z i => (u z.1 (n z.2 i-1) i,u z.1 (n z.2 i) i)) :=
    inp.map fun a => a.2.2
  have tick : Local w (fun z => v ((z.2+1)/2)) := by
    refine (From.branch (b := fun z => onRow z.2 0) active.root time
      (Local.trans time (clock.tick.specialize (fun z : ℕ × ℕ => z.2/2)))).congr ?_
    intro z _
    simp only [onRow,decide_eq_true_eq,Function.comp_apply]
    simp only [Nat.zero_le, true_and,Nat.sub_zero]
    split
    · rw [show (z.2+1)/2 = z.2/2 by omega]
    · rw [show (z.2+1)/2 = z.2/2+1 by omega]
  have move : Local w (fun z => onRow (z.2+1)) := by
    refine (active.gate fun _ l c _ => l.getD (!c)).congr ?_
    intro z i
    cases i with
    | zero =>
      simp only [onRow,line,Option.getD_none,Nat.zero_le,true_and,Nat.sub_zero]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
      omega
    | succ i => simp [onRow,line]
  have flags : Local w (fun z _ => e (z.2/2)) :=
    Local.trans time (send.specialize (fun z : ℕ × ℕ => z.2/2))
  have left : Local w (fun z i => if i = 0 then none else
      some (u z.1 (n z.2 (i-1)-1) (i-1),u z.1 (n z.2 (i-1)) (i-1))) := by
    refine (old.gate fun _ l _ _ => l).congr ?_
    intro z i; cases i <;> simp [line]
  refine tick.pair (move.pair ?_)
  refine ((active.pair (flags.pair (left.pair (old.pair old.right)))).map
    (fun ⟨a,d,l,c,r⟩ => if a then (c.2,f (l.elim (.inl d) Sum.inr) c.2 r.2) else c)).congr ?_
  rintro ⟨b,t⟩ i
  simp only [onRow,decide_eq_true_eq,n]
  split
  next yes =>
    have cur : (t+1-i)/2 = (t-i)/2 := by omega
    have plus : (t+1+1-i)/2 = (t-i)/2+1 := by omega
    have right : (t+1-(i+1))/2 = (t-i)/2 := by omega
    rw [cur,right,plus,Nat.add_sub_cancel]
    cases i with
    | zero => simp [ok.1]
    | succ i =>
      have le : (t+1-i)/2 = (t-(i+1))/2+1 := by omega
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,le,ok.2 b ((t-(i+1))/2) i]
      rfl
  next no =>
    rw [show (t+1+1-i)/2 = (t+1-i)/2 by omega]

omit [Alphabet Q] in
theorem build {f : Rule A E} (sig : Signal e) (start : Built (fun b => u b 0))
    (ok : Advances f e u)
    (read : A → B) {out : ℕ → ℕ → B} (k : ℕ)
    (settled : ∀ b t i, k*(b+1) ≤ 2*t+i → read (u b t i) = out b i) :
    Built out := by
  obtain ⟨Q,_,v,clk,send⟩ := sig
  have init : Built (fun b => view v u (b,0)) := by
    refine (clk.start.pair ((Built.fixed 1).pair (start.pair start))).congr ?_
    intro b i
    simp only [view,n,onRow,segment]
    simp [show (0+1-i)/2 = 0 by omega]
  have run := Built.atTime (u := fun b t => view v u (b,t)) init (advance clk send ok) k
  refine (run.map fun x => read x.2.2.2).congr ?_
  intro b i
  exact settled b (n (k*(b+1)) i) i (by unfold n;omega)

end Diagonal
end CellularAutomata.Advice.Unary
