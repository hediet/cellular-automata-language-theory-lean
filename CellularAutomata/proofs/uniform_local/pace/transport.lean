import CellularAutomata.proofs.uniform_local.pace.mesh
import CellularAutomata.proofs.uniform_local.centered.gates

/-!
# Reading rational rays without opening a target register

Send a pulse `b` cells right every `a` ticks. Its crossing with an
incoming diagonal injects a single opaque state. A bounded initial delay
handles both offsets of the site and the last incomplete block.
-/

namespace CellularAutomata.UniformLocal.Pace.Mesh

open CellAutomaton
open Flat (near)
open Motion (move)

variable {α β : Type} {a b L K : ℕ}

private def distance (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => distance a b t + if t%a < b then 1 else 0

private theorem block (slow : b ≤ a) (m : ℕ) : distance a b (a*m) = b*m := by
  induction m with
  | zero => simp [distance]
  | succ m ih =>
    have part (r) (le : r ≤ a) : distance a b (a*m+r) = b*m + min b r := by
      induction r with
      | zero => simpa
      | succ r hr =>
        rw [← Nat.add_assoc,distance,hr (by omega),Nat.add_mod,Nat.mul_mod_right,
          zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
        split <;> omega
    rw [Nat.mul_succ,Nat.mul_succ,part a le_rfl,min_eq_left slow]

private def runner (a b : ℕ) [NeZero a] : CArtTransducer Unit Bool where
  Q := Fin a × Bool
  embed x := (0,x.isSome)
  δ l c _ := (c.1+1,if c.1.val < b then l.2 else c.2)
  project := Prod.snd

private theorem runner_spec (a b : ℕ) [NeZero a] (t : ℕ) (p : ℤ) :
    (runner a b).comp [()] t p = decide (p = distance a b t) := by
  let phase (t : ℕ) : Fin a := ⟨t%a,Nat.mod_lt _ (NeZero.pos _)⟩
  suffices (runner a b).nextt [()] t p = (phase t,decide (p = distance a b t)) by
    rw [comp_apply,this];rfl
  induction t generalizing p with
  | zero =>
    refine Prod.ext (Fin.ext (by simp [runner,phase,embed_config])) ?_
    change (word_to_config [()] p).isSome = _
    rw [word_to_config_apply]
    split
    next h =>
      change 0 ≤ p ∧ p < ((1 : ℕ) : ℤ) at h
      simp [distance,show p = 0 by omega]
    next h =>
      change ¬(0 ≤ p ∧ p < ((1 : ℕ) : ℤ)) at h
      simp [distance,show p ≠ 0 by omega]
  | succ t ih =>
    rw [nextt_succ,next_apply,ih,ih,ih]
    refine Prod.ext (Fin.ext (Nat.add_mod t 1 a).symm) ?_
    simp only [runner,phase,distance]
    split <;> simp
    omega

private def gate (α : Type) [Alphabet α] (a b k : ℕ) [NeZero a] :=
  (leftEdgeCA α).composeKSteps ((idCA (Option Unit)).composeKSteps (runner a b) k) 1

private theorem gate_at [Alphabet α] (a b k : ℕ) [NeZero a] {w : Word α} (ne : w ≠ [])
    (t : ℕ) (p : ℤ) :
    (gate α a b k).comp w (k+1+t) p = decide (p = distance a b t) := by
  rw [gate,composeKSteps_comp,ite_eq_left (by omega),leftEdgeCA.comp_spec w ne,
    composeKSteps_comp,ite_eq_left (by omega),show k+1+t-1-k = t by omega]
  have stationary : (idCA (Option Unit)).comp ⦋word_to_config [()]⦌ k = word_to_config [()] := by
    rw [idCA.comp_spec];rfl
  rw [stationary,runner_spec]

private def carry (G : CArtTransducer α Bool) (d : Fin 3) (now : Bool) :
    Table (Option α) (Option α) where
  Control := G.Q
  Slot := Bool
  start x := (G.embed x,fun _ => .leaf (.inl x))
  step u :=
    let main := fun i => Term.leaf (.inr (i,false))
    (G.δ (u 0) (u 1) (u 2),fun i =>
      if i then .leaf (.inr (d,!(G.project (u d))))
      else .node (main 0) (main 1) (main 2))
  read u := .leaf (.inr (!(now && G.project u)))

variable (C : CArtTransducer α β) (w : Word α)

private theorem source (G : CArtTransducer α Bool) (d : Fin 3) (now : Bool) (t : ℕ) (p : ℤ) :
    let z := ((carry G d now).compile C).nextt w t p
    z.1 = G.nextt w t p ∧ z.2 false = C.nextt w t p := by
  induction t generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    simp only [nextt_succ,next_apply]
    rw [← (ih (p-1)).1,← (ih p).1,← (ih (p+1)).1,← (ih (p-1)).2,← (ih p).2,← (ih (p+1)).2]
    exact ⟨rfl,rfl⟩

private theorem current (G : CArtTransducer α Bool) (t : ℕ) (p : ℤ)
    (on : G.comp w t p = true) : ((carry G 2 true).compile C).comp w t p = C.comp w t p := by
  let z := ((carry G 2 true).compile C).nextt w t p
  change C.project (z.2 (!(true && G.project z.1))) = C.project (C.nextt w t p)
  change G.project (G.nextt w t p) = true at on
  unfold z
  rw [(source C w G 2 true t p).1,on]
  exact congrArg C.project (source C w G 2 true t p).2

private theorem forward (G : CArtTransducer α Bool) (t : ℕ) (p : ℤ)
    (off : G.comp w (t+1) p = false) :
    ((carry G 2 true).compile C).comp w (t+1) p = ((carry G 2 true).compile C).comp w t (p+1) := by
  let z := ((carry G 2 true).compile C).nextt w (t+1) p
  change C.project (z.2 (!(true && G.project z.1))) = _
  change G.project (G.nextt w (t+1) p) = false at off
  unfold z
  rw [(source C w G 2 true (t+1) p).1,off,nextt_succ,next_apply]
  rfl

private theorem send [Alphabet α] [NeZero a] (ne : w ≠ []) (k : ℕ) (slow : b ≤ a)
    (m j : ℕ) (p : ℤ) (endAt : p+j = ↑(b*m)) :
    ((carry (gate α a b k) 2 true).compile C).comp w (k+1+a*m+j) p =
      C.comp w (k+1+a*m) (↑(b*m)) := by
  induction j generalizing p with
  | zero =>
    rw [Nat.cast_zero,add_zero] at endAt
    subst p
    rw [Nat.add_zero]
    exact current C w _ _ _ (by rw [gate_at _ _ _ ne,block slow];simp)
  | succ j ih =>
    rw [← Nat.add_assoc,forward,ih (p+1) (by omega)]
    rw [Nat.add_assoc,Nat.add_assoc,gate_at _ _ _ ne]
    have inc : Monotone (distance a b) := monotone_nat_of_le_succ fun t => by rw [distance];omega
    have bound := inc (Nat.le_add_right (a*m) (j+1))
    rw [block slow] at bound
    exact decide_eq_false (by omega)

private def shift (α : Type) (d : Fin 3) :=
  carry (α := α) ⟨Unit,fun _ _ _ => (),fun _ => (),fun _ => true⟩ d false

private theorem shifted (d : Fin 3) (t : ℕ) (p : ℤ) :
    ((shift α d).compile C).comp w (t+1) p = C.comp w t (p+move d) := by
  let G : CArtTransducer α Bool := ⟨Unit,fun _ _ _ => (),fun _ => (),fun _ => true⟩
  have eq := congrArg C.project (source C w G d false t (p+move d)).2
  rw [comp_apply,nextt_succ,next_apply,comp_apply]
  fin_cases d <;> simp only [move,Nat.cast_zero,Nat.cast_one,
    zero_sub,sub_self,add_zero,← sub_eq_add_neg,show (↑(2 : ℕ) : ℤ)-1 = 1 by decide] at eq ⊢ <;>
    exact eq

private theorem delay (α : Type) (k : ℕ) (z : ℤ) (small : -(k:ℤ) ≤ z ∧ z ≤ k) :
    ∃ P : Table (Option α) (Option α), ∀ (β : Type) (C : CArtTransducer α β)
      (w : Word α) (t : ℕ) (p : ℤ), (P.compile C).comp w (k+t) p = C.comp w t (p+z) := by
  induction k generalizing z with
  | zero =>
    let G : CArtTransducer α Bool := ⟨Unit,fun _ _ _ => (),fun _ => (),fun _ => true⟩
    refine ⟨carry G 2 true,fun β C w t p => ?_⟩
    rw [show z = 0 by omega,add_zero,zero_add]
    exact current C w G t p rfl
  | succ k ih =>
    let d : Fin 3 := if z < 0 then 0 else if z = 0 then 1 else 2
    obtain ⟨P,eq⟩ := ih (z-move d) (by unfold d move;split_ifs <;> simp <;> omega)
    refine ⟨(shift α d).comp P,fun β C w t p => ?_⟩
    rw [← (Table.comp_hom P C (shift α d)).some.comp_eq,show k+1+t = k+t+1 by omega,
      shifted,eq,show p+move d+(z-move d) = p+z by omega]

private theorem readAfter [Alphabet α] (positive : 0 < L) (s : Site L K) (r : Fin L)
    (d : ℕ) (large : K ≤ d) :
    ∃ P : Table (Option α) (Option α), ∀ (β : Type) (C : CArtTransducer α β)
      (w : Word α), w ≠ [] → ∀ m, w.length-1 = L*m+r.val →
        ∀ t, d+t = 2*K+L+1+time L m s.1 →
          (P.compile C).trace w (w.length-1) = C.comp w t (pos m s) := by
  let a := L-s.1.val
  let b := s.1.val
  have half := s.1.isLt
  have slow : b ≤ a := by unfold a b;omega
  have total : a+b = L := by unfold a b;omega
  let _ : NeZero a := ⟨by omega⟩
  let k := 2*K+L
  obtain ⟨D,eq⟩ := delay α d (UnitRate.delta s.2) (by unfold UnitRate.delta;omega)
  let G := carry (gate α a b k) 2 true
  refine ⟨(G.comp D).speed (k+1-r.val),fun β C w ne m len t tick => ?_⟩
  have sum : a*m+b*m = L*m := by rw [← Nat.add_mul,total]
  change d+t = k+1+a*m at tick
  rw [Table.speed_trace _ _ _ _ _ (by omega),← (Table.comp_hom D C G).some.trace_eq,
    trace_eq_comp,show w.length-1+(k+1-r.val) = k+1+a*m+b*m by unfold k;omega,
    send (D.compile C) w ne k slow m (b*m) 0 (by simp),← tick]
  exact eq _ _ _ _ _

theorem read [Alphabet α] (positive : 0 < L) (s : Site L K) (r : Fin L) :
    ∃ P : Table (Option α) (Option α), ∀ (β : Type) (C : CArtTransducer α β)
      (w : Word α), w ≠ [] → ∀ m, w.length-1 = L*m+r.val →
        (P.compile C).trace w (w.length-1) = C.comp w (time L m s.1) (pos m s) := by
  obtain ⟨P,ok⟩ := readAfter (α := α) positive s r (2*K+L+1) (by omega)
  exact ⟨P,fun _ C w ne m len => ok _ C w ne m len _ rfl⟩

/-- Read the ray on the *actual* incoming diagonal, without rounding
the time of a crossing down to a multiple of the block length. -/
theorem crossing [Alphabet α] (positive : 0 < L) (s : Site L K) (r : Fin L) :
    ∃ P : Table (Option α) (Option α), ∀ (β : Type) (C : CArtTransducer α β)
      (w : Word α), w ≠ [] → ∀ m, w.length-1 = L*m+r.val →
        ∀ t : ℕ, (t:ℤ)+pos m s = ↑(w.length-1) →
          (P.compile C).trace w (w.length-1) = C.comp w t (pos m s) := by
  let d := (2*(K:ℤ)+L+1+UnitRate.delta s.2-r.val).toNat
  obtain ⟨P,ok⟩ := readAfter (α := α) positive s r d (by unfold d UnitRate.delta;omega)
  refine ⟨P,fun _ C w ne m len t hit => ok _ C w ne m len t ?_⟩
  have sum : time L m s.1 + s.1.val*m = L*m := by
    rw [time,← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  unfold pos UnitRate.delta at hit
  unfold d UnitRate.delta
  omega

end CellularAutomata.UniformLocal.Pace.Mesh
