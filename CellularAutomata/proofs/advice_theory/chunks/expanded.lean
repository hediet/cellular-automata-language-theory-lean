import CellularAutomata.proofs.uniform_local.centered.equivalence
import CellularAutomata.proofs.advice_theory.local_horizon.prefix_stability

/-!
# Reading an overlong chunk expansion

The last input symbol carries a single sentinel after a whole number
of packets. Its arrival pins the simulated generation exactly. This
does not allow arbitrary extra tracks on the longer, simulated input.
-/

namespace CellularAutomata.Chunks

open CellAutomaton AsyncFullLine UniformLocal

variable {q : ℕ} {Γ X : Type} [Alphabet Γ]

namespace Train

private def held (q : ℕ) (Γ : Type) [Alphabet Γ] :
    CArtTransducer (Option (Packet q Γ)) (Option (Packet q Γ)) :=
  (idCA _ ⨂ collect (Packet q Γ)).map_project fun s =>
    if s.1.isSome then s.2 else some (fun _ => none)

variable {v : Word (Option (Packet q Γ))} {y : Word Γ} (s : Train v y) {b : ℕ}

private theorem held_eq (t : ℕ) (p : ℤ) :
    (held q Γ).comp v t p = if (word_to_config v p).isSome then
      (collect (Packet q Γ)).comp v t p else some (fun _ => none) := by
  rw [held,comp_of_map_project,ca_zip_comp,idCA.comp_spec];rfl

private def release (b : ℕ) (p : ℤ) :=
  if 0 ≤ p ∧ p < (v.length:ℤ) then
    if p.toNat ≤ b then s.pos p.toNat - p.toNat + 1 else v.length+1
  else 0

omit [Alphabet Γ] in
private theorem at_nat (y : Word Γ) (p : ℕ) :
    SpeedupKx.compress q (word_to_config y) p = block q y (q*p) := by
  funext j
  rw [block,← config_at]
  apply congrArg (word_to_config y)
  simp [mul_comm]

variable [NeZero q] (last : s.pos b + 1 = v.length) (len : y.length = q*b+1)

include last len in
private theorem emits (u : ℕ) (hu : u ≤ v.length) (z : ℤ) :
    (pulse (held q Γ)).comp v u z = if u = s.release b z then
      some (SpeedupKx.compress q (word_to_config y) z) else none := by
  have hit : q*b < y.length := by omega
  have bound := s.inside b hit
  by_cases pos : 0 ≤ z
  · lift z to ℕ using pos
    rw [at_nat]
    by_cases before : z ≤ b
    · have inside : q*z < y.length := (Nat.mul_le_mul_left q before).trans_lt hit
      have ok := s.inside z inside
      apply pulse_at
      intro t
      have here : z < v.length := ok.1.trans_lt ok.2
      rw [held_eq,word_to_config_natcast_eq here,s.collected z inside]
      simp only [release,Int.natCast_nonneg,Int.ofNat_lt,here,and_self,ite_true,
        Int.toNat_natCast,before,Option.isSome_some]
      split_ifs <;> first | rfl | omega
    by_cases raw : z < v.length
    · have never : (held q Γ).comp v u z = none := by
        rw [held_eq,word_to_config_natcast_eq raw,s.after_last last hit z (by omega)]
        rfl
      have outside : u ≠ s.release b z := by simp [release,raw,before];omega
      rw [ite_eq_right outside]
      exact pulse_none _ _ _ _ never
    have blank : block q y (q*z) = fun _ => none := by
      have := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge before) (NeZero.pos q)
      exact funext fun j => List.getElem?_eq_none (by omega)
    rw [blank]
    apply pulse_at
    intro t
    simp [held_eq,release,raw,config_at]
  · have blank : SpeedupKx.compress q (word_to_config y) z = fun _ => none := by
      funext j
      have low : z * q + j.val < (0:ℤ) := by
        have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) (Int.natCast_nonneg q)
        omega
      change word_to_config y (z*q+j.val) = none
      simp [word_to_config,not_le.mpr low]
    rw [blank]
    apply pulse_at
    intro t
    simp [held_eq,word_to_config,pos,release]

omit [Alphabet Γ] [NeZero q] in
include last len in
private theorem generation : height (s.release b) v.length 0 = b+1 := by
  have hit : q*b < y.length := by omega
  have bound := s.inside b hit
  have at_pos (p : ℕ) (hp : p ≤ b) :
      s.release b p = s.pos p - p + 1 := by simp [release,hp,show p < v.length by omega]
  have deadline : v.length = s.release b b + b := by rw [at_pos b le_rfl];omega
  rw [deadline]
  apply le_antisymm
  · apply (height_right_cone _ _ _ _).trans
    rw [zero_add,height_at_release,add_comm]
  apply height_cone
  intro z hz
  by_cases pos : 0 ≤ z
  · lift z to ℕ using pos
    have le : z ≤ b := by have := abs_le.mp hz;omega
    have grow (i j : ℕ) (h : i ≤ j) (hj : j ≤ b) : s.pos i + j ≤ s.pos j + i := by
      induction j, h using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih =>
        have := s.gap j ((Nat.mul_le_mul_left q hj).trans_lt hit)
        have := ih (by omega)
        omega
    rw [at_pos z le,at_pos b le_rfl]
    have := grow _ _ le le_rfl
    omega
  simp [release,pos]

end Train

/-- The table is chosen once for all input lengths and target machines.
The expansion need not have the same length as the input. -/
theorem expanded_table [Alphabet X] [NeZero q] (f : X → Word Γ)
    (width : ∀ a, 2*(f a).length ≤ q) :
    ∃ T : Table (Option X) (Option Γ), ∀ (β : Type) [Alphabet β]
      (C : CArtTransducer Γ β) (x : Word X) (a : X) (b : ℕ), 0 < b →
      (x.flatMap f).length = q*b → (f a).length = 1 →
      (T.compile C).trace (x ++ [a]) x.length = C.trace (x.flatMap f) (q*b-1) := by
  let lane : Fin q := ⟨q-1,by have := NeZero.pos q;omega⟩
  obtain ⟨D,run⟩ := UniformLocal.Packet.lane_table (pulse (Train.held q Γ)) lane
  obtain ⟨U,_,pre⟩ := (show (prepare f q).advice.IsTwoStageAdvice from ⟨_,rfl⟩).centered
  refine ⟨U.comp (D.speed 1),?_⟩
  intro β _ C x a b pos len one
  let w := x ++ [a]
  let v := (prepare f q).advice w
  obtain ⟨s,last⟩ := train_last f x width a b len one
  have size : v.length = x.length+1 := by simp [v,w]
  have mark : s.pos b + 1 = v.length := by rw [size,last]
  have total : (w.flatMap f).length = q*b+1 := by simp [w,len,one]
  have first := pre β ((D.speed 1).compile C) w trivial (by simp [w])
  rw [show w.length-1 = x.length by simp [w]] at first
  rw [← (Table.comp_hom _ C _).some.trace_eq,first,Table.speed_trace _ _ _ _ _ size.le,
    ← size,run β C v (w.flatMap f) (s.release b) _ (b-1)
      (s.emits mark total) (by rw [Nat.sub_add_cancel pos];exact s.generation mark total)]
  have decomp : q*(b-1) + lane.val = q*b-1 := by
    change q*(b-1) + (q-1) = _
    rw [← Nat.add_sub_assoc (NeZero.pos q),← Nat.mul_succ,show (b-1).succ = b by omega]
  rw [decomp,trace_eq_comp,trace_eq_comp,← Int.natCast_zero,
    LocalHorizon.comp_eq_take_of_cone C (w.flatMap f) (q*b-1) 0 (q*b)
      (by have := Nat.mul_pos (NeZero.pos q) pos;omega)]
  simp [w,List.take_left' len]

end CellularAutomata.Chunks
