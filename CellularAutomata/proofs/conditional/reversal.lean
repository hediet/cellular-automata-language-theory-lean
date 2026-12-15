import CellularAutomata.proofs.conditional.quantify
import CellularAutomata.proofs.conditional.powers
import CellularAutomata.proofs.advice_theory.rt_closed.of_two_stage

/-!
# A four-loop program for any binary linear-time language

Reverse the language, then use the suffix-padding simulation. A backward
scan turns the rightmost `true` and the zeros after it into padding.
The array runs `2*(r+1)` slots, so even the longest word fits with at
least its own length of padding. Neither the loop bodies nor the readout
depend on the capacity or on the input.
-/

namespace CellularAutomata.Separation

open Header

/-- Four repeated instruction blocks followed by one fixed readout. -/
structure Loops where
  blank : Code
  write : Code
  shift : Code
  step : Code
  read : Code

def Loops.code (L : Loops) (r : ℕ) :=
  repeatCode (r+1) L.blank ++ repeatCode (r+1) L.write ++
    repeatCode (r+1) L.shift ++ repeatCode r L.step ++ L.read

def Loops.Native (L : Loops) : Prop := ∀ r, L.code r ⊆ Packed.instructions

theorem Loops.pattern (L : Loops) : Pattern L.code := by
  have plus (u : Code) : Pattern (fun r => repeatCode (r+1) u) := by
    simp only [repeat_succ_right]
    exact (Pattern.power u).append (.literal u)
  unfold Loops.code
  exact ((((plus L.blank).append (plus L.write)).append (plus L.shift)).append
    (.power L.step)).append (.literal L.read)

namespace Reversal

open Packed FiniteStateTransducer
noncomputable section

private def trim : FiniteStateTransducer Bool (Option Bool) where
  Q := Bool × Option Bool
  q0 := (false, none)
  δ q b := if q.1 then (true, some b) else (b, none)
  f := Prod.snd

private theorem zeros (k : ℕ) :
    trim.scanr_reduce (List.replicate k false) = trim.q0 ∧
    trim.scanr (List.replicate k false) = List.replicate k none := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, scanr_reduce_cons, scanr_cons, ih.1, ih.2, List.replicate_succ]
    exact ⟨rfl,rfl⟩

private theorem trimmed (v : Word Bool) (k : ℕ) :
    let input := v ++ [true] ++ List.replicate k false
    (trim.scanr_reduce input).1 = true ∧
      trim.scanr input = v.map some ++ List.replicate (k+1) none := by
  induction v with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.map_nil, scanr_reduce_cons, scanr_cons,
      (zeros k).1, (zeros k).2, List.replicate_succ]
    exact ⟨rfl,rfl⟩
  | cons a v ih =>
    have active : ∀ q : trim.Q, q.1 = true → trim.δ q a = (true,some a) := by
      rintro ⟨(_|_),_⟩ h <;> first | rfl | cases h
    simp only [List.cons_append, List.map_cons, scanr_reduce_cons, scanr_cons, ih.2]
    rw [active _ ih.1]
    exact ⟨rfl,rfl⟩

private theorem delimiter (D : CA_rt (Option Bool)) :
    ∃ E : CA_rt Bool, ∀ (v : Word Bool) (k : ℕ),
      E.accepts (v ++ [true] ++ List.replicate k false) =
        D.accepts (v.map some ++ List.replicate (k+1) none) := by
  let adv : TwoStageAdvice Bool (Option Bool) := ⟨Bool,ca_trace_id_word Bool,trim⟩
  let consume := D.map_embed (Prod.snd (α := Bool))
  let closed := two_stage_is_weak_rt_closed adv
  refine ⟨closed.map consume, ?_⟩
  intro v k
  let bits := v ++ [true] ++ List.replicate k false
  calc
    _ = consume.accepts (adv.advice.annotate bits) :=
      Bool.eq_iff_iff.mpr (Set.ext_iff.mp (closed.spec consume) bits)
    _ = D.accepts ((adv.advice.annotate bits).map Prod.snd) :=
      Bool.eq_iff_iff.mpr (map_embed_L _ _ _)
    _ = _ := by
      rw [Advice.annotate, List.map_snd_zip (by simp)]
      simp only [adv, TwoStageAdvice.advice, ca_trace_id_scan_temporal, Function.comp_apply,
        id_eq, bits, (trimmed v k).2]

private theorem repeat_pair (n : ℕ) (u : Code) :
    repeatCode n (u ++ u) = repeatCode (2*n) u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeat_succ, ih, Nat.mul_succ, repeat_succ (2*n+1), repeat_succ (2*n), List.append_assoc]

private theorem layout (S : CA_rt Token) :
    ∃ L : Loops, ∀ r, L.code r = simulate S (List.replicate (2*(r+1)) Slot.hole) [] := by
  obtain ⟨write, shift, load⟩ := load_layout S
  have repeated (a : Slot) (n : ℕ) :
      (List.replicate n a).flatMap write = repeatCode n (write a) := by
    simp only [repeatCode, List.flatMap_replicate]
  let twice (u : Code) := u ++ u
  refine ⟨⟨twice (write (.fixed none)), twice (write .hole), twice shift,
    twice (step S), step S ++ watch S⟩, ?_⟩
  intro r
  simp only [Loops.code, twice, repeat_pair, simulate, List.append_nil, load,
    List.length_replicate, List.flatMap_append, repeated, List.length_nil, repeat_zero]
  rw [show 2*(r+1)-1 = 2*r+1 by omega, repeat_succ_right (2*r)]
  simp only [List.append_assoc]

private theorem supported (S : CA_rt Token) (slots : List Slot) :
    simulate S slots [] ⊆ instructions := by
  simp only [simulate, List.length_nil, repeat_zero, List.append_nil, List.append_subset]
  refine ⟨⟨load_subset S slots, ?_⟩, List.Subset.trans (watch_subset S) updates_subset⟩
  intro op used
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp used
  exact updates_subset (step_subset S h)

private theorem run (C : CA_rt Bool) (r : ℕ) (v : Word Bool) (fits : v.length ≤ r) :
    let slots := List.replicate (2*(r+1)) Slot.hole
    eval (simulate (C.map_embed Query.readGiven) slots []) (v ++ [true]) =
      C.accepts (v ++ [true] ++ List.replicate (2*r+1-v.length) false) := by
  let S := C.map_embed Query.readGiven
  let bits := v ++ [true] ++ List.replicate (2*r+1-v.length) false
  have size : bits.length = 2*(r+1) := by simp [bits]; omega
  calc
    _ = eval (simulate S (List.replicate bits.length Slot.hole) []) bits := by
      rw [size, eval, eval, show start bits = _ from start_pad _ _]
    _ = S.accepts (bits.map Query.given) := simulate_input _ _ (by omega)
    _ = C.accepts ((bits.map Query.given).map Query.readGiven) :=
      Bool.eq_iff_iff.mpr (map_embed_L _ _ _)
    _ = _ := by rw [List.map_map, show Query.readGiven ∘ Query.given = id by rfl, List.map_id]

/-- One native program family covers the whole language. The word may be
arbitrarily shorter than the capacity, including the empty word. -/
theorem compile {A : Language Bool} (linear : A ∈ ℒ (CA_lt Bool)) :
    ∃ L : Loops, L.Native ∧ ∀ r : ℕ, r < (L.code r).length ∧
      ∀ w : Word Bool, w.length ≤ r → (eval (L.code r) (w.reverse ++ [true]) = true ↔ w ∈ A) := by
  have reverse := ca_lt_rev linear
  rw [← ca_2n_eq_ca_lt] at reverse
  obtain ⟨C, eq⟩ := reverse
  obtain ⟨padded, accepts⟩ := exists_main_ca_for_Lrev_x C
  obtain ⟨E, read⟩ := delimiter padded
  obtain ⟨L, spec⟩ := layout (E.map_embed Query.readGiven)
  refine ⟨L, fun r => by rw [spec]; exact supported _ _, ?_⟩
  intro r
  rw [spec]
  constructor
  · simp only [simulate, List.append_nil, List.length_append, load_length, List.length_replicate,
      Nat.mul_add, Nat.mul_one]
    omega
  · intro w fits
    have size : w.reverse.length ≤ r := by simpa using fits
    rw [run E r _ size, read]
    calc
      _ ↔ w.reverse ∈ C.L := accepts w.reverse _ (by omega)
      _ ↔ w.reverse ∈ Language.rev A := Set.ext_iff.mp eq.symm _
      _ ↔ w ∈ A := by
        show w.reverse.reverse ∈ A ↔ w ∈ A
        rw [List.reverse_reverse]

end
end Reversal
end CellularAutomata.Separation
