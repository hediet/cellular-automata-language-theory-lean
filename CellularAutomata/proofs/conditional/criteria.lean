import CellularAutomata.proofs.conditional.reversal
import CellularAutomata.proofs.conditional.remove
import CellularAutomata.proofs.constructions.right_quotient_rt
import CellularAutomata.proofs.advice_theory.marked_prefix.eventual_acceptance

/-!
# Equivalent tests for binary RT = LT

We only need the final answer on `0^b 1 w 0`, with no auxiliary word
and `b` a fixed multiple of the program length. We can even specialize
the evaluator and redesign its prefix separately for each four-loop
family, provided the prefix is still a pattern of fixed-word powers.
-/

namespace CellularAutomata.Separation

open Header

namespace Query

def sendBit := Token.send ∘ some

def front (K : ℕ) (code : Code) :=
  let b := (K+1)*code.length
  body b code [] ++ (List.replicate b false ++ [true]).map sendBit

private theorem last_window (b : ℕ) (w : Word Bool) (fits : w.length < b) :
    let seen := List.replicate b false ++ [true] ++ w
    window b (seen ++ [false]) seen.length =
      w.reverse ++ [true] ++ List.replicate (b-(w.length+1)) false := by
  intro seen
  have rev : seen.reverse = w.reverse ++ [true] ++ List.replicate b false := by
    simp [seen, List.append_assoc]
  rw [window, List.take_left, rev, List.take_append,
    List.take_of_length_le (by simp; omega), List.take_replicate]
  simp only [List.length_append, List.length_reverse, List.length_singleton, min_eq_left
    (Nat.sub_le b _)]

private theorem stretched {P : ℕ → Code} (h : Pattern P) (k : ℕ) {α : Type} (x : α) :
    Pattern (fun r => List.replicate (k*(P r).length) x) := by
  induction k with
  | zero => simp only [Nat.zero_mul]; exact .literal _
  | succ k ih =>
    simp only [Nat.succ_mul, List.replicate_add]
    exact ih.append (h.fill x)

theorem script_pattern {P : ℕ → Code} (h : Pattern P) :
    Pattern (fun r => script (P r)) := by
  simp only [script, List.replicate_succ']
  exact ((h.fill _).append (.literal [_])).append
    ((h.flatMap (fun op => [op, idle])).map (Token.fixed {}))

theorem front_pattern {P : ℕ → Code} (h : Pattern P) (K : ℕ) :
    Pattern (fun r => front K (P r)) := by
  have lead : Pattern (fun r => leader ((K+1)*(P r).length)) :=
    (Pattern.literal [Token.fixed { origin := true } idle]).append
      (stretched h _ Token.request)
  have zeros := ((stretched h (K+1) false).append (.literal [true])).map sendBit
  simp only [front, body, List.map_nil, List.append_nil]
  exact (lead.append (script_pattern h)).append zeros

end Query

open Query

/-- One endpoint, one window width per program, and only a short variable
suffix. The last zero is the skipped bit, not an argument to the program. -/
def Narrow (K : ℕ) (C : CA_rt Token) : Prop :=
  ∀ (code : Code) (w : Word Bool), 0 < w.length → w.length < code.length →
    C.accepts (front K code ++ w.map sendBit ++ [sendBit false]) =
      eval code (w.reverse ++ [true])

theorem Sliding.narrow {C : CA_rt Token} (all : Sliding C) (K : ℕ) : Narrow K C := by
  intro code w _ fits
  let b := (K+1)*code.length
  let seen := List.replicate b false ++ [true] ++ w
  have short : w.length < b := fits.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have answer := all b code [] (seen ++ [false]) seen.length (by simp [seen]) (by simp)
  rw [last_window b w short, List.append_nil, eval, start_pad] at answer
  let input := body b code [] ++ (seen ++ [false]).map sendBit
  have size : input.length-1 = (body b code []).length+seen.length := by simp [input]
  rw [show front K code ++ w.map sendBit ++ [sendBit false] = input by
    simp [front, input, seen, b, List.append_assoc]]
  show C.project (C.nextt input (input.length-1) 0) = _
  rw [size]
  exact answer

/-- The finite alphabet, input coding, arbitrary patterned prefix, cutoff
and whole machine may be chosen *after* the five instruction blocks.
There is no requirement that a single interpreter handle two families. -/
def Loops.Prepared (L : Loops) : Prop :=
  ∃ (α : Type) (_ : Alphabet α) (E : CA_rt α) (send : Bool → α)
      (prefixes : ℕ → Word α) (N : ℕ), Pattern prefixes ∧
    ∀ r ≥ N, ∀ w : Word Bool, 0 < w.length → w.length ≤ r → w.length < (L.code r).length →
      E.accepts (prefixes r ++ w.map send) = eval (L.code r) (w.reverse ++ [true])

theorem Narrow.prepare {K : ℕ} {C : CA_rt Token} (test : Narrow K C) (L : Loops) :
    L.Prepared := by
  refine ⟨Token, inferInstance, C.rightQuotientLetter (sendBit false), sendBit,
    fun r => front K (L.code r), 0, front_pattern L.pattern K, ?_⟩
  intro r _ w pos _ fits
  calc
    _ = C.accepts (front K (L.code r) ++ w.map sendBit ++ [sendBit false]) :=
      Bool.eq_iff_iff.mpr (CA_rt.rightQuotientLetter_spec C _ _)
    _ = _ := test _ _ pos fits

/-- No length oracle: choose the loop count by the common marker grid
and erase the packed prefix. Finite exceptions include the empty word. -/
theorem rt_of_prepared (specialize : ∀ L : Loops, L.Native → L.Prepared) :
    ℒ (CA_lt Bool) ⊆ ℒ (CA_rt Bool) := by
  intro A linear
  obtain ⟨L, native, program⟩ := Reversal.compile linear
  obtain ⟨α, inst, E, send, prefixes, N, regular, evaluate⟩ := specialize L native
  obtain ⟨D, cutoff, erased⟩ := regular.remove E
  apply MarkedPrefix.ca_rt_of_eventual_agreement (D.map_embed send) _ (N+cutoff+1)
  intro w long
  obtain ⟨r, room, simulated⟩ := erased (w.map send) (by simp; omega)
  rw [List.length_map] at room
  rw [map_embed_L]
  show D.accepts (w.map send) = true ↔ w ∈ A
  rw [simulated, evaluate r (by omega) w (by omega) room (room.trans_lt (program r).1)]
  exact (program r).2 w room

theorem binary_iff_prepared :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ ∀ L : Loops, L.Native → L.Prepared := by
  constructor
  · intro collapse
    obtain ⟨C, all, _⟩ := sliding_and_search_of_binary collapse
    exact fun L _ => (all.narrow 0).prepare L
  · intro specialize
    exact Set.Subset.antisymm ca_rt_subset_ca_lt (rt_of_prepared specialize)

theorem binary_iff_narrow (K : ℕ) :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ ∃ C : CA_rt Token, Narrow K C := by
  constructor
  · intro collapse
    obtain ⟨C, all, _⟩ := sliding_and_search_of_binary collapse
    exact ⟨C, all.narrow K⟩
  · rintro ⟨C, test⟩
    exact binary_iff_prepared.mpr fun L _ => test.prepare L

theorem binary_iff_sliding :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ ∃ C : CA_rt Token, Sliding C := by
  constructor
  · intro collapse
    obtain ⟨C, all, _⟩ := sliding_and_search_of_binary collapse
    exact ⟨C, all⟩
  · rintro ⟨C, all⟩
    exact (binary_iff_narrow 0).mpr ⟨C, all.narrow 0⟩

/-- A single fixed LT language witnesses noncollapse if it occurs. -/
theorem binary_iff_protocol :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ protocol ∈ ℒ (CA_rt Token) := by
  constructor
  · intro collapse
    rw [Blocks.collapse_of_reversal (binary_iff_reversal.mp collapse) Token]
    exact protocol_lt
  · exact fun h => binary_iff_sliding.mpr (sliding_of_protocol h)

end CellularAutomata.Separation
