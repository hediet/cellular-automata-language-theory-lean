import CellularAutomata.proofs.conditional.criteria
import CellularAutomata.proofs.hom

/-!
# One fixed real-time machine to reverse

The array only needs 32 input slots. Entries 0 and 1 are the two
argument bits, 2 is the pin. Entry 0 doubles as the idle command.
The rule carries a five-bit slot number, not a table of arbitrary
functions on triples of cells.
-/

namespace CellularAutomata.Separation.Target

open Query Packed

def slots : Word Token :=
  [given false, given true] ++ leader 0 ++ instructions.tail.map (Token.fixed {})

def entry (i : Fin 32) := plain (slots.get i)

def argument (b : Bool) : Fin 32 := if b then 1 else 0

abbrev State := Fin 32 × Cell × Cell

/-- The command moves left one position per tick. The cached right
register gives the operand from before that command arrived there. -/
def reader : CA_rt (Fin 32) where
  Q := State
  embed a := let i := a.getD 0; (i, (entry i).1, {})
  δ l c r := (r.1, (entry r.1).2 l.2.1 c.2.1 r.2.2, c.2.1)
  project s := s.2.1.answer

theorem cell_card : Fintype.card Cell = 256 := by
  let bits : Cell ≃ (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) := {
    toFun c := ((c.origin, c.arg), (c.anchor, c.data), (c.scratch, c.term), (c.fresh,c.answer))
    invFun x := ⟨x.1.1,x.1.2,x.2.1.1,x.2.1.2,x.2.2.1.1,x.2.2.1.2,x.2.2.2.1,x.2.2.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Fintype.card_congr bits]
  simp [Fintype.card_prod]

theorem reader_states : Fintype.card reader.Q = 2^21 := by
  change Fintype.card State = _
  simp [State, Fintype.card_prod, cell_card]

private def interpret : tCellAutomaton.Hom reader (Skew.machine.map_embed entry) where
  onStates s := ((entry s.1).2, s.2)
  map_δ _ _ _ := rfl
  map_embed a := by cases a <;> rfl
  map_project _ := rfl

private theorem supported {code : Code} (native : code ⊆ instructions) : script code ⊆ slots := by
  have blank : Token.fixed {} idle ∈ slots := List.get_mem slots (0 : Fin 32)
  refine List.append_subset.mpr ⟨List.replicate_subset.mpr (Or.inr blank), ?_⟩
  intro t used
  obtain ⟨op, spaced, rfl⟩ := List.mem_map.mp used
  obtain ⟨source, allowed, h⟩ := List.mem_flatMap.mp spaced
  rcases List.mem_cons.mp h with rfl | gap
  · have palette : op ∈ idle :: instructions.tail := native allowed
    rcases List.mem_cons.mp palette with rfl | rest
    · exact blank
    · exact List.mem_append_right _ (List.mem_map_of_mem rest)
  · rw [List.mem_singleton.mp gap]
    exact blank

-- The inverse is used only in the reduction. The reader itself is explicit
-- on every input, including unused encodings and malformed programs.
private noncomputable def encode : Token → Fin 32 := Function.invFun slots.get

theorem execute {code : Code} (native : code ⊆ instructions) (input : Word Bool) :
    reader.accepts (2 :: (input.map argument ++ (script code).map encode)) = eval code input := by
  let tape := 2 :: (input.map argument ++ (script code).map encode)
  have ops : ((script code).map encode).map entry = (script code).map plain := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t used
    exact congrArg plain (Function.invFun_eq (List.mem_iff_get.mp (supported native used)))
  have bits : entry ∘ argument = plain ∘ given := by funext b; cases b <;> rfl
  have decode : tape.map entry = (body 0 code input).map plain := by
    simp only [tape, body, List.map_cons, List.map_append, ops, List.map_map, bits]
    rfl
  calc
    _ = (Skew.machine.map_embed entry).accepts tape :=
      (CellAutomaton.Hom.accepts_eq (C := reader) (D := Skew.machine.map_embed entry)
        interpret _).symm
    _ = Skew.machine.accepts (tape.map entry) :=
      Bool.eq_iff_iff.mpr (map_embed_L _ _ _)
    _ = eval code input := by rw [decode, plain_spec]

theorem program (L : Loops) (native : L.Native) :
    ∃ header : ℕ → Word (Fin 32), Header.Pattern header ∧ ∀ r (w : Word Bool),
      reader.accepts (header r ++ w.map argument ++ [2]).reverse =
        eval (L.code r) (w.reverse ++ [true]) := by
  let header r := ((script (L.code r)).map encode).reverse ++ [argument true]
  refine ⟨header, ((script_pattern L.pattern).map encode).reverse.append (.literal _), ?_⟩
  intro r w
  rw [← execute (native r), List.reverse_append, List.reverse_append]
  simp only [header, List.reverse_append, List.reverse_reverse, List.reverse_singleton,
    ← List.map_reverse, List.map_append, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_assoc]

private theorem prepares (back : Blocks.Backwards reader) (L : Loops) (native : L.Native) :
    L.Prepared := by
  obtain ⟨E, reversed⟩ := back
  obtain ⟨header, pattern, runs⟩ := program L native
  refine ⟨Fin 32, inferInstance, E.rightQuotientLetter 2, argument, header, 0, pattern, ?_⟩
  intro r _ w _ _ _
  calc
    _ = E.accepts (header r ++ w.map argument ++ [2]) :=
      Bool.eq_iff_iff.mpr (CA_rt.rightQuotientLetter_spec E _ _)
    _ = _ := (reversed _ (by simp)).trans (runs r w)

theorem collapse_of_reader (back : Blocks.Backwards reader) :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) :=
  binary_iff_prepared.mpr (prepares back)

theorem binary_iff_reader :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ Language.rev reader.L ∈ ℒ (CA_rt (Fin 32)) := by
  constructor
  · intro collapse
    rw [Blocks.collapse_of_reversal (binary_iff_reversal.mp collapse) _, ← ca_2n_eq_ca_lt]
    exact ca_rt_rev_subset_ca_2n ⟨reader.L, ⟨reader, rfl⟩, rfl⟩
  · exact fun h => collapse_of_reader (Blocks.backwards_of_rev h)

end CellularAutomata.Separation.Target
