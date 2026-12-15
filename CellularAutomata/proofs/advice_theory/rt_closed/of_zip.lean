import CellularAutomata.proofs.ca_rt_utils
import CellularAutomata.proofs.advice_theory.time_advice_combinators

namespace CellularAutomata.Advice

variable {α β γ : Type} [Alphabet α] [Alphabet β] [Alphabet γ]

/-- Eliminate the right advice on an input retaining the left track, then
eliminate the left advice. Both eliminations keep the consumer's RT deadline. -/
def rt_closed_zip (left : Advice α β) (right : Advice α γ)
    (hl : left.rt_closed) (hr : right.rt_closed) : (left.zip right).rt_closed := by
  intro σ _ π
  let forget : σ × β → α := fun pair => π pair.1
  let pack : (σ × β) × γ → σ × (β × γ) := fun ((x, l), r) => (x, (l, r))
  let eliminateRight := hr (σ × β) forget
  let eliminateLeft := hl σ π
  refine {
    map := fun target => eliminateLeft.map (eliminateRight.map (target.map_embed pack))
    spec := ?_ }
  intro target
  ext w
  let decorated := (left.lift π).annotate w
  have original : decorated.map forget = w.map π := calc
    decorated.map forget = (decorated.map Prod.fst).map π := (List.map_map ..).symm
    _ = w.map π := by rw [show decorated.map Prod.fst = w from List.map_fst_zip (by simp)]
  change (w ⨂ left (w.map π)).map forget = w.map π at original
  have inputs : ((right.lift forget).annotate decorated).map pack =
      ((left.zip right).lift π).annotate w := by
    apply List.ext_getElem (by simp [decorated, annotate])
    intro i _ _
    simp [pack, annotate, lift, zip, original, decorated]
  rw [eliminateLeft.spec]
  change decorated ∈ (eliminateRight.map (target.map_embed pack)).L ↔ _
  rw [eliminateRight.spec]
  change (right.lift forget).annotate decorated ∈ (target.map_embed pack).L ↔ _
  rw [map_embed_L, inputs]
  rfl

end CellularAutomata.Advice
