import Lake
open Lake DSL

package «cellular-automata» where
  allowNonModules := true
  -- The CA proofs rewrite through implicit state types and alphabet instances.
  leanOptions := #[
    ⟨`backward.isDefEq.respectTransparency, false⟩,
    ⟨`backward.dsimp.instances, true⟩
  ]

@[default_target]
lean_lib «CellularAutomata» where
  roots := #[`CellularAutomata]

-- Frontier pins CSLib and its matching Mathlib revision.
require «cslib-frontier» from git "https://github.com/cslib-community/cslib-frontier" @
  "35d59c1216b1d28751a3193273e1edf550c1c105"
