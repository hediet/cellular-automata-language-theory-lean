import Lean
import CellularAutomata.Solution
import CellularAutomata.open_questions

/-! Audit every project module in the proof closure, not just the named results.
`Challenge` is a separate comparator input and must never be imported here. -/
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  if (env.getModuleIdx? `CellularAutomata.Challenge).isSome then
    throwError "The solution must not depend on the comparator challenge."
  let mut count := 0
  for name in env.header.moduleNames do
    if (`CellularAutomata).isPrefixOf name then
      let some idx := env.getModuleIdx? name | throwError "Missing module {name}"
      for decl in env.header.moduleData[idx]!.constNames do
        for ax in ← collectAxioms decl do
          unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
            throwError "{decl} depends on disallowed axiom {ax}"
      count := count + 1
  if count == 0 then throwError "No project modules audited."
  IO.println s!"Verified transitive axioms of {count} project modules."
