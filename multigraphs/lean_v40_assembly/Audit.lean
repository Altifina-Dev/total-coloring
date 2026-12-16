import MultiAssemble
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Assemble.choices
#print axioms MultiTotal.Assemble.Choices.eventually
#print axioms MultiTotal.Assemble.base_room
#print axioms MultiTotal.Assemble.type_room
#print axioms MultiTotal.Assemble.of_painting
#print axioms MultiTotal.Assemble.application
#print axioms MultiTotal.Graph.first_ready
#print axioms MultiTotal.Graph.shores_ready
#print axioms MultiTotal.Graph.Extraction.assemble
#print axioms MultiTotal.Graph.Extraction.target_bounds
#print axioms MultiTotal.Graph.Extraction.type_bounds
#print axioms MultiTotal.Graph.Extraction.first_application
#print axioms MultiTotal.Graph.Extraction.later_application
#print axioms MultiTotal.regular_construction
#print axioms MultiTotal.theorem_1_3
#print axioms MultiTotal.total_coloring_range
#print axioms MultiTotal.theorem_1_6_two
#print axioms MultiTotal.theorem16_of_larger

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiAssemble).isPrefixOf mod do continue
    for ci in env.header.moduleData[i]!.constants do
      if ci.isAxiom then throwError "Unexpected axiom {ci.name}"
      unless ci.isTheorem do continue
      if seen.contains ci.name then continue
      seen := seen.insert ci.name
      let some owner := env.getModuleIdxFor? ci.name | throwError "Missing {ci.name}"
      let other := env.header.moduleNames[owner]!
      let some thm := env.find? ci.name | throwError "Unresolved {ci.name}"
      unless thm.isTheorem && thm.type == ci.type do throwError "Type mismatch for {ci.name}"
      let axs ← collectAxioms ci.name
      for axName in axs do
        unless allowed.contains axName do throwError "{ci.name} uses {axName}"
      unless (`MultiAssemble).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
