import MultiInputs
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Inputs.make_all_tests
#print axioms MultiTotal.Inputs.double_inputs
#print axioms MultiTotal.Inputs.volume
#print axioms MultiTotal.Inputs.weight_offset
#print axioms MultiTotal.Inputs.weight_small
#print axioms MultiTotal.Inputs.high
#print axioms MultiTotal.Inputs.size
#print axioms MultiTotal.Inputs.opp
#print axioms MultiTotal.Inputs.simple
#print axioms MultiTotal.Inputs.cross
#print axioms MultiTotal.Inputs.paired_shores
#print axioms MultiTotal.Inputs.threshold
#print axioms MultiTotal.Inputs.all_tests
#print axioms MultiTotal.Inputs.conditions
#print axioms MultiTotal.Inputs.matched
#print axioms MultiTotal.Inputs.estimates
#print axioms MultiTotal.Inputs.run
#print axioms MultiTotal.Graph.Extraction.Host.selections

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiInputs).isPrefixOf mod do continue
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
      unless (`MultiInputs).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
