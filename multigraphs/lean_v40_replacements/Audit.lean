import MultiReplacement
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Replacement.count_bound
#print axioms MultiTotal.Replacement.count_size
#print axioms MultiTotal.Replacement.ordinary_data
#print axioms MultiTotal.Replacement.paired_data
#print axioms MultiTotal.Replacement.Branch.ready
#print axioms MultiTotal.Replacement.thin
#print axioms MultiTotal.Replacement.exposed
#print axioms MultiTotal.Replacement.away
#print axioms MultiTotal.Replacement.tiny
#print axioms MultiTotal.Replacement.regular
#print axioms MultiTotal.Replacement.marked_compensation
#print axioms MultiTotal.Replacement.marked_estimate
#print axioms MultiTotal.Replacement.numeric_threshold
#print axioms MultiTotal.Replacement.numeric_near
#print axioms MultiTotal.Replacement.before
#print axioms MultiTotal.Replacement.final_graph
#print axioms MultiTotal.Replacement.color
#print axioms MultiTotal.Replacement.Before.route_color
#print axioms MultiTotal.Replacement.Before.attach
#print axioms MultiTotal.Replacement.Colored.original
#print axioms MultiTotal.Replacement.assemble_late

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiReplacement).isPrefixOf mod do continue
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
      unless (`MultiReplacement).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
