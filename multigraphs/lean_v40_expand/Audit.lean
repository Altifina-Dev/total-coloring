import MultiExpand
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Expand.lift_test
#print axioms MultiTotal.Expand.distributed
#print axioms MultiTotal.Expand.Names.hit
#print axioms MultiTotal.Expand.Names.matching
#print axioms MultiTotal.Expand.Names.boundary
#print axioms MultiTotal.Expand.Names.mask
#print axioms MultiTotal.Expand.Names.discrepancy
#print axioms MultiTotal.Expand.single_bounds
#print axioms MultiTotal.Expand.pair_bounds
#print axioms MultiTotal.Expand.Part.each
#print axioms MultiTotal.Expand.Part.all
#print axioms MultiTotal.Expand.path_inputs
#print axioms MultiTotal.Expand.near_of_tests
#print axioms MultiTotal.Expand.blocked_empty
#print axioms MultiTotal.Expand.expanded_rows
#print axioms MultiTotal.Expand.balance
#print axioms MultiTotal.Expand.Counts.initial
#print axioms MultiTotal.Expand.restore

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiExpand).isPrefixOf mod do continue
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
      unless (`MultiExpand).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
