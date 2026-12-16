import MultiSide
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Side.ready_paired
#print axioms MultiTotal.Side.lift_spoke
#print axioms MultiTotal.Side.lift_budget
#print axioms MultiTotal.Side.lift_bounds
#print axioms MultiTotal.Side.expanded
#print axioms MultiTotal.Side.expand_offset
#print axioms MultiTotal.Side.coverage_bound
#print axioms MultiTotal.Side.place
#print axioms MultiTotal.Side.paired_plan
#print axioms MultiTotal.Side.plain_plan
#print axioms MultiTotal.Side.Placement.tests
#print axioms MultiTotal.Side.old_coverage
#print axioms MultiTotal.Side.old_bip
#print axioms MultiTotal.Side.tests
#print axioms MultiTotal.Side.orient
#print axioms MultiTotal.Side.estimates
#print axioms MultiTotal.Side.projected
#print axioms MultiTotal.Side.recover
#print axioms MultiTotal.Stage.choose_sides
#print axioms MultiTotal.Stage.project
#print axioms MultiTotal.Stage.Result.layout
#print axioms MultiTotal.Walk.Painted.divide_sides
#print axioms MultiTotal.Stage.Completed.together

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiSide).isPrefixOf mod do continue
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
      unless (`MultiSide).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
