import MultiCut
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Walk.Copy.count
#print axioms MultiTotal.Stage.restored_copy
#print axioms MultiTotal.Stage.ReserveSetting.restored
#print axioms MultiTotal.Graph.Extraction.whole_density
#print axioms MultiTotal.Stage.ReserveSetting.test
#print axioms MultiTotal.Stage.padding_thin
#print axioms MultiTotal.Stage.Common.point
#print axioms MultiTotal.Stage.Common.compare
#print axioms MultiTotal.Stage.cut_error_scale
#print axioms MultiTotal.Stage.Common.certificate
#print axioms MultiTotal.Stage.routed
#print axioms MultiTotal.Graph.route_host
#print axioms MultiTotal.Stage.route_budget
#print axioms MultiTotal.Graph.route_choices

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiCut).isPrefixOf mod do continue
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
      unless (`MultiCut).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
