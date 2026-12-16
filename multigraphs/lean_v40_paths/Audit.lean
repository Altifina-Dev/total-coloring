import MultiPath
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Walk.ReserveData.occupied_cut
#print axioms MultiTotal.Walk.ReserveData.expand
#print axioms MultiTotal.Walk.ReserveData.stopped
#print axioms MultiTotal.Walk.stop_vanish
#print axioms MultiTotal.Walk.stop_tail
#print axioms MultiTotal.Walk.stop_scale
#print axioms MultiTotal.Walk.stop_window
#print axioms MultiTotal.Walk.BoundTo.named
#print axioms MultiTotal.Walk.BoundTo.name_load
#print axioms MultiTotal.Walk.forbid_real_row
#print axioms MultiTotal.Walk.BoundTo.estimates
#print axioms MultiTotal.Stage.Joint.misses
#print axioms MultiTotal.Stage.Common.both
#print axioms MultiTotal.Graph.path_host
#print axioms MultiTotal.Graph.path_choices
#print axioms MultiTotal.Stage.Paths.theorem_5_4_one
#print axioms MultiTotal.Holder.influence

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiPath).isPrefixOf mod do continue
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
      unless (`MultiPath).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
