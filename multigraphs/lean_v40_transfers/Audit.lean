import MultiTransfer
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Walk.Routed.project
#print axioms MultiTotal.Walk.SingleLaw.insert
#print axioms MultiTotal.Walk.Mixed.visits
#print axioms MultiTotal.Walk.Mixed.inserts
#print axioms MultiTotal.Walk.mix
#print axioms MultiTotal.Walk.Mixed.select
#print axioms MultiTotal.Walk.SwitchData.change
#print axioms MultiTotal.Walk.Mixed.realize
#print axioms MultiTotal.Walk.transfers
#print axioms MultiTotal.Walk.Targets.prices
#print axioms MultiTotal.Stage.Common.start_totals
#print axioms MultiTotal.Stage.Common.transfers
#print axioms MultiTotal.Stage.Paths.transfers
#print axioms MultiTotal.Graph.transfer_choices
#print axioms MultiTotal.Walk.PathEstimates.row_support
#print axioms MultiTotal.Holder.roots_incidence
#print axioms MultiTotal.Holder.path_incidence
#print axioms MultiTotal.Holder.incidence_checks
#print axioms MultiTotal.Holder.overlap_checks
#print axioms MultiTotal.Stage.PathTransfers.local_tests
#print axioms MultiTotal.Graph.theorem_5_4

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiTransfer).isPrefixOf mod do continue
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
      unless (`MultiTransfer).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
