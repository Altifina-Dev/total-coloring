import MultiRestore
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Restore.directed
#print axioms MultiTotal.Restore.can_choose
#print axioms MultiTotal.Restore.level_sum
#print axioms MultiTotal.Restore.level_total
#print axioms MultiTotal.Restore.chunks_bound
#print axioms MultiTotal.Restore.pieces_bound
#print axioms MultiTotal.Restore.tests_load
#print axioms MultiTotal.Restore.tests_mean
#print axioms MultiTotal.Restore.rate_limit
#print axioms MultiTotal.Restore.scalar_threshold
#print axioms MultiTotal.Restore.family
#print axioms MultiTotal.Restore.eligible
#print axioms MultiTotal.Restore.group_volume
#print axioms MultiTotal.Restore.group_card
#print axioms MultiTotal.Restore.residual
#print axioms MultiTotal.Restore.need_sum
#print axioms MultiTotal.Restore.selection_demand
#print axioms MultiTotal.Restore.regular_mean
#print axioms MultiTotal.Restore.aggregate_mean
#print axioms MultiTotal.Restore.point_mean
#print axioms MultiTotal.Restore.common_cap
#print axioms MultiTotal.Restore.install
#print axioms MultiTotal.Restore.erased_regular
#print axioms MultiTotal.Restore.erased_total
#print axioms MultiTotal.Restore.choose
#print axioms MultiTotal.Restore.Chosen.incoming_bound
#print axioms MultiTotal.Restore.delete_after_stage
#print axioms MultiTotal.Restore.full_stage

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiRestore).isPrefixOf mod do continue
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
      unless (`MultiRestore).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
