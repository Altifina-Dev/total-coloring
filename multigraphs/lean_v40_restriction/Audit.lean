import MultiRestriction
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Restriction.join_loss
#print axioms MultiTotal.Restriction.slot_pairs
#print axioms MultiTotal.Restriction.Family.virtual_bound
#print axioms MultiTotal.Restriction.Tests.restrict
#print axioms MultiTotal.Restriction.count_degrees
#print axioms MultiTotal.Restriction.change
#print axioms MultiTotal.Restriction.trace
#print axioms MultiTotal.Restriction.side_threshold
#print axioms MultiTotal.Restriction.group_threshold
#print axioms MultiTotal.Restriction.costs
#print axioms MultiTotal.Restriction.Trace.bounds
#print axioms MultiTotal.Restriction.covered
#print axioms MultiTotal.Restriction.pair_cancel
#print axioms MultiTotal.Restriction.pad_tally
#print axioms MultiTotal.Restriction.pad_bound
#print axioms MultiTotal.Restriction.pad_signed
#print axioms MultiTotal.Restriction.grouped_signed
#print axioms MultiTotal.Restriction.restrict_all

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiRestriction).isPrefixOf mod do continue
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
      unless (`MultiRestriction).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
