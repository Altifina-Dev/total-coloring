import MultiPhysical
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Physical.free_sum
#print axioms MultiTotal.Physical.actual_mem
#print axioms MultiTotal.Physical.endpoints
#print axioms MultiTotal.Physical.star_card
#print axioms MultiTotal.Physical.eligible
#print axioms MultiTotal.Physical.pairs
#print axioms MultiTotal.Physical.zones
#print axioms MultiTotal.Physical.stays
#print axioms MultiTotal.Physical.projected_stays
#print axioms MultiTotal.Physical.same_free_sum
#print axioms MultiTotal.Physical.boundary_hits
#print axioms MultiTotal.Physical.paired_base
#print axioms MultiTotal.Physical.padding_across
#print axioms MultiTotal.Physical.group_part
#print axioms MultiTotal.Physical.paired_load
#print axioms MultiTotal.Physical.ungrouped_part
#print axioms MultiTotal.Physical.single
#print axioms MultiTotal.Physical.paired
#print axioms MultiTotal.Physical.counts
#print axioms MultiTotal.Physical.PartCount.each
#print axioms MultiTotal.Physical.PartCount.all
#print axioms MultiTotal.Physical.UseCounts.initial
#print axioms MultiTotal.Physical.Start.restore
#print axioms MultiTotal.Physical.beginning
#print axioms MultiTotal.Physical.choose
#print axioms MultiTotal.Physical.Chosen.initial

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiPhysical).isPrefixOf mod do continue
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
      unless (`MultiPhysical).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
