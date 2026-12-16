import MultiRegions
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Regions.away
#print axioms MultiTotal.Regions.restore_location
#print axioms MultiTotal.Regions.restore_regular
#print axioms MultiTotal.Regions.lift_surj
#print axioms MultiTotal.Regions.thin
#print axioms MultiTotal.Regions.padding
#print axioms MultiTotal.Regions.extraction_gap
#print axioms MultiTotal.Regions.inside_restored
#print axioms MultiTotal.Regions.density
#print axioms MultiTotal.Regions.transfer
#print axioms MultiTotal.Regions.high_assigned
#print axioms MultiTotal.Regions.heavy_high
#print axioms MultiTotal.Regions.compressed_size
#print axioms MultiTotal.Regions.exact_preimage
#print axioms MultiTotal.Regions.region_eq
#print axioms MultiTotal.Regions.induced
#print axioms MultiTotal.Regions.total
#print axioms MultiTotal.Regions.comparison
#print axioms MultiTotal.Regions.fit
#print axioms MultiTotal.Regions.window
#print axioms MultiTotal.Regions.cut_inputs
#print axioms MultiTotal.Regions.edge_cut

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiRegions).isPrefixOf mod do continue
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
      unless (`MultiRegions).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
