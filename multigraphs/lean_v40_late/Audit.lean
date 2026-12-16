import MultiLate
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Walk.Painted.live_degree_sum
#print axioms MultiTotal.Walk.Painted.site_counts
#print axioms MultiTotal.Walk.SiteCounts.contact_total
#print axioms MultiTotal.Walk.SiteCounts.reserve_lower
#print axioms MultiTotal.Walk.Swaps.after
#print axioms MultiTotal.Stage.Common.paired_split
#print axioms MultiTotal.Stage.Returned.physical_hits
#print axioms MultiTotal.Stage.translate_exterior_free
#print axioms MultiTotal.Stage.translate_protected
#print axioms MultiTotal.Stage.Joint.before
#print axioms MultiTotal.Stage.Joint.contact_bounds
#print axioms MultiTotal.Stage.ContactBounds.early
#print axioms MultiTotal.Stage.late_scale
#print axioms MultiTotal.Stage.Joint.pair_degree
#print axioms MultiTotal.Stage.Joint.reserves
#print axioms MultiTotal.Stage.PaintedTransfers.late
#print axioms MultiTotal.Graph.Extraction.PaintedHost.late
#print axioms MultiTotal.Graph.after_early

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiLate).isPrefixOf mod do continue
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
      unless (`MultiLate).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
