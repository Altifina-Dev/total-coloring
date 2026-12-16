import MultiPlacement
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Placement.names_left
#print axioms MultiTotal.Placement.exterior_star
#print axioms MultiTotal.Placement.early
#print axioms MultiTotal.Placement.Early.join
#print axioms MultiTotal.Placement.local_plan
#print axioms MultiTotal.Placement.project
#print axioms MultiTotal.Placement.projected
#print axioms MultiTotal.Placement.color
#print axioms MultiTotal.Placement.layout
#print axioms MultiTotal.Placement.Placed.common
#print axioms MultiTotal.Placement.Placed.spread
#print axioms MultiTotal.Placement.Colored.balance
#print axioms MultiTotal.Placement.Early.combine
#print axioms MultiTotal.Placement.Placed.visible
#print axioms MultiTotal.Placement.choose_family
#print axioms MultiTotal.Placement.combined
#print axioms MultiTotal.Placement.counts
#print axioms MultiTotal.Placement.grouped_shore
#print axioms MultiTotal.Placement.Counts.fresh
#print axioms MultiTotal.Placement.offsets
#print axioms MultiTotal.Placement.parity_grouped_bound
#print axioms MultiTotal.Placement.parity_upper
#print axioms MultiTotal.Graph.Extraction.fixed_target_two
#print axioms MultiTotal.Graph.Extraction.parity_late
#print axioms MultiTotal.Shortcut.Early.divide_sides

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiPlacement).isPrefixOf mod do continue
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
      unless (`MultiPlacement).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
