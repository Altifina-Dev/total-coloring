import MultiSlot
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Ordinary.plan
#print axioms MultiTotal.Ordinary.Plan.parity
#print axioms MultiTotal.Ordinary.unused_plan
#print axioms MultiTotal.Slots.paired
#print axioms MultiTotal.Slots.consistent
#print axioms MultiTotal.Slots.place_unused
#print axioms MultiTotal.Slots.ordinary_unused
#print axioms MultiTotal.Slots.paired_unused
#print axioms MultiTotal.Slots.support_palette
#print axioms MultiTotal.Slots.palette_size
#print axioms MultiTotal.Slots.signed_total
#print axioms MultiTotal.Slots.ordinary_total
#print axioms MultiTotal.Slots.scale_eventually
#print axioms MultiTotal.Owners.place
#print axioms MultiTotal.Owners.rows
#print axioms MultiTotal.Graph.Extraction.ordinary_plan
#print axioms MultiTotal.Graph.Extraction.paired_plan
#print axioms MultiTotal.Graph.Extraction.placed_rows
#print axioms MultiTotal.Graph.Extraction.choose_vertices
#print axioms MultiTotal.Graph.Extraction.chosen_proper
#print axioms MultiTotal.Graph.Extraction.fill_targets
#print axioms MultiTotal.Graph.Extraction.paired_support
#print axioms MultiTotal.Graph.Extraction.missing_bound
#print axioms MultiTotal.Graph.Extraction.target_colors
#print axioms MultiTotal.Graph.theorem_5_7

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiSlot).isPrefixOf mod do continue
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
      unless (`MultiSlot).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
