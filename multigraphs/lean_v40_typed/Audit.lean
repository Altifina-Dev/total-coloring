import MultiType
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Ordinary.cycle_plan
#print axioms MultiTotal.Slots.short_apply
#print axioms MultiTotal.Slots.short_order
#print axioms MultiTotal.Slots.paired_pairs
#print axioms MultiTotal.Slots.ordinary_pairs
#print axioms MultiTotal.Slots.short
#print axioms MultiTotal.Typed.large_pairs
#print axioms MultiTotal.Typed.rich
#print axioms MultiTotal.Typed.large_labels
#print axioms MultiTotal.Typed.large
#print axioms MultiTotal.Typed.ordinary
#print axioms MultiTotal.Typed.designate
#print axioms MultiTotal.Typed.Designation.unused_totals
#print axioms MultiTotal.Typed.Designation.balance
#print axioms MultiTotal.Typed.pair_labels
#print axioms MultiTotal.Typed.pair_unused
#print axioms MultiTotal.Typed.trade_limit
#print axioms MultiTotal.Typed.price
#print axioms MultiTotal.Typed.fit
#print axioms MultiTotal.Typed.bipartite
#print axioms MultiTotal.Typed.coefficients
#print axioms MultiTotal.Typed.size_eventually
#print axioms MultiTotal.Typed.step
#print axioms MultiTotal.Typed.sequence
#print axioms MultiTotal.Graph.Extraction.typed_geometry
#print axioms MultiTotal.Graph.Extraction.typed_degree
#print axioms MultiTotal.Graph.Extraction.area_step
#print axioms MultiTotal.Graph.Extraction.all_colors
#print axioms MultiTotal.Graph.theorem_5_8

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiType).isPrefixOf mod do continue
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
      unless (`MultiType).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
