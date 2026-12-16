import MultiProjection
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Projection.regular_add
#print axioms MultiTotal.Projection.side_add
#print axioms MultiTotal.Projection.splice_sum
#print axioms MultiTotal.Projection.splice_dis
#print axioms MultiTotal.Projection.first_regular
#print axioms MultiTotal.Projection.first_side
#print axioms MultiTotal.Projection.first_total
#print axioms MultiTotal.Projection.first_gap
#print axioms MultiTotal.Projection.last
#print axioms MultiTotal.Projection.Pack.slice
#print axioms MultiTotal.Projection.Pack.slice_missing
#print axioms MultiTotal.Projection.Pack.slice_exact
#print axioms MultiTotal.Projection.used_slice
#print axioms MultiTotal.Projection.used_erase
#print axioms MultiTotal.Projection.regular_erased
#print axioms MultiTotal.Projection.regular_slice
#print axioms MultiTotal.Projection.side_slice
#print axioms MultiTotal.Projection.group_slice
#print axioms MultiTotal.Projection.combine
#print axioms MultiTotal.Projection.back
#print axioms MultiTotal.Projection.project
#print axioms MultiTotal.Projection.selections
#print axioms MultiTotal.Projection.prices
#print axioms MultiTotal.Projection.single_price

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiProjection).isPrefixOf mod do continue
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
      unless (`MultiProjection).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
