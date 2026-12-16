import MultiStep
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Walk.short_row_left
#print axioms MultiTotal.Walk.completion
#print axioms MultiTotal.Walk.BoundaryScale.gap
#print axioms MultiTotal.Walk.ReserveData.loss
#print axioms MultiTotal.Walk.ReserveData.lower
#print axioms MultiTotal.Walk.ReserveData.cap
#print axioms MultiTotal.Walk.match_law
#print axioms MultiTotal.Walk.ReserveData.jump
#print axioms MultiTotal.Walk.ReserveData.class_bound
#print axioms MultiTotal.Walk.ReserveData.returns
#print axioms MultiTotal.Walk.ReserveData.route
#print axioms MultiTotal.Walk.liftKernel_pow
#print axioms MultiTotal.Walk.liftKernel_energy_iff
#print axioms MultiTotal.Walk.narrow_actual
#print axioms MultiTotal.Walk.narrow_route
#print axioms MultiTotal.Stage.Recolored.back
#print axioms MultiTotal.Stage.Returned.occupied_geometry
#print axioms MultiTotal.Stage.active_zones
#print axioms MultiTotal.Stage.actual_away
#print axioms MultiTotal.Stage.spread_active
#print axioms MultiTotal.Stage.spread_routes
#print axioms MultiTotal.Stage.first_routes
#print axioms MultiTotal.Stage.Recolored.back_exact
#print axioms MultiTotal.Walk.ReserveData.returns_restored
#print axioms MultiTotal.Stage.stable_mass
#print axioms MultiTotal.Stage.eligible

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiStep).isPrefixOf mod do continue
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
      unless (`MultiStep).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
