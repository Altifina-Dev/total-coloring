import MultiFactors
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Division.Plan.Margins.ready
#print axioms MultiTotal.Division.Plan.Close.ready
#print axioms MultiTotal.Division.Plan.Close.child
#print axioms MultiTotal.Division.Plan.Divisible.factors
#print axioms MultiTotal.Division.Plan.wall_error
#print axioms MultiTotal.Division.Plan.Close.relative
#print axioms MultiTotal.Division.stage_power
#print axioms MultiTotal.Division.stage_bounds
#print axioms MultiTotal.Division.widths
#print axioms MultiTotal.Division.Width.factors
#print axioms MultiTotal.Division.Width.schedule
#print axioms MultiTotal.Division.reserve_degree
#print axioms MultiTotal.Division.assign_home
#print axioms MultiTotal.Division.pack
#print axioms MultiTotal.Division.bipartite_numbers
#print axioms MultiTotal.Division.ordinary_numbers
#print axioms MultiTotal.Division.numberBound_scale
#print axioms MultiTotal.Division.numberBound_type
#print axioms MultiTotal.Division.Plan.gap
#print axioms MultiTotal.Division.Frame.Track.refine
#print axioms MultiTotal.Division.Frame.Track.base
#print axioms MultiTotal.Division.Frame.Track.comparison
#print axioms MultiTotal.Division.Frame.Track.cells
#print axioms MultiTotal.Division.Frame.Track.copies
#print axioms MultiTotal.Division.Frame.Track.law
#print axioms MultiTotal.Division.Frame.Track.supply
#print axioms MultiTotal.Division.Frame.Supply.select
#print axioms MultiTotal.Division.Frame.Ground.preliminary
#print axioms MultiTotal.Division.Frame.Track.stage
#print axioms MultiTotal.Division.Frame.Selection.missed
#print axioms MultiTotal.Division.Frame.Selection.usage_bound
#print axioms MultiTotal.Division.Frame.Selection.inside
#print axioms MultiTotal.Division.Frame.Selection.cut_bound
#print axioms MultiTotal.Division.Frame.Selection.signs
#print axioms MultiTotal.Division.pool_weights
#print axioms MultiTotal.Division.Plan.pool_signed
#print axioms MultiTotal.Division.pool_error
#print axioms MultiTotal.Division.changes
#print axioms MultiTotal.Division.change_count
#print axioms MultiTotal.Division.change_induced

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiFactors).isPrefixOf mod do continue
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
      unless (`MultiFactors).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
