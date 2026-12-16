import MultiComparison
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Division.Frame.Trace.used_boundary
#print axioms MultiTotal.Division.Frame.Trace.cut_le
#print axioms MultiTotal.Division.Frame.Trace.card
#print axioms MultiTotal.Division.Frame.Trace.odd
#print axioms MultiTotal.Division.Frame.Trace.odd_cut
#print axioms MultiTotal.Division.Frame.Trace.density_cut
#print axioms MultiTotal.Division.Frame.Trace.Parts.complete
#print axioms MultiTotal.Division.Frame.Trace.Parts.density
#print axioms MultiTotal.Division.Frame.Trace.outer_edges
#print axioms MultiTotal.Division.Frame.Trace.outer_gap
#print axioms MultiTotal.Division.Frame.outer_union
#print axioms MultiTotal.Division.Frame.regular_gap
#print axioms MultiTotal.Division.Frame.padding_sparse
#print axioms MultiTotal.Division.Frame.Ground.assigned_bound
#print axioms MultiTotal.Division.Frame.Ground.original_cap
#print axioms MultiTotal.Division.Frame.Ground.low_links
#print axioms MultiTotal.Division.Frame.Geometry.original
#print axioms MultiTotal.Division.Frame.Geometry.of_index
#print axioms MultiTotal.Division.Frame.Layout.ground
#print axioms MultiTotal.Division.Frame.Layout.inputs
#print axioms MultiTotal.Division.Frame.budget_threshold
#print axioms MultiTotal.Division.Frame.basic_threshold
#print axioms MultiTotal.Division.Frame.Parameters.scale
#print axioms MultiTotal.Division.Frame.Layout.preliminary
#print axioms MultiTotal.Division.Frame.Layout.stage

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiComparison).isPrefixOf mod do continue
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
      unless (`MultiComparison).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
