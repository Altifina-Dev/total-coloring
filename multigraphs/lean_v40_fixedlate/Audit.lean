import MultiFinal
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.FinalStep.Bounded.inside
#print axioms MultiTotal.FinalStep.short
#print axioms MultiTotal.FinalStep.loss_bound
#print axioms MultiTotal.FinalStep.full_outside
#print axioms MultiTotal.FinalStep.full_alone
#print axioms MultiTotal.FinalStep.grouped
#print axioms MultiTotal.FinalStep.outside_bound
#print axioms MultiTotal.FinalStep.isolated
#print axioms MultiTotal.FinalStep.Shape.visit
#print axioms MultiTotal.FinalStep.shape
#print axioms MultiTotal.FinalStep.assembled_degree
#print axioms MultiTotal.FinalStep.shape_available
#print axioms MultiTotal.FinalStep.Scale.of_bounds
#print axioms MultiTotal.FinalStep.reserve_lower
#print axioms MultiTotal.FinalStep.reserve_test
#print axioms MultiTotal.FinalStep.reserve_middle
#print axioms MultiTotal.FinalStep.reserve_threshold
#print axioms MultiTotal.FinalStep.reserve_scale
#print axioms MultiTotal.FinalStep.ReserveTrace.inside
#print axioms MultiTotal.FinalStep.ReserveTrace.gap
#print axioms MultiTotal.FinalStep.reserve_from_split
#print axioms MultiTotal.FinalStep.one_group
#print axioms MultiTotal.FinalStep.Estimate.lower
#print axioms MultiTotal.FinalStep.Estimate.sparse
#print axioms MultiTotal.FinalStep.Estimate.color
#print axioms MultiTotal.FinalStep.FinalGraph.estimate
#print axioms MultiTotal.FinalStep.lemma_14_8
#print axioms MultiTotal.FinalStep.eventual

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiFinal).isPrefixOf mod do continue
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
      unless (`MultiFinal).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
