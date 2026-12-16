import MultiRounding
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Rounding.signs
#print axioms MultiTotal.Rounding.matrix_delta
#print axioms MultiTotal.Rounding.joinNames_matching
#print axioms MultiTotal.Rounding.tower_eraseSites
#print axioms MultiTotal.Rounding.tower_joinNames
#print axioms MultiTotal.Rounding.mean_usage
#print axioms MultiTotal.Rounding.usage_tests
#print axioms MultiTotal.Rounding.drop_usage
#print axioms MultiTotal.Rounding.joining
#print axioms MultiTotal.Rounding.halving
#print axioms MultiTotal.Rounding.Accurate.shorten
#print axioms MultiTotal.Rounding.Accurate.finish
#print axioms MultiTotal.Rounding.start_lists
#print axioms MultiTotal.Rounding.rank_tests
#print axioms MultiTotal.Rounding.signed_gap
#print axioms MultiTotal.Rounding.scalar_tests
#print axioms MultiTotal.Rounding.pick
#print axioms MultiTotal.Rounding.PickAt.round
#print axioms MultiTotal.Rounding.pool_mult
#print axioms MultiTotal.Rounding.pool_law
#print axioms MultiTotal.Rounding.group_budget
#print axioms MultiTotal.Rounding.pool_opposite
#print axioms MultiTotal.Rounding.lemma_14_5

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiRounding).isPrefixOf mod do continue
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
      unless (`MultiRounding).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
