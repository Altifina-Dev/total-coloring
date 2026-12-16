import MultiTrade
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Trade.choose_pairs
#print axioms MultiTotal.Trade.bad_bound
#print axioms MultiTotal.Trade.choose_swap
#print axioms MultiTotal.Trade.eligible_avoiding
#print axioms MultiTotal.Trade.eligible
#print axioms MultiTotal.Trade.centers_injective
#print axioms MultiTotal.Trade.late_nonzero
#print axioms MultiTotal.Trade.Effect.change
#print axioms MultiTotal.Trade.Effect.count
#print axioms MultiTotal.Trade.Pools.select
#print axioms MultiTotal.Trade.Supply.pools
#print axioms MultiTotal.Trade.Switch.at_center
#print axioms MultiTotal.Trade.Switch.outside
#print axioms MultiTotal.Trade.Switch.at_exterior
#print axioms MultiTotal.Trade.Switch.unchanged_color
#print axioms MultiTotal.Trade.Switch.color_iff
#print axioms MultiTotal.Trade.Switch.outside_coverage
#print axioms MultiTotal.Trade.Switch.coverage_left
#print axioms MultiTotal.Trade.Switch.coverage_right
#print axioms MultiTotal.Trade.Switch.effect
#print axioms MultiTotal.Trade.Effect.bounds
#print axioms MultiTotal.Trade.Switch.result
#print axioms MultiTotal.Trade.exchanges

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiTrade).isPrefixOf mod do continue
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
      unless (`MultiTrade).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
