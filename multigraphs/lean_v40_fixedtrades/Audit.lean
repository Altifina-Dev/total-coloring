import MultiFixedTrade
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.FixedTrade.choose_swap
#print axioms MultiTotal.FixedTrade.eligible
#print axioms MultiTotal.FixedTrade.select
#print axioms MultiTotal.FixedTrade.exchanges
#print axioms MultiTotal.FixedTrade.rich
#print axioms MultiTotal.FixedTrade.dominant_rich
#print axioms MultiTotal.FixedTrade.supply
#print axioms MultiTotal.FixedTrade.adjusted
#print axioms MultiTotal.FixedTrade.adjust
#print axioms MultiTotal.FixedTrade.initial
#print axioms MultiTotal.FixedTrade.wide_of_range
#print axioms MultiTotal.FixedTrade.coverage
#print axioms MultiTotal.FixedTrade.Coverage.after
#print axioms MultiTotal.FixedTrade.Adjusted.menu_of_sum
#print axioms MultiTotal.FixedTrade.numeric
#print axioms MultiTotal.FixedTrade.palette_parameters
#print axioms MultiTotal.FixedTrade.report
#print axioms MultiTotal.FixedTrade.together
#print axioms MultiTotal.FixedTrade.painted
#print axioms MultiTotal.FixedTrade.uniform
#print axioms MultiTotal.FixedTrade.parameters
#print axioms MultiTotal.Graph.Extraction.trade_geometry
#print axioms MultiTotal.Graph.Extraction.trades_on_host

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiFixedTrade).isPrefixOf mod do continue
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
      unless (`MultiFixedTrade).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
