import MultiSelected
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms TotalColoring.Selection.MenuData.minimal
#print axioms TotalColoring.Selection.MenuData.exact_schedule
#print axioms MultiTotal.Holder.paper_prices
#print axioms MultiTotal.Holder.PaperPrices.trials
#print axioms MultiTotal.Graph.exact_trials
#print axioms TotalColoring.Oriented.System.multi_real_run
#print axioms TotalColoring.Oriented.System.multi_choose_paths
#print axioms TotalColoring.Oriented.System.multi_guard_transfer
#print axioms TotalColoring.Oriented.System.multi_open_bounds
#print axioms TotalColoring.Oriented.System.MultiRun.counts
#print axioms TotalColoring.Oriented.System.MultiRun.light
#print axioms TotalColoring.Oriented.System.MultiRun.separated
#print axioms TotalColoring.Oriented.System.MultiRun.test_waiting
#print axioms MultiTotal.Walk.PathEstimates.avoid_chosen
#print axioms MultiTotal.Walk.PathEstimates.terminals
#print axioms MultiTotal.Walk.PathEstimates.run
#print axioms MultiTotal.Walk.PathEstimates.select
#print axioms MultiTotal.Walk.price_threshold
#print axioms MultiTotal.Walk.tolerances
#print axioms MultiTotal.Stage.RoundTransfers.choose
#print axioms MultiTotal.Graph.selections

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiSelected).isPrefixOf mod do continue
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
      unless (`MultiSelected).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
