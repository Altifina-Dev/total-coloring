import MultiPick
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms TotalColoring.Oriented.System.mixed_open_bounds
#print axioms MultiTotal.Shortcut.PathEstimates.support
#print axioms MultiTotal.Shortcut.PathEstimates.widthRow
#print axioms MultiTotal.Shortcut.PathEstimates.terminals
#print axioms MultiTotal.Shortcut.PathEstimates.avoid_chosen
#print axioms MultiTotal.Shortcut.PathEstimates.openings
#print axioms MultiTotal.Shortcut.PathEstimates.run
#print axioms MultiTotal.Shortcut.PathEstimates.select
#print axioms MultiTotal.Shortcut.PathEstimates.packSwitch
#print axioms MultiTotal.Shortcut.PathEstimates.pack_closed
#print axioms MultiTotal.Shortcut.PathEstimates.pack_misses
#print axioms MultiTotal.Shortcut.PathEstimates.pack_delta
#print axioms MultiTotal.Shortcut.PathEstimates.pack_cost
#print axioms MultiTotal.Shortcut.PathEstimates.pack_discrepancy
#print axioms MultiTotal.Shortcut.PathEstimates.pack_parity
#print axioms MultiTotal.Shortcut.PathEstimates.recolor
#print axioms MultiTotal.Shortcut.Picked.recolor

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiPick).isPrefixOf mod do continue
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
      unless (`MultiPick).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
