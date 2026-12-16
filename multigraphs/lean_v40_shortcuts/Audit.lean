import MultiShortcut
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Shortcut.matching_law
#print axioms MultiTotal.Shortcut.home_round
#print axioms MultiTotal.Shortcut.shortcut_round
#print axioms MultiTotal.Shortcut.occupied_bound
#print axioms MultiTotal.Shortcut.rounded
#print axioms MultiTotal.Shortcut.Transfer.no_small
#print axioms MultiTotal.Shortcut.Data.rows
#print axioms MultiTotal.Shortcut.Data.cap
#print axioms MultiTotal.Shortcut.Data.edge_cut
#print axioms MultiTotal.Shortcut.Data.returns
#print axioms MultiTotal.Shortcut.Data.test_size
#print axioms MultiTotal.Shortcut.test_frequency
#print axioms MultiTotal.Shortcut.Data.weight_test
#print axioms MultiTotal.Shortcut.Data.spread
#print axioms MultiTotal.Shortcut.Data.match_law
#print axioms MultiTotal.Shortcut.Data.jump
#print axioms MultiTotal.Shortcut.Data.occupied_cut
#print axioms MultiTotal.Shortcut.Data.expand
#print axioms MultiTotal.Shortcut.Data.stopped_of_window
#print axioms MultiTotal.Shortcut.BoundTo.named
#print axioms MultiTotal.Shortcut.BoundTo.estimates
#print axioms MultiTotal.Shortcut.Data.paths

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiShortcut).isPrefixOf mod do continue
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
      unless (`MultiShortcut).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
