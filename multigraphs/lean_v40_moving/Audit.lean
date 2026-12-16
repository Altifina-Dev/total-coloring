import MultiMoving
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Shortcut.Data.single_law
#print axioms MultiTotal.Shortcut.Data.route
#print axioms MultiTotal.Shortcut.Routed.project
#print axioms MultiTotal.Shortcut.mix
#print axioms MultiTotal.Shortcut.Mixed.columns
#print axioms MultiTotal.Shortcut.Mixed.inserts
#print axioms MultiTotal.Shortcut.Mixed.visits
#print axioms MultiTotal.Shortcut.Mixed.select
#print axioms MultiTotal.Shortcut.exceptional_free
#print axioms MultiTotal.Shortcut.Mixed.before
#print axioms MultiTotal.Shortcut.Mixed.after
#print axioms MultiTotal.Shortcut.Mixed.realize
#print axioms MultiTotal.Shortcut.Mixed.parity
#print axioms MultiTotal.Shortcut.transfers
#print axioms MultiTotal.Shortcut.Data.move

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiMoving).isPrefixOf mod do continue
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
      unless (`MultiMoving).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
