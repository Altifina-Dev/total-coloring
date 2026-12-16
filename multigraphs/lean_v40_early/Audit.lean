import MultiEarly
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Shortcut.ordinary_count
#print axioms MultiTotal.Shortcut.signed_bounds
#print axioms MultiTotal.Shortcut.boundary_each
#print axioms MultiTotal.Shortcut.boundary_total
#print axioms MultiTotal.Shortcut.boundary_scale
#print axioms MultiTotal.Shortcut.touched
#print axioms MultiTotal.Shortcut.changes
#print axioms MultiTotal.Shortcut.changes_scale
#print axioms MultiTotal.Shortcut.small_loss_scale
#print axioms MultiTotal.Shortcut.selection_scale
#print axioms MultiTotal.Shortcut.Recolored.early
#print axioms MultiTotal.Shortcut.PathEstimates.multilink
#print axioms MultiTotal.Shortcut.PathEstimates.absent_bound
#print axioms MultiTotal.Shortcut.PathEstimates.finish
#print axioms MultiTotal.Shortcut.PathEstimates.early
#print axioms MultiTotal.Shortcut.Data.alternating

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiEarly).isPrefixOf mod do continue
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
      unless (`MultiEarly).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
