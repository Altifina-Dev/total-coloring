import MultiTests
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Tests.watch_neighborhood
#print axioms MultiTotal.Tests.watch_part
#print axioms MultiTotal.Tests.incidence
#print axioms MultiTotal.Tests.size
#print axioms MultiTotal.Tests.cover
#print axioms MultiTotal.Tests.contacts
#print axioms MultiTotal.Tests.incl
#print axioms MultiTotal.Tests.neighbor_kept
#print axioms MultiTotal.Tests.upper
#print axioms MultiTotal.Tests.reserve_neighbor
#print axioms MultiTotal.Tests.kept_neighbor
#print axioms MultiTotal.Tests.sites
#print axioms MultiTotal.Shortcut.Data.avoid_jump_active
#print axioms MultiTotal.Shortcut.Data.alternating_active
#print axioms MultiTotal.Physical.Start.restore_active
#print axioms MultiTotal.Tests.from_conclusion
#print axioms MultiTotal.Graph.Extraction.early_on_host
#print axioms MultiTotal.Graph.Extraction.proposition_14_7

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiTests).isPrefixOf mod do continue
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
      unless (`MultiTests).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
