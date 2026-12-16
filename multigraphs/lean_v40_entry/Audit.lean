import MultiEntry
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Entry.even_start
#print axioms MultiTotal.Entry.odd_start
#print axioms MultiTotal.Entry.Edit.track
#print axioms MultiTotal.Entry.pair_edit
#print axioms MultiTotal.Entry.absolute_error
#print axioms MultiTotal.Entry.Touch.readout
#print axioms MultiTotal.Entry.union_mass
#print axioms MultiTotal.Entry.union_budget
#print axioms MultiTotal.Entry.wall_bound
#print axioms MultiTotal.Entry.low_bound
#print axioms MultiTotal.Entry.reserve_regular
#print axioms MultiTotal.Entry.reserve_class
#print axioms MultiTotal.Entry.reserve_degree_error
#print axioms MultiTotal.Entry.selected
#print axioms MultiTotal.Entry.reserve_degree
#print axioms MultiTotal.Entry.first_split
#print axioms MultiTotal.Entry.divide_first
#print axioms MultiTotal.Entry.reserve_sparse
#print axioms MultiTotal.Entry.reserve_result
#print axioms MultiTotal.Entry.allowance_small
#print axioms MultiTotal.Entry.first_threshold
#print axioms MultiTotal.Entry.entry_scale
#print axioms MultiTotal.Graph.Setup.entry
#print axioms MultiTotal.Graph.Setup.begin_graph
#print axioms MultiTotal.Graph.Setup.reserve_start
#print axioms MultiTotal.Graph.Extraction.Host.reserve

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiEntry).isPrefixOf mod do continue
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
      unless (`MultiEntry).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
