import MultiSurvive
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Graph.after_early_with_split
#print axioms MultiTotal.Stage.reserve_gap
#print axioms MultiTotal.Stage.Joint.compensate_sub
#print axioms MultiTotal.Stage.Remaining.outside
#print axioms MultiTotal.Stage.Remaining.exposed
#print axioms MultiTotal.Stage.budget_eventually
#print axioms MultiTotal.Graph.Extraction.small_bounds
#print axioms MultiTotal.Stage.picks
#print axioms MultiTotal.Stage.paired_test
#print axioms MultiTotal.Stage.Joint.replacement_input
#print axioms MultiTotal.Stage.Joint.lemma_11_1
#print axioms MultiTotal.Graph.lemma_11_1

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiSurvive).isPrefixOf mod do continue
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
      unless (`MultiSurvive).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
