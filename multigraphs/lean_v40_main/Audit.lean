import MultiMain
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Graph.paper_protection
#print axioms MultiTotal.Graph.protected_factors
#print axioms MultiTotal.Graph.sharp_protection
#print axioms MultiTotal.Graph.lemma_7_6
#print axioms MultiTotal.Graph.Extraction.geometry
#print axioms MultiTotal.Protect.ready
#print axioms MultiTotal.Protect.modify
#print axioms MultiTotal.Protect.host_conditions
#print axioms MultiTotal.Protect.first_property
#print axioms MultiTotal.Protect.Prior.restore
#print axioms MultiTotal.Graph.working_receivers
#print axioms MultiTotal.Stage.switch_names
#print axioms MultiTotal.Stage.Exchange.regular
#print axioms MultiTotal.Stage.launch
#print axioms MultiTotal.Stage.Plan.repair
#print axioms MultiTotal.Stage.State.step
#print axioms MultiTotal.Stage.iterate
#print axioms MultiTotal.Stage.Run.project
#print axioms MultiTotal.Stage.early
#print axioms MultiTotal.Stage.Projected.named
#print axioms MultiTotal.Stage.build_tests_exact
#print axioms MultiTotal.Stage.actual_input
#print axioms MultiTotal.Stage.install
#print axioms MultiTotal.Stage.early_classes
#print axioms MultiTotal.Protect.Prior.Realized.stages
#print axioms MultiTotal.Protect.Prior.Staged.original
#print axioms MultiTotal.Graph.early_matchings
#print axioms MultiTotal.Stage.final_tests
#print axioms MultiTotal.Stage.virtual_use_union
#print axioms MultiTotal.Stage.tally_identity
#print axioms MultiTotal.Stage.final_counts
#print axioms MultiTotal.Stage.finish_colors
#print axioms MultiTotal.Graph.theorem_5_2
#print axioms MultiTotal.Stage.dyadic_fraction
#print axioms MultiTotal.Stage.late_power
#print axioms MultiTotal.Graph.early_parameters

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiMain).isPrefixOf mod do continue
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
      unless (`MultiMain).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
