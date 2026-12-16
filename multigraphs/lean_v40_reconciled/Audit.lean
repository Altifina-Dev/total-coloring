import MultiReconcile
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Linked.Data.lemma_2_8
#print axioms MultiTotal.Graph.protected_options
#print axioms MultiTotal.Graph.shore_host
#print axioms MultiTotal.Stage.ShoreSplit.initial
#print axioms MultiTotal.Stage.Remaining.outside_ten
#print axioms MultiTotal.Stage.Joint.lemma_11_1_ten
#print axioms MultiTotal.Graph.lemma_11_1_reconciled
#print axioms MultiTotal.Graph.theorem_5_6_reconciled
#print axioms MultiTotal.Graph.theorem_5_7_reconciled
#print axioms MultiTotal.Graph.theorem_5_8_reconciled
#print axioms MultiTotal.theorem_1_3_reconciled
#print axioms MultiTotal.Graph.Extraction.proposition_14_3_printed
#print axioms MultiTotal.Graph.Extraction.proposition_14_3_active
#print axioms MultiTotal.Graph.Extraction.proposition_14_7_printed
#print axioms MultiTotal.FixedTrade.parameters_printed
#print axioms MultiTotal.FixedColor.inputs_reconciled
#print axioms MultiTotal.fixed_regular_reconciled
#print axioms MultiTotal.theorem16_of_larger_reconciled
#print axioms MultiTotal.theorem_1_6_reconciled
#print axioms MultiTotal.reconciled_results
#print axioms MultiTotal.Graph.Extraction.proposition_14_3_exact
#print axioms TotalColoring.Selection.VacancyData.printed_terminal_tail
#print axioms TotalColoring.Oriented.System.printed_open_bounds
#print axioms MultiTotal.theorem_1_4
#print axioms MultiTotal.theorem_1_5

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiReconcile).isPrefixOf mod do continue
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
      unless (`MultiReconcile).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
