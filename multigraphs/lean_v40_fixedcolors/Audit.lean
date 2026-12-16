import MultiFixedColor
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.theorem_1_3
#print axioms MultiTotal.theorem_1_4
#print axioms MultiTotal.theorem_1_5
#print axioms MultiTotal.Linked.Data.linked_sum
#print axioms MultiTotal.Linked.Data.linked_pattern_of_nonneg
#print axioms MultiTotal.Linked.Data.linked_pattern
#print axioms MultiTotal.Linked.empty_pattern_exception
#print axioms MultiTotal.FixedColor.typed
#print axioms MultiTotal.FixedColor.typed_scales
#print axioms MultiTotal.FixedColor.ordinary
#print axioms MultiTotal.FixedColor.paired
#print axioms MultiTotal.FixedColor.bipartite
#print axioms MultiTotal.FixedColor.place
#print axioms MultiTotal.FixedColor.rows
#print axioms MultiTotal.FixedColor.restrict
#print axioms MultiTotal.FixedColor.row_scales
#print axioms MultiTotal.FixedColor.coefficients
#print axioms MultiTotal.FixedColor.choices
#print axioms MultiTotal.FixedColor.inputs
#print axioms MultiTotal.FixedColor.terms
#print axioms MultiTotal.Graph.Extraction.fixed_exclusions
#print axioms MultiTotal.Graph.Extraction.fixed_colors
#print axioms MultiTotal.Graph.Extraction.fixed_ordinary_plan
#print axioms MultiTotal.Graph.Extraction.fixed_paired_plan
#print axioms MultiTotal.Graph.Extraction.fixed_placed_rows
#print axioms MultiTotal.Graph.Extraction.fixed_choose_vertices
#print axioms MultiTotal.Graph.Extraction.fixed_fill_targets
#print axioms MultiTotal.Graph.Extraction.fixed_target_colors
#print axioms MultiTotal.Graph.Extraction.fixed_area_step
#print axioms MultiTotal.Graph.Extraction.fixed_all_colors
#print axioms MultiTotal.Graph.Extraction.fixed_assembly
#print axioms MultiTotal.Graph.Extraction.fixed_assemble
#print axioms MultiTotal.Graph.Extraction.finish_fixed
#print axioms MultiTotal.Linked.Data.pattern_iff
#print axioms MultiTotal.Linked.Data.all_patterns_iff
#print axioms MultiTotal.fixed_regular
#print axioms MultiTotal.theorem_1_6
#print axioms MultiTotal.main_results

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiFixedColor).isPrefixOf mod do continue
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
      unless (`MultiFixedColor).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
