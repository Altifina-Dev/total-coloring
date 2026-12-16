import MultiBalance
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Graph.Painting.expand
#print axioms MultiTotal.Graph.Painting.distribute
#print axioms MultiTotal.Graph.Painting.regional
#print axioms MultiTotal.Graph.Painting.coverage_total_eq
#print axioms MultiTotal.Stage.total_boundary_le
#print axioms MultiTotal.Stage.parts_family
#print axioms MultiTotal.Stage.strip_colors
#print axioms MultiTotal.Stage.strip_degree
#print axioms MultiTotal.Stage.strip_misses
#print axioms MultiTotal.Stage.strip_total
#print axioms MultiTotal.Stage.watch_few
#print axioms MultiTotal.Stage.watch_extra
#print axioms MultiTotal.Stage.paintClass_boundary_eq
#print axioms MultiTotal.Stage.ordinary_bound
#print axioms MultiTotal.Stage.paired_balance
#print axioms MultiTotal.Stage.balance_scale
#print axioms MultiTotal.Stage.theorem_5_3
#print axioms MultiTotal.Stage.balance_early
#print axioms MultiTotal.Graph.theorem_5_3
#print axioms MultiTotal.Graph.balance_parameters
#print axioms MultiTotal.Graph.balanced_powers
#print axioms MultiTotal.Stage.original_names
#print axioms MultiTotal.Graph.paper_cutoffs
#print axioms MultiTotal.Graph.paper_choices
#print axioms MultiTotal.Graph.initial_constants

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiBalance).isPrefixOf mod do continue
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
      unless (`MultiBalance).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
