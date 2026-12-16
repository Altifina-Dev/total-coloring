import MultiAccounting
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Accounting.cancel
#print axioms MultiTotal.Accounting.port_nonneg
#print axioms MultiTotal.Accounting.port_opposite
#print axioms MultiTotal.Accounting.port_le
#print axioms MultiTotal.Accounting.group_shore
#print axioms MultiTotal.Accounting.group_signed
#print axioms MultiTotal.Accounting.group_ne
#print axioms MultiTotal.Accounting.group_left_ne
#print axioms MultiTotal.Accounting.ordinary
#print axioms MultiTotal.Accounting.bipartite
#print axioms MultiTotal.Accounting.grouped
#print axioms MultiTotal.Accounting.reserved_totals
#print axioms MultiTotal.Accounting.lifts_disjoint
#print axioms MultiTotal.Accounting.original_star
#print axioms MultiTotal.Accounting.split_hits
#print axioms MultiTotal.Accounting.offset_gap
#print axioms MultiTotal.Accounting.shore_offset
#print axioms MultiTotal.Accounting.boundary
#print axioms MultiTotal.Accounting.conclude
#print axioms MultiTotal.Graph.Extraction.Host.stages
#print axioms MultiTotal.Graph.Extraction.proposition_14_3
#print axioms MultiTotal.Division.Sites.exact_plan
#print axioms MultiTotal.Graph.exact_classes
#print axioms MultiTotal.Graph.build_exact_layout
#print axioms MultiTotal.Graph.Extraction.grouped_host_exact
#print axioms MultiTotal.Accounting.conclude_for

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiAccounting).isPrefixOf mod do continue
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
      unless (`MultiAccounting).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
