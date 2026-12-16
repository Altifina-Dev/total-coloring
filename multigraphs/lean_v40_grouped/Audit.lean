import MultiGrouped
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Graph.pack_names
#print axioms MultiTotal.Graph.labels
#print axioms MultiTotal.Graph.padHost_mult
#print axioms MultiTotal.Graph.fixed_padHost
#print axioms MultiTotal.Graph.activePad_card
#print axioms MultiTotal.Graph.activePad_full
#print axioms MultiTotal.Graph.Grouping.signed
#print axioms MultiTotal.Graph.Grouping.packing
#print axioms MultiTotal.Graph.Packing.distinct
#print axioms MultiTotal.Graph.push_deg
#print axioms MultiTotal.Graph.push_bundle_le
#print axioms MultiTotal.Graph.Support.no_loop
#print axioms MultiTotal.Graph.Support.regular
#print axioms MultiTotal.Graph.Support.mult
#print axioms MultiTotal.Graph.Support.rep_degree
#print axioms MultiTotal.Graph.Support.total
#print axioms MultiTotal.Graph.Support.signed
#print axioms MultiTotal.Graph.Grouping.prepare
#print axioms MultiTotal.Graph.Grouping.padding
#print axioms MultiTotal.Graph.classes
#print axioms MultiTotal.Graph.Setup.legal
#print axioms MultiTotal.Graph.Setup.original_body
#print axioms MultiTotal.Graph.Setup.cover
#print axioms MultiTotal.Graph.Setup.layout
#print axioms MultiTotal.Graph.build_layout
#print axioms MultiTotal.Graph.Extraction.group_body
#print axioms MultiTotal.Graph.Extraction.group_size
#print axioms MultiTotal.Graph.Extraction.group_weight
#print axioms MultiTotal.Graph.Extraction.pad_point
#print axioms MultiTotal.Graph.Extraction.grouped_host
#print axioms MultiTotal.Division.Sites.plan

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiGrouped).isPrefixOf mod do continue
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
      unless (`MultiGrouped).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
