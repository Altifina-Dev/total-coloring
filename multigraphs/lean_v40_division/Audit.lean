import MultiDivision
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Graph.PairedParts.realizeSum
#print axioms MultiTotal.Bits.late
#print axioms MultiTotal.Bits.scale_cutoff
#print axioms MultiTotal.Walk.Painted.exterior
#print axioms MultiTotal.Attach.Projection.colored
#print axioms MultiTotal.Stage.recover
#print axioms MultiTotal.Walk.Painted.divide
#print axioms MultiTotal.Stage.Completed.divide
#print axioms MultiTotal.Bits.merge
#print axioms MultiTotal.Stage.join_labels
#print axioms MultiTotal.Graph.Extraction.exclusions
#print axioms MultiTotal.Graph.exterior_coloring
#print axioms MultiTotal.Attach.ordinary_columns
#print axioms MultiTotal.Stage.ordinary_premises
#print axioms MultiTotal.Stage.Split.parity
#print axioms MultiTotal.Graph.Extraction.SplitHost.parity
#print axioms MultiTotal.Graph.exterior_parity
#print axioms MultiTotal.Graph.Painting.replaced
#print axioms MultiTotal.Graph.PairedParts.Balanced.offset_abs
#print axioms MultiTotal.Graph.Painting.spoke_identity
#print axioms MultiTotal.Graph.PairedParts.Balanced.replaced_spoke
#print axioms MultiTotal.Bits.BipBounds.exchanged

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiDivision).isPrefixOf mod do continue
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
      unless (`MultiDivision).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
