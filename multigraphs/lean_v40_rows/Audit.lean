import MultiRows
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Rows.regular
#print axioms MultiTotal.Rows.bundle
#print axioms MultiTotal.Rows.group_sum
#print axioms MultiTotal.Rows.group_shore
#print axioms MultiTotal.Rows.group_row
#print axioms MultiTotal.Rows.paired_split
#print axioms MultiTotal.Rows.pair_rows
#print axioms MultiTotal.Rows.Split.gap
#print axioms MultiTotal.Rows.Split.total
#print axioms MultiTotal.Rows.data
#print axioms MultiTotal.Rows.geometry
#print axioms MultiTotal.Rows.signed
#print axioms MultiTotal.Rows.shape
#print axioms MultiTotal.Rows.part_nonempty
#print axioms MultiTotal.Rows.grouped
#print axioms MultiTotal.Rows.shores
#print axioms MultiTotal.Rows.Scale.bounds
#print axioms MultiTotal.Rows.Shape.weights
#print axioms MultiTotal.Rows.matrix
#print axioms MultiTotal.Rows.reserve_painting

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiRows).isPrefixOf mod do continue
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
      unless (`MultiRows).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
