import MultiDistribution
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Distribution.ordinary
#print axioms MultiTotal.Distribution.bipartite
#print axioms MultiTotal.Distribution.assign
#print axioms MultiTotal.Distribution.assign_family
#print axioms MultiTotal.Distribution.Assigned.system
#print axioms MultiTotal.Distribution.augmented_law
#print axioms MultiTotal.Distribution.regular_cost
#print axioms MultiTotal.Distribution.regular_deleted
#print axioms MultiTotal.Distribution.System.isolated
#print axioms MultiTotal.Distribution.System.reduce
#print axioms MultiTotal.Distribution.copy_reduce
#print axioms MultiTotal.Distribution.no_padding
#print axioms MultiTotal.Distribution.flip
#print axioms MultiTotal.Distribution.union_bound
#print axioms MultiTotal.Distribution.small_y
#print axioms MultiTotal.Distribution.Layer.Base.law
#print axioms MultiTotal.Distribution.Layer.Copies.Valid.law
#print axioms MultiTotal.Distribution.Layer.Obstruction.locate
#print axioms MultiTotal.Distribution.Layer.Comparison.narrow
#print axioms MultiTotal.Distribution.Layer.Comparison.five
#print axioms MultiTotal.Distribution.Layer.Comparison.fine
#print axioms MultiTotal.Distribution.Layer.Located.contradiction
#print axioms MultiTotal.Distribution.Layer.lemma_14_4

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiDistribution).isPrefixOf mod do continue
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
      unless (`MultiDistribution).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
