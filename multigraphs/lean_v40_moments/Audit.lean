import MultiMoments
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Moments.compare
#print axioms MultiTotal.Moments.variance_zero
#print axioms MultiTotal.Moments.finite_moments
#print axioms MultiTotal.Moments.two_point
#print axioms MultiTotal.Moments.part
#print axioms MultiTotal.Moments.four_point
#print axioms MultiTotal.Moments.update_map
#print axioms MultiTotal.Moments.reduce_laws
#print axioms MultiTotal.Moments.bridge
#print axioms MultiTotal.Moments.product_moments
#print axioms MultiTotal.Moments.replace_moments
#print axioms MultiTotal.Moments.independent_moments
#print axioms MultiTotal.Moments.independent_conditional
#print axioms MultiTotal.Moments.general_moments
#print axioms MultiTotal.Moments.general_conditional
#print axioms MultiTotal.Moments.lemma_2_10
#print axioms MultiTotal.Moments.lemma_2_10_histories
#print axioms MultiTotal.Moments.lemma_2_10_conditional

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiMoments).isPrefixOf mod do continue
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
      unless (`MultiMoments).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
